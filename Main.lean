import Polity

/-!
# `polity`

```
polity fetch [--data dir] [--country CODE]... [--indicator ID]...   refresh the series store
polity serve [--data dir] [--port N] [--host H] [--static dir]      serve the API (and frontend)
polity freeze [--data dir] [--reform ID]... [--refreeze]            fix reform trends in advance
polity gen-ts [path]                                                write the TypeScript types and models
polity build-site [--data dir] [--out dir]                          write the static site's data
```
-/

open Polity

def usage : String :=
  "usage: polity fetch [--data dir] [--country CODE]... [--indicator ID]...\n\
  \x20      polity serve [--data dir] [--port N] [--host H] [--static dir]\n\
  \x20      polity freeze [--data dir] [--reform ID]... [--refreeze]\n\
  \x20      polity gen-ts [path]\n\
  \x20      polity build-site [--data dir] [--out dir]"

/-- The values of every `--flag value` occurrence. -/
def flagValues (flag : String) : List String → List String
  | f :: v :: rest => if f == flag then v :: flagValues flag rest else flagValues flag (v :: rest)
  | _ => []

def flagValue (flag : String) (args : List String) : Option String := (flagValues flag args).head?

def dataDir (args : List String) : System.FilePath := (flagValue "--data" args).getD "data"

/-- The pause between two requests to the OECD, in milliseconds. -/
def oecdPause : UInt32 := 30000

def fetch (args : List String) : IO UInt32 := do
  let dir := dataDir args
  let countryCodes := flagValues "--country" args
  let indicatorIds := flagValues "--indicator" args
  let countries := Catalog.countries.filter fun c =>
    countryCodes.isEmpty || countryCodes.contains c.code
  let indicators := Catalog.indicators.filter fun i =>
    indicatorIds.isEmpty || indicatorIds.contains i.id
  for code in countryCodes do
    if (Catalog.country? code).isNone then IO.eprintln s!"unknown country {code}"; return 2
  for id in indicatorIds do
    if (Catalog.indicator? id).isNone then IO.eprintln s!"unknown indicator {id}"; return 2
  let report (s : Series) : IO Unit := do
    let span := match s.observations[0]?, s.observations.back? with
      | some a, some b => s!"{a.period}–{b.period}"
      | _, _ => "empty"
    IO.println s!"{s.country} {s.indicator}: {s.observations.size} observations, {span} \
      ({s.provenance.provider} {s.provenance.dataset})"
  let mut failures := 0
  -- The OECD limits the requests of an address: its indicators are fetched for all countries at
  -- once, seconds apart. After a failed request an indicator is not tried country by country,
  -- which would only spend more of the limit.
  let mut batched : Array String := #[]
  if countries.size > 1 then
    for i in indicators.filter Ingest.oecdOnly do
      unless batched.isEmpty do IO.sleep oecdPause
      batched := batched.push i.id
      try
        let got ← Ingest.fetchOecdBatch countries i
        for s in got do
          Store.save dir s
          report s
        for c in countries do
          unless got.any (·.country == c.code) do
            IO.println s!"{c.code} {i.id}: not covered by the OECD"
      catch e =>
        failures := failures + 1
        IO.eprintln s!"{i.id}: {e}"
  for c in countries do
    for i in indicators do
      if batched.contains i.id then continue
      try
        let s ← Ingest.fetchSeries c i
        Store.save dir s
        report s
      catch e =>
        failures := failures + 1
        IO.eprintln s!"{c.code} {i.id}: {e}"
  return if failures == 0 then 0 else 1

def serve (args : List String) : IO UInt32 := do
  let dir := dataDir args
  let (store, problems) ← Store.load dir
  for p in problems do IO.eprintln s!"polity: {p}"
  IO.println s!"polity: {store.series.size} series loaded from {dir}"
  let port ← match flagValue "--port" args with
    | none => pure 8070
    | some p => match p.toNat? with
      | some n => if n > 0 && n < 65536 then pure n.toUInt16 else
          IO.eprintln s!"bad port {p}"; return 2
      | none => IO.eprintln s!"bad port {p}"; return 2
  let host := (flagValue "--host" args).getD "127.0.0.1"
  let staticDir := (flagValue "--static" args).map System.FilePath.mk
  Api.Server.run store { host, port, staticDir }
  return 0

/-- Freeze the trends of reforms that have not shown in the data yet, keeping those already
frozen unless `--refreeze` or fitted across a break. -/
def freezeCmd (args : List String) : IO UInt32 := do
  let dir := dataDir args
  let reformIds := flagValues "--reform" args
  let refreeze := args.contains "--refreeze"
  let (store, problems) ← Store.load dir
  for p in problems do IO.eprintln p
  let today := ((← Ingest.nowIso).take 10).toString
  for c in Catalog.countries do
    for r in Catalog.reformsOf c.code do
      unless reformIds.isEmpty || reformIds.contains r.id do continue
      let changes := Api.baselinesToFreeze store c r today refreeze
      if changes.isEmpty then continue
      let kept := (store.baselines.getD (c.code, r.id) #[]).filter fun b =>
        !changes.any fun (i, t, _) => i == b.indicator && t == b.transforms
      Store.saveBaselines dir c.code r.id (kept ++ changes.filterMap (·.2.2))
      for (i, _, fresh) in changes do
        match fresh with
        | some b => IO.println s!"{c.code} {r.id} {i}: {b.trend.model} trend fitted to the data \
            until {b.dataUntil}"
        | none => IO.println s!"{c.code} {r.id} {i}: dropped the frozen trend, fitted across a \
            break, with too few observations since it for a new one"
  return 0

/-- Where `gen-ts` writes unless told otherwise. -/
def typeScriptPath : System.FilePath := "frontend/src/api/types.gen.ts"

/-- Write the TypeScript types, and the models written in the model language with their golden
cases (`Polity.PensionCalc.generatedFiles`). -/
def genTs (args : List String) : IO UInt32 := do
  let path := args.head?.map System.FilePath.mk |>.getD typeScriptPath
  let files := #[(path, Api.typeScript)] ++
    PensionCalc.generatedFiles.map fun (p, c) => (System.FilePath.mk p, c)
  for (path, contents) in files do
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path contents
    IO.println s!"wrote {path}"
  return 0

/-- Where `build-site` writes unless told otherwise: the frontend serves it as `/site`. -/
def siteDir : System.FilePath := "frontend/public/site"

def buildSite (args : List String) : IO UInt32 := do
  let dir := dataDir args
  let out := (flagValue "--out" args).map System.FilePath.mk |>.getD siteDir
  let (store, problems) ← Store.load dir
  for p in problems do IO.eprintln s!"polity: {p}"
  match Site.build store Analyses.all Models.all with
  | .error es =>
    for e in es do IO.eprintln s!"polity: {e}"
    IO.eprintln s!"polity: the site was not built: {es.size} problems"
    return 1
  | .ok files =>
    Site.write out files
    IO.println s!"polity: wrote {files.size} files to {out}"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "fetch" :: rest => fetch rest
  | "serve" :: rest => serve rest
  | "freeze" :: rest => freezeCmd rest
  | "gen-ts" :: rest => genTs rest
  | "build-site" :: rest => buildSite rest
  | _ => IO.eprintln usage; return 2
