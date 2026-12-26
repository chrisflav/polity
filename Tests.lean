import Polity

/-!
# Tests

`lake test` runs these: the analyses on series with known answers, the provider parsers on
captured answers, the handlers on the committed store, and the generated TypeScript against the
file the frontend compiles with.
-/

open Lean Polity

structure Suite where
  passed : IO.Ref Nat
  failed : IO.Ref (Array String)

def Suite.check (s : Suite) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then s.passed.modify (· + 1)
  else s.failed.modify (·.push (if detail.isEmpty then name else s!"{name}: {detail}"))

def approx (a b : Float) (eps : Float := 1e-6) : Bool := (a - b).abs ≤ eps

def obs (pts : List (Period × Float)) : Array Observation :=
  pts.toArray.map fun (period, value) => { period, value }

def annualSeries (indicator : String) (pts : List (Nat × Float)) : Series :=
  { country := "DE", indicator, frequency := .annual,
    provenance := { provider := "test", dataset := "test", label := "", url := "",
                    retrievedAt := "" },
    observations := obs (pts.map fun (y, v) => (.annual y, v)) }

def periods (s : Suite) : IO Unit := do
  let cases := [("2015", Period.annual 2015), ("2015-S2", .half 2015 2),
    ("2015-Q3", .quarter 2015 3), ("2015-07", .month 2015 7), ("2015Q3", .quarter 2015 3),
    ("2015M07", .month 2015 7)]
  for (text, p) in cases do
    s.check s!"parse {text}" (Period.parse? text == some p)
  for p in [Period.annual 2015, .half 2015 2, .quarter 2015 3, .month 2015 7] do
    s.check s!"round trip {p}" (Period.parse? p.toString == some p)
  s.check "reject 2015-Q5" (Period.parse? "2015-Q5").isNone
  s.check "reject 15" (Period.parse? "15").isNone
  s.check "midpoint year" (approx (Period.annual 2015).midpoint 2015.5)
  s.check "midpoint Q1" (approx (Period.quarter 2015 1).midpoint 2015.125)
  s.check "order" (Period.annual 2014 < .half 2015 1 && Period.half 2015 1 < .half 2015 2)
  s.check "year before half" (Period.annual 2015 < .half 2015 1)
  s.check "date" ((fractionalYearOfDate? "2015-07-01").map (approx · 2015.5) == some true)
  let sorted :=
    normaliseObservations (obs [(.annual 2016, 2), (.annual 2015, 1), (.annual 2016, 3)])
  s.check "normalise" (sorted.map (·.value) == #[1, 3])

def stats (s : Suite) : IO Unit := do
  let line := (List.range 6).toArray.map fun i => (i.toFloat, 3 + 2 * i.toFloat)
  match Stats.ols? line with
  | none => s.check "ols exact line" false "no fit"
  | some fit =>
    s.check "ols slope" (approx fit.slope 2)
    s.check "ols intercept" (approx fit.intercept 3)
    s.check "ols r2" (approx fit.r2 1)
    s.check "ols exact line has no band" (approx (fit.predictionHalfWidth 10) 0)
  let noisy := #[(0.0, 1.0), (1, 2.5), (2, 2.5), (3, 4.5), (4, 4.5)]
  match Stats.ols? noisy with
  | none => s.check "ols noisy" false "no fit"
  | some fit =>
    s.check "ols noisy slope" (approx fit.slope 0.9)
    s.check "band widens away from the data"
      (fit.predictionHalfWidth 8 > fit.predictionHalfWidth 2)
  s.check "ols needs three points" (Stats.ols? #[(0, 1), (1, 2)]).isNone
  s.check "ols needs distinct t" (Stats.ols? #[(1, 1), (1, 2), (1, 3)]).isNone
  match Stats.constant? #[(0, 1), (1, 3), (2, 2)] with
  | none => s.check "constant fit" false "no fit"
  | some fit =>
    s.check "constant fit is the mean" (approx (fit.predict 10) 2 && fit.slope == 0)
    -- t(2) = 4.302653, sd = 1, sqrt(1 + 1/3): the same width at any distance.
    s.check "constant band" (approx (fit.predictionHalfWidth 50) (4.302653 * Float.sqrt (4 / 3)))
  -- Student's t, against published values.
  s.check "t cdf is a half at zero" (approx (Stats.tCdf 5 0) 0.5 1e-9)
  s.check "t(1) is the Cauchy distribution" (approx (Stats.tCdf 1 1) 0.75 1e-9)
  s.check "t quantile, 10 df" (approx (Stats.tQuantile975 10) 2.228139 1e-5)
  s.check "t quantile, 30 df" (approx (Stats.tQuantile975 30) 2.042272 1e-5)
  s.check "t quantile, 200 df" (approx (Stats.tQuantile975 200) 1.971896 1e-5)
  s.check "p-value of t = 2.228 at 10 df" (approx (Stats.tPValue 10 2.228139) 0.05 1e-5)
  s.check "log gamma of 5 is log 24" (approx (Stats.logGamma 5) (Float.log 24) 1e-10)
  s.check "log gamma of a half" (approx (Stats.logGamma 0.5) (0.5 * Float.log 3.141592653589793)
    1e-10)
  -- y = 1 + 2t + e: the slope's standard error is sd / sqrt(sxx).
  match Stats.ols? #[(0, 1.1), (1, 2.9), (2, 5.2), (3, 6.8), (4, 9.1)] with
  | none => s.check "ols inference" false "no fit"
  | some fit =>
    s.check "slope se" (approx fit.slopeSe (fit.residualSd / Float.sqrt 10))
    s.check "a clear slope has a small p-value" (fit.slopePValue < 0.001)
    let (lo, hi) := fit.slopeInterval
    s.check "slope interval holds the slope" (lo < fit.slope && fit.slope < hi)
      s!"{fit.predictionHalfWidth 50}"
  s.check "constant needs two points" (Stats.constant? #[(0, 1)]).isNone

def transforms (s : Suite) : IO Unit := do
  let wage := annualSeries "net-earnings" [(2010, 100), (2011, 110), (2012, 121)]
  let cpi := annualSeries "cpi" [(2010, 100), (2011, 110), (2012, 110)]
  let pop := annualSeries "population" [(2010, 10), (2011, 10), (2012, 11)]
  let env : Transform.Env := { deflator := some cpi, population := some pop }
  let ind : Indicator :=
    { id := "net-earnings", name := "", description := "", category := .income, unit := "EUR",
      nominal := true, sources := #[] }
  let run (chain : String) : Except String (Array Float) := do
    let ts ← Transform.parseChain? chain
    return (← applyTransforms env ind wage ts).observations.map (·.value)
  let expect (chain : String) (want : Array Float) : IO Unit :=
    match run chain with
    | .ok got =>
      s.check s!"transform {chain}" (got.size == want.size && (got.zip want).all fun (a, b) =>
        approx a b) s!"{got}"
    | .error e => s.check s!"transform {chain}" false e
  expect "" #[100, 110, 121]
  expect "pct" #[10, 10]
  expect "diff" #[10, 11]
  expect "index:2011" #[100 / 110 * 100, 100, 110]
  expect "real" #[110, 110, 121]
  expect "real:2010" #[100, 100, 110]
  expect "percapita" #[10, 11, 11]
  expect "real:2010,pct" #[0, 10]
  s.check "unknown transform" (run "log" matches .error _)
  s.check "missing base year" (run "index:1990" matches .error _)
  let realOnReal := applyTransforms env { ind with nominal := false } wage [.real none]
  s.check "real needs a nominal series" (realOnReal matches .error _)

/-- Values for 2010 to 2020, as a series of the kind `measure`. -/
def yearly (f : Nat → Float) (measure : Measure := .level) (bounded := false) : Transformed :=
  { unit := "u", nominal := false, measure, bounded,
    observations := obs ((List.range 11).map fun i => (Period.annual (2010 + i), f (2010 + i))) }

def evaluation (s : Suite) : IO Unit := do
  -- A line with slope 1 until 2014, then 5 above it from 2015.
  let line := yearly fun y => (y - 2000).toFloat + (if y ≥ 2015 then 5 else 0)
  let reform : Reform :=
    { id := "r", country := "DE", title := "", nativeTitle := "", date := "2015-01-01",
      kind := .law, category := .labour, summary := "", indicators := #["x"] }
  let eval (series : Transformed) (model : TrendModel) :=
    evaluate reform "x" "" 5 series .linear (some model) #[reform]
  match eval line .linear with
  | .error e => s.check "evaluate" false e
  | .ok e =>
    -- 2020 lies outside the window: its midpoint 2020.5 is more than five years after 2015.0.
    s.check "evaluate pre/post split" (e.pre.map (·.n) == some 5 && e.postCount == 5)
    s.check "evaluate mean gap" ((e.meanGap.map (approx · 5)) == some true) s!"{e.meanGap}"
    s.check "evaluate trend slope" ((e.preTrend.map (approx ·.fit.slope 1)) == some true)
    s.check "evaluate outside band" (e.outsideBand == 5)
  let other := { reform with id := "s", date := "2017-01-01" }
  let far := { reform with id := "t", date := "2030-01-01" }
  let flagged := { line with observations := line.observations.modify 7 fun o =>
    { o with flag := some "b" } }
  -- A break in 2017: only 2015 and 2016 are read.
  match eval flagged .linear with
  | .ok e =>
    s.check "a break after the reform cuts the reading short"
      (e.comparable && e.breaks == #[.annual 2017] && e.readUntil == some (.annual 2016) &&
        e.postCount == 2 && e.outsideBand == 2 && (e.meanGap.map (approx · 5)) == some true &&
        e.points.all (fun p => p.period.year < 2017 || p.gap.isNone) &&
        e.notes.any (·.startsWith "A break is marked")) s!"{e.postCount} {e.notes}"
  | .error err => s.check "evaluate a break after the reform" false err
  -- A break in 2015, the first year after the reform: nothing can be read.
  let flaggedAt := { line with observations := line.observations.modify 5 fun o =>
    { o with flag := some "b" } }
  match eval flaggedAt .linear with
  | .ok e =>
    s.check "a break before any year after the reform is not comparable"
      (!e.comparable && e.breaks == #[.annual 2015] && e.meanGap.isNone && e.outsideBand == 0 &&
        e.readUntil.isNone)
  | .error err => s.check "evaluate a break at the reform" false err
  -- A trend frozen on 2010–2014 while the series breaks in 2012 is not read against.
  let frozenOn (series : Transformed) : Option Baseline :=
    freeze reform "x" "" "2014-12-01" 5 series .linear
  match frozenOn line with
  | none => s.check "freeze a trend" false
  | some b =>
    s.check "a trend frozen before a break does not span it" (b.breaksWithin line.observations).isEmpty
    let flaggedBefore := { line with observations := line.observations.modify 2 fun o =>
      { o with flag := some "b" } }
    s.check "a frozen trend spans a later-flagged break"
      (b.breaksWithin flaggedBefore.observations == #[.annual 2012])
    match evaluate reform "x" "" 5 flaggedBefore .linear none #[reform] (baseline := some b) with
    | .ok e =>
      s.check "a frozen trend fitted across a break is not read"
        (!e.comparable && e.fittedAcross == #[.annual 2012] && e.meanGap.isNone &&
          e.outsideBand == 0)
    | .error err => s.check "evaluate a frozen trend across a break" false err
    -- Fitted again from the break on, it spans none.
    match frozenOn flaggedBefore with
    | some b' =>
      s.check "a trend refrozen from the break does not span it"
        (b'.trend.fit.n == 3 && (b'.breaksWithin flaggedBefore.observations).isEmpty)
    | none => s.check "refreeze from the break" false
  -- A break in 2012, among the years before: the trend is fitted to 2012–2014 only.
  let flaggedBefore := { line with observations := line.observations.modify 2 fun o =>
    { o with flag := some "b" } }
  match eval flaggedBefore .linear with
  | .ok e =>
    s.check "a break before the reform starts the fit"
      (e.comparable && e.pre.any (·.first == .annual 2012) && e.pre.any (·.n == 3) &&
        (e.meanGap.map (approx · 5 1e-6)) == some true) s!"{e.pre.map (·.n)} {e.meanGap}"
  | .error err => s.check "evaluate a break before" false err
  let event := { reform with kind := .event }
  match evaluate event "x" "" 5 flaggedBefore .linear (some .linear) #[event] with
  | .ok e =>
    s.check "the notes of an event call it an event"
      (e.notes.any (·.startsWith "Only 3 observations before the event") &&
        !e.notes.any (·.contains "reform")) s!"{e.notes}"
  | .error err => s.check "evaluate an event" false err
  s.check "overlapping reforms" (overlappingReforms reform #["x"] 5 #[reform, other, far] == #["s"])
  let recession : Reform := { reform with
    id := "c", date := "2016-06-01", kind := .event, indicators := #["y"], economyWide := true }
  let unrelated := { reform with id := "u", date := "2016-06-01", indicators := #["y"] }
  s.check "an economy-wide event overlaps every series"
    (overlappingReforms reform #["x"] 5 #[reform, recession, unrelated] == #["c"])
  s.check "a comparison overlaps by either group"
    (overlappingReforms reform #["z", "y"] 5 #[reform, unrelated] == #["u"])
  -- In effect from 4 September 2015: the year 2015 is after it, not part of the trend.
  let september := { reform with date := "2015-09-04" }
  match evaluate september "x" "" 5 line .linear (some .linear) #[september] with
  | .ok e =>
    s.check "a year straddling the reform is not fitted"
      (e.pre.any (·.last == .annual 2014) &&
        e.points.any fun p => p.period == .annual 2015 && p.post && p.gap.isSome)
      s!"{e.pre.map (·.last)}"
  | .error err => s.check "evaluate a reform in September" false err
  s.check "a period ends with its last month"
    (approx (Period.annual 2015).endpoint 2016 && approx (Period.quarter 2015 1).endpoint 2015.25)
  let census := annualSeries "population" [(2010, 81.8), (2011, 80.3), (2012, 80.4)]
  let source : Link := { label := "", url := "" }
  let census2011 : SeriesBreak := ⟨"DE", "population", .annual 2011, "", source⟩
  let marked := census.withBreaks #[census2011]
  s.check "a recorded break is flagged"
    (marked.observations.map (·.isBreak) == #[false, true, false])
  -- Steady growth of 5% a year: on track for constant growth, above a straight line.
  let growing := yearly fun y => 100 * Float.pow 1.05 (y - 2010).toFloat
  match eval growing .exponential, eval growing .linear with
  | .ok ex, .ok lin =>
    s.check "exponential fits steady growth"
      ((ex.meanGap.map (approx · 0 1e-6)) == some true && ex.outsideBand == 0) s!"{ex.meanGap}"
    s.check "exponential rate per year" ((ex.preTrend.map (approx ·.perYear 5 1e-6)) == some true)
    s.check "a line falls behind steady growth" (lin.meanGap.any (· > 1))
  | _, _ => s.check "evaluate growth" false
  -- A rate around 2 that moves to around 5.
  let rate := yearly (measure := .growth) fun y =>
    (if y ≥ 2015 then 5 else 2) + (if y % 2 == 0 then 0.5 else -0.5)
  match eval rate .level with
  | .ok e =>
    -- 2.5, 1.5, 2.5, 1.5, 2.5 before; 4.5, 5.5, 4.5, 5.5, 4.5 after.
    let onMean (p : EvalPoint) : Bool := !p.post || p.trend.any (approx · 2.1)
    s.check "level compares with the mean before" (e.points.all onMean)
      s!"{e.points.map (·.trend)}"
    s.check "level gap" ((e.meanGap.map (approx · 2.8 1e-9)) == some true) s!"{e.meanGap}"
    s.check "level notes no R²" (!e.notes.any (·.startsWith "The series did not follow"))
  | .error err => s.check "evaluate level" false err
  -- A share falling by 3 points a year would cross 0 by 2018.
  let share := yearly (measure := .share) (bounded := true) fun y =>
    max 1 (12 - 3 * (y - 2010).toFloat)
  let nonNegative (p : EvalPoint) : Bool := p.trend.all (· ≥ 0) && p.lower.all (· ≥ 0)
  match eval share .linear with
  | .ok e => s.check "bounded trend stops at 0" (e.points.all nonNegative)
  | .error err => s.check "evaluate bounded" false err
  let negative := yearly fun y => (y - 2012).toFloat
  match eval negative .exponential with
  | .ok e =>
    s.check "exponential falls back to a line on values ≤ 0"
      (e.model == .linear && !e.notes.isEmpty)
  | .error err => s.check "evaluate negative" false err
  let ind : Indicator := { id := "x", name := "", description := "", category := .economy,
                           unit := "u", sources := #[] }
  s.check "levels grow" (suggestedTrend ind (yearly Nat.toFloat) == .exponential)
  s.check "a change of a level is a rate"
    (suggestedTrend ind { yearly Nat.toFloat with measure := .growth } == .level)
  s.check "the indicator's choice wins"
    (suggestedTrend { ind with trend := some .linear } (yearly Nat.toFloat) == .linear)
  -- Announced in 2013, in effect from 2015: the trend ends before the announcement.
  let announced := { reform with announced := some "2013-01-01" }
  let kinked := yearly fun y => (y - 2000).toFloat + (if y ≥ 2013 then 3 else 0)
  match evaluate announced "x" "" 5 kinked .linear (some .linear) #[announced] with
  | .ok e =>
    s.check "fitted before the announcement"
      (approx e.fittedBefore 2013 && e.pre.any (·.last == .annual 2012))
    s.check "the years between show against the trend, without a gap"
      (e.points.any fun p => p.period == .annual 2013 && p.trend.isSome && p.gap.isNone)
    s.check "the gap includes the anticipation" ((e.meanGap.map (approx · 3 1e-6)) == some true)
      s!"{e.meanGap}"
  | .error err => s.check "evaluate announced" false err
  -- Frozen on the data until 2014; the data before are revised afterwards, the trend is not.
  match freeze reform "x" "" "2014-12-31" 5 (yearly fun y => (y - 2000).toFloat) .linear with
  | none => s.check "freeze" false "no baseline"
  | some b =>
    s.check "freeze fits the years before"
      (b.dataUntil == .annual 2014 && b.frozenAt == "2014-12-31")
    let revised := yearly fun y => (y - 2000).toFloat + (if y < 2015 then 10 else 5)
    match evaluate reform "x" "" 5 revised .linear none #[reform] (some b) with
    | .ok e =>
      s.check "frozen trend is extended unchanged" ((e.meanGap.map (approx · 5 1e-6)) == some true)
        s!"{e.meanGap}"
      s.check "frozen trend is reported" (e.frozenAt == some "2014-12-31")
    | .error err => s.check "evaluate frozen" false err
  -- Every four years: the window widens until three observations fit.
  let sparse : Transformed := { yearly Nat.toFloat with
    observations := obs [(.annual 2006, 6), (.annual 2010, 10), (.annual 2014, 14)] }
  s.check "freeze widens the window for a sparse survey"
    ((freeze reform "x" "" "t" 5 sparse .linear).any (·.dataUntil == .annual 2014))
  -- Comparisons: a ratio for amounts, a difference for shares.
  let bottom : Transformed := { yearly fun _ => 50 with measure := .level }
  let middle : Transformed := { yearly fun _ => 200 with measure := .level }
  s.check "comparison of amounts is a ratio"
    ((Comparison.series bottom middle).toOption.any fun t => t.observations.all (·.value == 25))
  let a : Transformed := { yearly fun _ => 20 with measure := .share }
  let b : Transformed := { yearly fun _ => 12 with measure := .share }
  s.check "comparison of shares is a difference"
    ((Comparison.series a b).toOption.any fun t => t.observations.all (·.value == 8))
  s.check "comparison needs the same kind" (Comparison.series a bottom matches .error _)

def worldBankFixture : String :=
  "[{\"page\":1,\"pages\":1,\"per_page\":20000,\"total\":3,\"lastupdated\":\"2026-10-08\"},\
  [{\"indicator\":{\"id\":\"SP.DYN.LE00.IN\",\"value\":\"Life expectancy at birth\"},\
  \"date\":\"2024\",\"value\":null,\"obs_status\":\"\"},\
  {\"indicator\":{\"id\":\"SP.DYN.LE00.IN\",\"value\":\"Life expectancy at birth\"},\
  \"date\":\"2023\",\"value\":81.2,\"obs_status\":\"\"},\
  {\"indicator\":{\"id\":\"SP.DYN.LE00.IN\",\"value\":\"Life expectancy at birth\"},\
  \"date\":\"2022\",\"value\":80.7,\"obs_status\":\"E\"}]]"

def eurostatFixture : String :=
  "{\"version\":\"2.0\",\"label\":\"Monthly minimum wages\",\"updated\":\"2026-01-30\",\
  \"value\":{\"0\":1473,\"2\":1584},\"status\":{\"2\":\"p\"},\
  \"id\":[\"freq\",\"currency\",\"geo\",\"time\"],\"size\":[1,1,1,3],\
  \"dimension\":{\"freq\":{\"category\":{\"index\":{\"S\":0}}},\
  \"currency\":{\"category\":{\"index\":{\"EUR\":0}}},\
  \"geo\":{\"category\":{\"index\":{\"DE\":0}}},\
  \"time\":{\"category\":{\"index\":{\"2015-S1\":0,\"2015-S2\":1,\"2016-S1\":2}}}}}"

def oecdFixture : String :=
  "STRUCTURE,STRUCTURE_ID,STRUCTURE_NAME,REF_AREA,Reference area,HOUSEHOLD_TYPE,Household type,\
  TIME_PERIOD,Time period,OBS_VALUE,Observation value,OBS_STATUS,Observation status\r\n\
  DATAFLOW,OECD:DF_IA(1.0),Adequacy of minimum income benefits,DEU,Germany,S_C0,\
  \"Single person, no children\",2024,,12702,,A,Normal value\r\n\
  DATAFLOW,OECD:DF_IA(1.0),Adequacy of minimum income benefits,DEU,Germany,S_C0,\
  \"Single person, no children\",2023,,11970,,E,Estimated\r\n\
  DATAFLOW,OECD:DF_IA(1.0),Adequacy of minimum income benefits,DEU,Germany,S_C0,\
  \"Single person, no children\",2022,,,,M,Missing\r\n"

def owidFixture : String :=
  "entity,code,year,libdem_vdem__estimate_best,owid_region\n\
  France,FRA,2024,0.8,Europe\n\
  Germany,DEU,2025,0.84,Europe\n\
  Germany,DEU,2024,0.85,Europe\n\
  Germany,DEU,2023,,Europe\n"

def rsfFixture : String :=
  "\uFEFFISO;Score 2025;Rank;Safety;Rank_Saf;Country_EN\n\
  NOR;92,31;1;93,1;3;Norway\n\
  DEU;83,85;11;90,8;20;Germany\n"

def dawumFixture : String :=
  "{\"Database\":{\"Last_Update\":\"2026-11-01T15:34:27+01:00\"},\
  \"Parliaments\":{\"0\":{\"Shortcut\":\"Bundestag\"}},\
  \"Parties\":{\"1\":{\"Shortcut\":\"CDU/CSU\"}},\
  \"Surveys\":{\
  \"1\":{\"Date\":\"2026-10-31\",\"Parliament_ID\":\"0\",\"Results\":{\"1\":20}},\
  \"2\":{\"Date\":\"2026-10-02\",\"Parliament_ID\":\"0\",\"Results\":{\"1\":24}},\
  \"3\":{\"Date\":\"2026-09-15\",\"Parliament_ID\":\"0\",\"Results\":{\"1\":25}},\
  \"4\":{\"Date\":\"2026-10-10\",\"Parliament_ID\":\"8\",\"Results\":{\"1\":30}}}}"

def parsers (s : Suite) : IO Unit := do
  match Ingest.Owid.parse owidFixture "DEU" "libdem_vdem__estimate_best" with
  | .error e => s.check "owid parse" false e
  | .ok o =>
    s.check "owid one country, empty values dropped, sorted"
      (o.map (·.period) == #[.annual 2024, .annual 2025] && o.map (·.value) == #[0.85, 0.84])
  s.check "owid unknown column" (Ingest.Owid.parse owidFixture "DEU" "nope" matches .error _)
  s.check "rsf score with decimal comma"
    ((Ingest.Rsf.parse rsfFixture "DEU" "Score").toOption == some (some 83.85))
  s.check "rsf safety" ((Ingest.Rsf.parse rsfFixture "DEU" "Safety").toOption == some (some 90.8))
  s.check "rsf missing country" ((Ingest.Rsf.parse rsfFixture "XYZ" "Score").toOption == some none)
  s.check "latin-1 decoded" (Ingest.decode ⟨#[0x4c, 0xe9, 0x6f]⟩ == "Léo")
  match Json.parse dawumFixture >>= (Ingest.Dawum.parse · "0" "1") with
  | .error e => s.check "dawum parse" false e
  | .ok (label, updated, o) =>
    s.check "dawum monthly means of one parliament"
      (o.map (·.period) == #[.month 2026 9, .month 2026 10] && o.map (·.value) == #[25, 22])
      s!"{o.map (·.value)}"
    s.check "dawum label" (label == "Polls for the Bundestag: CDU/CSU")
    s.check "dawum updated" (updated == some "2026-11-01T15:34:27+01:00")
  s.check "csv quotes" (Ingest.csvRows "a,\"b, \"\"c\"\"\",d\n1,2,3" ==
    #[#["a", "b, \"c\"", "d"], #["1", "2", "3"]])
  let twoAreas := oecdFixture ++
    "DATAFLOW,OECD:DF_IA(1.0),Adequacy of minimum income benefits,FRA,France,S_C0,\
    \"Single person, no children\",2024,,10000,,A,Normal value\r\n"
  match Ingest.Oecd.parseAreas twoAreas with
  | .error e => s.check "oecd areas parse" false e
  | .ok (label, areas) =>
    s.check "oecd areas label" (label == "Adequacy of minimum income benefits")
    s.check "oecd areas split" (areas.map (·.1) == #["DEU", "FRA"])
    s.check "oecd areas values"
      (areas.map (·.2.map (·.value)) == #[#[11970, 12702], #[10000]])
  match Ingest.Oecd.parse oecdFixture with
  | .error e => s.check "oecd parse" false e
  | .ok (label, o) =>
    s.check "oecd label" (label == "Adequacy of minimum income benefits")
    s.check "oecd values sorted, empty dropped"
      (o.map (·.period) == #[.annual 2023, .annual 2024] && o.map (·.value) == #[11970, 12702])
    s.check "oecd status as flag" (o.map (·.flag) == #[some "e", none])
  let spec : SourceSpec :=
    { provider := .oecd, dataset := "OECD.ELS.JAI,DF_IA",
      filters := #[{ key := "", value := "GMINISJF" }, { key := "", value := "A" }],
      fromYear := some 2002 }
  s.check "oecd url" (Ingest.Oecd.url "DEU" spec == "https://sdmx.oecd.org/public/rest/data/\
    OECD.ELS.JAI,DF_IA/DEU.GMINISJF.A?format=csvfilewithlabels&startPeriod=2002")
  match Json.parse worldBankFixture >>= Ingest.WorldBank.parse with
  | .error e => s.check "world bank parse" false e
  | .ok (label, updated, o) =>
    s.check "world bank label" (label == "Life expectancy at birth")
    s.check "world bank updated" (updated == some "2026-10-08")
    s.check "world bank nulls dropped and sorted"
      (o.map (·.period) == #[.annual 2022, .annual 2023] && o.map (·.value) == #[80.7, 81.2])
    s.check "world bank flag" (o[0]?.bind (·.flag) == some "E")
  match Json.parse eurostatFixture >>= Ingest.Eurostat.parse with
  | .error e => s.check "eurostat parse" false e
  | .ok (_, _, o) =>
    s.check "eurostat values by time index"
      (o.map (·.period) == #[.half 2015 1, .half 2016 1] && o.map (·.value) == #[1473, 1584])
    s.check "eurostat status" (o[1]?.bind (·.flag) == some "p")
  let open_ := eurostatFixture.replace "\"size\":[1,1,1,3]" "\"size\":[1,2,1,3]"
  s.check "eurostat open dimension rejected"
    ((Json.parse open_ >>= Ingest.Eurostat.parse) matches .error _)

def handlers (s : Suite) : IO Unit := do
  let (store, problems) ← Store.load "data"
  s.check "store parses" problems.isEmpty s!"{problems}"
  let german := (store.ofCountry "DE").size
  -- An indicator extracted from files covers only the countries that have its file.
  let coversGermany (i : Indicator) : IO Bool := i.sources.anyM fun spec =>
    if spec.provider == .file then
      System.FilePath.pathExists (spec.dataset.replace "{country}" "DE")
    else pure true
  let expected := (← Catalog.indicators.filterM coversGermany).size
  s.check "store has every catalog series for DE" (german == expected) s!"{german} of {expected}"
  let get (path : List String) (params : List (String × String) := []) :=
    Api.handle store path fun k => (params.find? (·.1 == k)).map (·.2)
  let pensions : Api.Reply := get ["countries", "DE", "pensions"]
  s.check "pensions" (pensions.status == 200)
  match fromJson? (α := Pensions.PensionComparison) pensions.body with
  | .error e => s.check "pensions parse" false e
  | .ok p =>
    s.check "pensions cover every country" (p.countries.size == Catalog.countries.size)
    s.check "pensions: Germany's cost is normalised"
      ((p.countries.find? (·.country == "DE")).any (·.publicCost.isSome))
    s.check "pensions: Germany's wage bill return" (p.returns.any (·.entry.id == "de-wage-bill"))
    s.check "pensions: Germany's accounts" (p.accounts.size == 3)
    s.check "pensions: frontiers drawn" (!p.publicFrontier.isEmpty && !p.totalFrontier.isEmpty)
    s.check "pensions: median frontiers drawn"
      (!p.publicMedianFrontier.isEmpty && !p.totalMedianFrontier.isEmpty)
  s.check "health" ((get ["health"]).status == 200)
  s.check "unknown country" ((get ["countries", "XX"]).status == 404)
  s.check "unknown route" ((get ["nope"]).status == 404)
  s.check "series" ((get ["countries", "DE", "series", "life-expectancy"]).status == 200)
  s.check "bad transform"
    ((get ["countries", "DE", "series", "cpi"] [("transform", "bogus")]).status == 400)
  s.check "bad window"
    ((get ["countries", "DE", "reforms", "hartz-iv-2005"] [("window", "x")]).status == 400)
  match fromJson? (α := Array Api.SeriesView)
      (get ["countries", "DE", "families", "housing-overburden"]).body with
  | .ok views =>
    s.check "family lists members, then the total"
      (views.map (·.indicator) == #["housing-overburden-q1", "housing-overburden-q2",
        "housing-overburden-q3", "housing-overburden-q4", "housing-overburden-q5",
        "housing-cost-overburden"])
  | .error e => s.check "family decodes" false e
  s.check "family in real terms"
    ((get ["countries", "DE", "families", "income-distribution"] [("transform", "real")]).status
      == 200)
  s.check "unknown family" ((get ["countries", "DE", "families", "nope"]).status == 404)
  match fromJson? (α := Api.ReformDetail)
      (get ["countries", "DE", "reforms", "income-tax-reform-2027"]).body with
  | .ok d =>
    -- Net earnings break in 2024: two years since are too few for a trend to freeze.
    s.check "upcoming reform evaluated against frozen trends"
      (d.evaluations.any (·.frozenAt.isSome) &&
        d.evaluations.all fun e => e.frozenAt.isSome || e.preTrend.isNone)
    s.check "no trend frozen across the break in net earnings"
      (d.evaluations.any fun e => e.indicator == "net-earnings" && e.preTrend.isNone)
    s.check "frozen trend projected into the years to come"
      (d.evaluations.all fun e => e.preTrend.isNone || e.projection.any fun p => p.t > 2027)
    s.check "upcoming reform has its comparison"
      (d.comparisons.map (·.indicator) == #["families-to-childless"])
  | .error e => s.check "reform detail decodes" false e
  s.check "comparison as an evaluation"
    ((get ["countries", "DE", "reforms", "minimum-wage-2026-2027", "evaluation"]
      [("indicator", "earnings-bottom-to-middle")]).status == 200)
  s.check "bad model"
    ((get ["countries", "DE", "reforms", "hartz-iv-2005"] [("model", "cubic")]).status == 400)
  let evalModel (params : List (String × String)) :=
    let reply := get ["countries", "DE", "reforms", "covid-19-2020", "evaluation"]
      (("indicator", "government-balance") :: params)
    (fromJson? (α := Evaluation) reply.body).toOption.map fun e => (e.model, e.suggested)
  s.check "budget balance suggests a level" (evalModel [] == some (.level, .level))
  s.check "a model can be asked for"
    (evalModel [("model", "linear")] == some (.linear, .level))
  for r in Catalog.reforms do
    let reply := get ["countries", r.country, "reforms", r.id]
    s.check s!"reform detail {r.id}" (reply.status == 200)
    for i in r.indicators do
      s.check s!"reform {r.id} names a known indicator {i}" (Catalog.indicator? i).isSome
  -- Rates are compared in points, not percent.
  let compare := get ["countries", "DE", "compare"] [("from", "2000"), ("to", "2020")]
  match fromJson? (α := Array Api.YearComparison) compare.body with
  | .error e => s.check "compare decodes" false e
  | .ok rows =>
    let rate := rows.find? (·.indicator == "unemployment-rate")
    s.check "compare rate has no relative change" (rate.any (·.pctChange.isNone))
    let wage := rows.find? (·.indicator == "net-earnings")
    s.check "compare nominal has a real change" (wage.any (·.realPctChange.isSome))

def pensions (s : Suite) : IO Unit := do
  -- B costs more than A for less; D ties C on cost with less; E ties A exactly.
  let pts := #[("A", 10, 80), ("B", 20, 70), ("C", 30, 95), ("D", 30, 90), ("E", 10, 80),
    ("F", 5, 60)]
  s.check "frontier keeps the undominated, cheapest first"
    (Pensions.frontier pts == #["F", "A", "E", "C"])
  s.check "frontier of nothing" (Pensions.frontier #[] == #[])
  let l : Pensions.LifeCycle := {}
  s.check "no return gives back what was paid in" (approx (l.pensionPerUnit 0) 1)
  s.check "contribution rate at 1%" (approx (l.contributionRate 1) 21.5 0.05)
    s!"{l.contributionRate 1}"
  s.check "a higher return needs less"
    ((Pensions.curve l).toList.zip (Pensions.curve l).toList.tail |>.all fun (a, b) =>
      b.contributionRate < a.contributionRate)
  let doubled :=
    annualSeries "w" ((List.range 21).map fun i => (2000 + i, Float.pow 2 (i.toFloat / 20)))
  let flat := annualSeries "cpi" ((List.range 22).map fun i => (2000 + i, 100))
  match Pensions.realGrowth doubled flat with
  | some (a, b, g) =>
    s.check "real growth period" (a == 2000 && b == 2020)
    s.check "real growth rate" (approx g ((Float.pow 2 (1 / 20) - 1) * 100))
  | none => s.check "real growth" false "none"
  s.check "real growth needs the years" (Pensions.realGrowth doubled flat 30).isNone
  -- Ending in 2010 takes the levels of 1990 and 2010: 1990 is missing, so ten years fit.
  match Pensions.realGrowth doubled flat 10 (some 2010) with
  | some (a, b, g) =>
    s.check "real growth up to an end year" (a == 2000 && b == 2010)
    s.check "real growth rate up to an end year" (approx g ((Float.pow 2 (1 / 20) - 1) * 100))
  | none => s.check "real growth up to an end year" false "none"
  s.check "real growth, end year too early" (Pensions.realGrowth doubled flat 20 (some 2010)).isNone
  s.check "real growth between two years"
    ((Pensions.realGrowthBetween doubled flat 2000 2020).any (approx · ((Float.pow 2 (1 / 20) - 1) * 100)))
  s.check "real growth between, reversed" (Pensions.realGrowthBetween doubled flat 2020 2000).isNone
  -- Recomputed independently: 26.93% at 1% with 25 years of retirement, 20.85% at 1.754%.
  let longer := Pensions.LifeCycle.longerRetirement
  s.check "longer retirement at 1%" (approx (longer.contributionRate 1) 26.93 0.01)
    s!"{longer.contributionRate 1}"
  s.check "longer retirement at 1.754%" (approx (longer.contributionRate 1.754) 20.85 0.01)
  s.check "median odd" (Pensions.median #[3, 1, 2] == some 2)
  s.check "median even" (Pensions.median #[4, 1, 3, 2] == some 2.5)
  s.check "median empty" (Pensions.median #[]).isNone
  let series : List (String × Series) :=
    [("public-pension-spending", annualSeries "p" [(2020, 9), (2021, 10)]),
     ("old-age-dependency", annualSeries "d" [(2021, 40), (2022, 41)]),
     ("private-pension-spending", annualSeries "q" [(2019, 2)]),
     ("old-age-relative-income", annualSeries "i" [(2022, 80)]),
     ("gdp-current", annualSeries "g" [(2021, 125)]),
     -- The GNI of 2020 must not be set against the GDP of 2021.
     ("gni-current", annualSeries "n" [(2020, 50), (2021, 100)]),
     -- 2023 has no median of everyone: the ratio is of 2022.
     ("median-income-66", annualSeries "m" [(2022, 18), (2023, 30)]),
     ("median-income-oecd", annualSeries "t" [(2021, 10), (2022, 20)])]
  let c : Country :=
    { code := "XX", iso3 := "XXX", name := "X", nativeName := "X", currency := "X" }
  let r := Pensions.countryPensions c (fun id => (series.find? (·.1 == id)).map (·.2)) #[]
  s.check "GDP over GNI of the same year" (r.gdpToGni.any (approx · 1.25))
  s.check "cost per old person, in GNI" (r.publicCost.any (approx · 31.25))
  s.check "private spending within two years" (r.totalCost.any (approx · 37.5))
  s.check "cost per point of income" (r.costPerIncomePoint.any (approx · 39.0625))
  let noGni := Pensions.countryPensions c
    (fun id => if id == "gni-current" then none else (series.find? (·.1 == id)).map (·.2)) #[]
  s.check "no GNI, no cost" (noGni.publicCost.isNone && noGni.totalCost.isNone)
  s.check "no wage bill, no return" r.wageBillReturn.isNone
  s.check "median income of the old, in a year both have"
    (r.medianIncome.any fun d => d.year == 2022 && approx d.value 90)
  -- The four sources of income, all of one year: 2022 lacks work, so 2021 is taken.
  let sources : List (String × Series) :=
    [("old-age-income-public", annualSeries "a" [(2021, 60), (2022, 61)]),
     ("old-age-income-occupational", annualSeries "b" [(2021, 10), (2022, 11)]),
     ("old-age-income-capital", annualSeries "c" [(2021, 10), (2022, 9)]),
     ("old-age-income-work", annualSeries "d" [(2020, 21), (2021, 20)])]
  let withSources := Pensions.countryPensions c
    (fun id => ((series ++ sources).find? (·.1 == id)).map (·.2)) #[]
  s.check "income sources of one year"
    (withSources.incomeSources.any fun i => i.year == 2021 && i.shares == #[60, 10, 10, 20])
  s.check "no income sources without all four" r.incomeSources.isNone
  let comp := annualSeries "w" ((List.range 21).map fun i => (2004 + i, Float.pow 2 (i.toFloat / 20)))
  let cpi := annualSeries "cpi" ((List.range 22).map fun i => (2004 + i, 100))
  let withWages := Pensions.countryPensions c
    (fun id => if id == "compensation-of-employees" then some comp
      else if id == "cpi" then some cpi else none) #[] (wageBillEnd := some 2024)
  s.check "wage-bill period names the years of growth"
    (withWages.wageBillReturn.any (·.period == "2005–2024"))

def catalogIntegrity (s : Suite) : IO Unit := do
  let ids := Catalog.indicators.map (·.id)
  s.check "indicator ids unique" (ids.toList.eraseDups.length == ids.size)
  let rids := Catalog.reforms.map fun r => (r.country, r.id)
  s.check "reform ids unique" (rids.toList.eraseDups.length == rids.size)
  for r in Catalog.reforms do
    s.check s!"reform {r.id} has a date" (fractionalYearOfDate? r.date).isSome
    s.check s!"reform {r.id} has a known country" (Catalog.country? r.country).isSome
  for r in Catalog.reforms do
    for c in r.comparisons do
      s.check s!"reform {r.id} compares known indicators"
        ((Catalog.indicator? c.treated).isSome && (Catalog.indicator? c.control).isSome)
    for e in r.expectations do
      s.check s!"reform {r.id} expects something of a known series {e.indicator}"
        (r.indicators.contains e.indicator || r.comparisons.any (·.id == e.indicator))
    if let some a := r.announced then
      s.check s!"reform {r.id} is announced before it takes effect"
        ((fractionalYearOfDate? a).any fun a => (fractionalYearOfDate? r.date).any (a ≤ ·))
  let returnIds := Catalog.realReturns.map (·.id)
  s.check "return ids unique" (returnIds.toList.eraseDups.length == returnIds.size)
  for c in Catalog.contributionRates.map (·.country) ++ Catalog.realReturns.map (·.country) ++
      Catalog.taxFinancing.map (·.country) ++ Catalog.pensionAccounts.map (·.country) do
    s.check s!"pension figure of a known country {c}" (Catalog.country? c).isSome
  for i in Pensions.indicatorIds.push Pensions.cpiId do
    s.check s!"pension indicator {i} is in the catalog" (Catalog.indicator? i).isSome
  for f in Catalog.families do
    let ids := f.members ++ f.total.toArray
    s.check s!"family {f.id} has its headline" (f.headline.all ids.contains)
    for id in ids do
      let i := Catalog.indicator? id
      s.check s!"family {f.id} member {id} names the family"
        (i.any fun i => i.family == some f.id && i.group.isSome)
  for i in Catalog.indicators do
    if let some f := i.family then
      s.check s!"indicator {i.id} is in its family"
        ((Catalog.family? f).any fun f => (f.members ++ f.total.toArray).contains i.id)

def crises (s : Suite) : IO Unit := do
  let growth := annualSeries "gdp-growth" [(2000, 1), (2001, -1), (2002, -2), (2003, 1),
    (2004, 1), (2005, 2), (2006, 1)]
  let inflation := annualSeries "inflation" [(2000, 2), (2001, 2), (2002, 3), (2003, 6),
    (2004, 2), (2005, 2), (2006, 7)]
  let named : Reform :=
    { id := "shock", country := "DE", title := "Shock", nativeTitle := "", date := "2000-06-01",
      kind := .event, category := .economy, summary := "", indicators := #[],
      crisis := some { domain := .economy, basis := "" } }
  let eps := Crises.economic (some growth) (some inflation) 5 #[named]
  s.check "economic crises are runs of years"
    (eps.map (fun e => (e.firstYear, e.lastYear)) == #[(2001, 2003), (2006, 2006)])
  s.check "an economic crisis is named by an event the year before it"
    (eps.map (·.title) == #["Shock", "Inflation 2006"])
  s.check "an economic crisis says why" (eps[0]?.any (·.basis.startsWith "2001: GDP −1.0%"))
  let war : Reform := { named with
    id := "war", date := "2002-03-01", category := .politics,
    crisis := some { domain := .war, lastYear := some 2004, basis := "" } }
  let open_ : Reform := { named with
    id := "open", date := "2005-01-01",
    crisis := some { domain := .terror, ongoing := true, basis := "" } }
  let all := Crises.catalogued #[named, war, open_] 2008 ++ eps
  s.check "catalogued crises leave the economy to the series"
    ((Crises.catalogued #[named] 2008).isEmpty)
  s.check "an ongoing crisis lasts until the last year counted"
    ((Crises.catalogued #[open_] 2008).any (·.lastYear == 2008))
  let years := Crises.byYear all 2000 2009
  s.check "domains in crisis per year"
    ((years.find? (·.year == 2002)).map (·.domains) == some #[.war, .economy])
  let decades := Crises.byDecade all years 2000 2009 fun d => if d == .economy then 2001 else 2000
  match decades[0]? with
  | none => s.check "a decade" false
  | some d =>
    s.check "crises counted in the decade they began" (d.total == 4)
    s.check "years in crisis" (d.yearsInCrisis == 8) s!"{d.yearsInCrisis}"
    s.check "most domains at once" (d.mostConcurrent == 2)
    s.check "a domain counted late is incomplete" (d.incomplete == #[.economy])
    s.check "a decade is counted from the year every domain is" (d.fromYear == 2001)
    s.check "no crisis follows from another" (d.distinct == d.total)
  -- An event of the run's first year names it; a later one is only mentioned.
  let later : Reform := { named with id := "later", title := "Later", date := "2002-06-01" }
  let eps2 := Crises.economic (some growth) (some inflation) 5 #[later]
  s.check "a later event does not name an economic crisis"
    (eps2[0]?.map (·.title) == some "Recession and inflation 2001–2003 (Later in 2002)")
      s!"{eps2.map (·.title)}"
  s.check "a later event is still among the crisis' events"
    (eps2[0]?.map (·.events) == some #["later"])
  -- A crisis that follows from another of another domain is counted once per event.
  let refugees : Reform := { named with
    id := "refugees", date := "2003-01-01", category := .demography,
    crisis := some { domain := .refugees, linkedTo := some "war", basis := "" } }
  let shock : Reform := { named with
    crisis := some { domain := .economy, linkedTo := some "war", basis := "" } }
  let linked := Crises.catalogued #[war, refugees] 2008 ++
    Crises.economic (some growth) (some inflation) 5 #[shock]
  s.check "an economic crisis takes the link of its event"
    ((linked.find? (·.id == "economy-2001")).any (·.linkedTo == some "war"))
  -- An event later in the run does not lend it its link.
  let laterShock : Reform := { later with
    crisis := some { domain := .economy, linkedTo := some "war", basis := "" } }
  s.check "an economic crisis takes no link from a later event"
    ((Crises.economic (some growth) (some inflation) 5 #[laterShock])[0]?.any
      (·.linkedTo == none))
  match (Crises.byDecade linked (Crises.byYear linked 2000 2009) 2000 2009 fun _ => 2000)[0]? with
  | none => s.check "a decade" false
  | some d =>
    s.check "linked crises are counted once per event" (d.total == 4 && d.distinct == 2)
      s!"{d.total} {d.distinct}"
  s.check "a link to a crisis not counted counts on its own"
    ((Crises.byDecade (Crises.catalogued #[refugees] 2008) #[] 2000 2009 fun _ => 2000)[0]?.any
      (·.distinct == 1))
  s.check "a war counts from its first qualifying year"
    ((Crises.catalogued #[{ war with
        crisis := some { domain := .war, firstYear := some 2003, lastYear := some 2004,
                         basis := "" } }] 2008)[0]?.any (·.firstYear == 2003))
  -- The Poisson range: for a mean of 6, P(X ≤ 1) = 0.017, P(X ≤ 2) = 0.062, P(X ≤ 9) = 0.916,
  -- P(X ≤ 10) = 0.957.
  s.check "Poisson range of a mean of 6" (Crises.poissonRange 6 0.9 == (2, 10))
    s!"{Crises.poissonRange 6 0.9}"
  s.check "Poisson range of a mean of 3.6" (Crises.poissonRange 3.6 0.9 == (1, 7))
    s!"{Crises.poissonRange 3.6 0.9}"
  -- The busiest of two spans of 2 years at 0.5 a year: P(X < 2 | λ = 1) = 2/e, so the chance
  -- that one of them brings 2 or more is 1 − (2/e)² = 0.4587.
  s.check "chance of the busiest span"
    ((Crises.busiestChance 0.5 #[2, 2] 2 2 - 0.4587).abs < 0.0001)
    s!"{Crises.busiestChance 0.5 #[2, 2] 2 2}"
  -- Spans of unequal length: 3 in 2 years asks for 3 in 2 years and 5 (4.5) in 3.
  s.check "chance of the busiest span, unequal spans"
    ((Crises.busiestChance 0.5 #[2, 3] 3 2 -
      (1 - Crises.poissonBelow 1 3 * Crises.poissonBelow 1.5 5)).abs < 1e-9)
  s.check "Poisson below" ((Crises.poissonBelow 1 2 - 2 / Float.exp 1).abs < 1e-9)
  -- Ties of the decades with the most or fewest crises a year are all reported.
  let dec (d n y : Nat) : CrisisDecade :=
    { decade := d, fromYear := d + 10 - y, throughYear := d + 9, counts := #[], total := n,
      distinct := n, yearsInCrisis := 0, mostConcurrent := 0, incomplete := #[] }
  let ds := #[dec 1950 3 10, dec 1960 6 10, dec 1980 3 10, dec 1990 9 10, dec 2020 6 5]
  s.check "the fewest crises a year, with ties"
    ((Analyses.Crises.extremes ds (·.total) false).map (·.decade) == #[1950, 1980])
  s.check "the most crises a year, a part decade"
    ((Analyses.Crises.extremes ds (·.total) true).map (·.decade) == #[2020])
  s.check "a part decade is named by its years"
    (Analyses.Crises.decadeName { dec 2020 8 10 with throughYear := 2025 } == "2020–2025" &&
      Analyses.Crises.decadeName (dec 1990 9 10) == "the 1990s")
  let (store, _) ← Store.load "data"
  let reply := Api.handle store ["countries", "DE", "crises"] fun _ => none
  match fromJson? (α := Api.CrisisOverview) reply.body with
  | .error e => s.check "crises decode" false e
  | .ok c =>
    s.check "crises from 1950" (c.decades[0]?.any (·.decade == 1950))
    s.check "every domain has a rule"
      (CrisisDomain.all.all fun d => c.criteria.any (·.domain == d))
    s.check "crises sorted by year"
      (c.episodes.toList.zip c.episodes.toList.tail |>.all fun (a, b) => a.firstYear ≤ b.firstYear)
  s.check "crises before 1950 rejected"
    ((Api.handle store ["countries", "DE", "crises"] fun k =>
      if k == "to" then some "1900" else none).status == 400)
  for r in Catalog.reforms do
    if let some c := r.crisis then
      s.check s!"crisis {r.id} is an event" (r.kind == .event)
      s.check s!"crisis {r.id} ends after it begins"
        (c.lastYear.all fun l => (Crises.yearOf? r.date).any (· ≤ l))
      s.check s!"crisis {r.id} qualifies within its span"
        (c.firstYear.all fun f => (Crises.yearOf? r.date).any (· ≤ f) &&
          c.lastYear.all (f ≤ ·))
      s.check s!"crisis {r.id} follows from a crisis of another domain"
        (c.linkedTo.all fun l => Catalog.reforms.any fun o =>
          o.id == l && o.crisis.any (·.domain != c.domain))

def site (s : Suite) : IO Unit := do
  s.check "format thousands" (formatNumber 12345.678 1 == "12 345.7")
  s.check "format a negative" (formatNumber (-2.25) 1 == "−2.3" || formatNumber (-2.25) 1 == "−2.2")
  s.check "format no minus for zero" (formatNumber (-0.04) 1 == "0.0")
  s.check "format carries" (formatNumber 999.96 1 == "1 000.0")
  s.check "format without decimals" (formatNumber 7 0 == "7")
  s.check "view files"
    (Site.viewFile "" == "published" && Site.viewFile "real,index:2015" == "real+index-2015")
  s.check "anchors" (Doc.anchorOf none "Cost and outcome" == "cost-and-outcome")
  -- A computation records what it reads, once each, and fails on what is missing.
  let obs : Array Observation :=
    #[{ period := .annual 2020, value := 1 }, { period := .annual 2021, value := 2 }]
  let provenance : Provenance :=
    { provider := "test", dataset := "t", label := "t", url := "u", retrievedAt := "" }
  let series : Series :=
    { country := "DE", indicator := "cpi", frequency := .annual, provenance, observations := obs }
  let store : Store := { series := ({} : Std.HashMap _ _).insert ("DE", "cpi") series }
  let counting : Calc Nat := do
    let a ← Calc.series "DE" "cpi"
    let _ ← Calc.series "DE" "cpi"
    Calc.step "counted" (some "n")
    return a.observations.size
  match counting.run store with
  | .ok (n, t) =>
    s.check "calc result" (n == 2)
    s.check "calc records a series once" (t.sources.size == 1 && t.series.size == 1)
    s.check "calc records steps" (t.steps.size == 1 && t.steps[0]!.formula == some "n")
  | .error e => s.check "calc runs" false e
  s.check "calc fails on a missing series" ((Calc.series "DE" "gdp" |>.run store) matches .error _)
  -- The whole site, from the stored data: every figure and number computes, every reference
  -- resolves, and the slugs are distinct.
  let (data, _) ← Store.load "data"
  match Site.build data Analyses.all Models.all with
  | .error es => s.check "site builds" false (es.toList.take 5 |> toString)
  | .ok files =>
    s.check "site builds" true
    s.check "site lists analyses" (files.any (·.1 == "analyses.json"))
    s.check "site has a page per analysis"
      ((files.filter fun f => f.1.toString.startsWith "analyses/").size == Analyses.all.size)
  for m in Models.all do
    s.check s!"model {m.id} has a summary and code" (!m.summary.isEmpty && !m.source.isEmpty)
  s.check "model ids distinct" ((Models.all.map (·.id)).toList.eraseDups.length == Models.all.size)

/-- The model of AI and the labour market: the port reproduces the study's own results (its
`ai-society run` on the same scenario files, to the six decimals it writes), every scenario is
valid, and the accounting identities the study proves hold along every path, to the 1e-12 of the
study's own tests. -/
def aiLabour (s : Suite) : IO Unit := do
  for sc in AiLabour.scenarios do
    s.check s!"scenario {sc.id} is valid" sc.params.validate.isEmpty
      (toString sc.params.validate)
  let last (p : AiLabour.Params) := (AiLabour.simulate p).records.back!
  -- `labor share, unemployment, GDP per adult` in the last year, as written by the study's
  -- `ai-society run scenarios/<id>.json` (and `scenarios/backtest/<id>.json`) at
  -- chrisflav/ai-and-society 3a6ebc58a2627d61cb2c5c897b266057184ee6eb. The study does not commit
  -- these results (its `results/` is ignored by git): rerun that commit to check them.
  let published : List (String × AiLabour.Params × Float × Float × Float) := [
    ("baseline", AiLabour.baseline, 0.539462, 0.040047, 4.272153),
    ("fast-ai", AiLabour.fastAi, 0.555718, 0.046865, 48.092989),
    ("slow-adoption", AiLabour.slowAdoption, 0.560145, 0.040867, 3.451436),
    ("new-tasks", AiLabour.newTasks, 0.55297, 0.04412, 3.735906),
    ("fast-ai-retraining", AiLabour.fastAiRetraining, 0.555801, 0.038229, 50.091913),
    ("fast-ai-ai-tax-ubi", AiLabour.fastAiTaxUbi, 0.553546, 0.046863, 48.250092),
    ("fast-ai-working-time", AiLabour.fastAiWorkingTime, 0.555736, 0.046865, 43.307797),
    ("computerisation", AiLabour.computerisation, 0.616783, 0.079795, 1.916019),
    ("computerisation-sbtc", AiLabour.computerisationSkillBias, 0.61969, 0.080042, 3.551486)]
  for (id, p, ls, u, y) in published do
    let r := last p
    s.check s!"{id} reproduces the study"
      (approx r.laborShare ls 1e-6 && approx r.unemploymentRate u 1e-6 &&
        approx (r.gdpPerAdult / y) 1 1e-6)
      s!"{r.laborShare} {r.unemploymentRate} {r.gdpPerAdult}"
  -- The variants of the analysis that the study also runs: the unemployment peaks of fast AI
  -- for other values of displacement and retraining, as its `docs/calibration.md` §3 gives them
  -- (to one decimal).
  for v in Analyses.AiLabour.variants do
    s.check s!"variant {v.id} is valid" v.params.validate.isEmpty (toString v.params.validate)
  let sensitivity : List (String × Float) := [("fast-displacement-low", 8.4),
    ("fast-displacement-high", 16.9), ("fast-retraining-slow", 17.7), ("fast-retraining-fast", 9.6)]
  for (id, peak) in sensitivity do
    match Analyses.AiLabour.variants.find? (·.id == id) with
    | none => s.check s!"variant {id} exists" false
    | some v =>
      let r := AiLabour.simulate v.params
      let pk := r.records.foldl (fun m x => max m x.unemploymentRate) 0 * 100
      s.check s!"variant {id} reproduces the study's peak" (approx pk peak 0.05) s!"{pk}"
  let paths := AiLabour.scenarios.map (fun sc => (sc.id, sc.params)) ++
    #[("computerisation", AiLabour.computerisation),
      ("computerisation-sbtc", AiLabour.computerisationSkillBias)] ++
    Analyses.AiLabour.variants.map (fun v => (v.id, v.params))
  for (id, p) in paths do
    let run := AiLabour.simulate p
    let worst (f : AiLabour.Flows → Float) : Float :=
      run.periods.foldl (fun m x => max m (f x).abs) 0
    let shares := worst fun x =>
      let a := x.accounts
      a.laborShare + a.capitalShare + a.aiShare + a.rentShare - 1
    let resource := worst fun x =>
      let a := x.accounts
      (a.output - (a.consumption + a.saving + a.govConsumption + a.vacancyCost + a.retraining)) /
        a.output
    let budget := worst fun x =>
      let a := x.accounts
      (a.taxRevenue - (a.govConsumption + a.benefits + a.ubi + a.retraining + a.lumpSum)) /
        a.output
    s.check s!"{id}: income shares add up to one" (shares < 1e-12) s!"max error {shares}"
    s.check s!"{id}: consumption, investment and spending exhaust output" (resource < 1e-12)
      s!"max relative error {resource}"
    s.check s!"{id}: the state's budget balances" (budget < 1e-12)
      s!"max relative error {budget}"
    s.check s!"{id}: automation stays within what AI can do"
      (run.records.all fun x => (x.automation.zip x.feasibleAutomation).all fun (a, f) =>
        0 ≤ a && a ≤ f + 1e-12 && f ≤ 1)
    s.check s!"{id}: structural unemployment is non-negative and at most all unemployment"
      (run.records.all fun x =>
        0 ≤ x.structuralUnemploymentRate &&
          x.structuralUnemploymentRate ≤ x.unemploymentRate + 1e-12)
  -- From `ai-society value-chain scenarios/value-chain/central.json` at the same commit.
  let vc := AiLabour.ValueChain.simulate AiLabour.fastAi AiLabour.ValueChain.central
  s.check "value chain reproduces the study"
    (approx vc.summary.workersShare 0.557769 1e-5 && approx vc.summary.consumersShare 0.273211 1e-5)
    s!"{vc.summary.workersShare} {vc.summary.consumersShare}"
  for v in AiLabour.ValueChain.scenarios do
    match AiLabour.scenario? v.economy with
    | none => s.check s!"value-chain scenario {v.id} runs on a known economy" false v.economy
    | some eco =>
      s.check s!"value-chain scenario {v.id} is valid" v.params.validate.isEmpty
      let run := AiLabour.ValueChain.simulate eco.params v.params
      let worst := run.years.foldl (fun m y =>
        let p := y.split
        let parts := #[p.workers, p.compute, p.providers, p.intermediaries, p.owners, p.consumers]
        let scale := max 1e-9 (parts.foldl (fun a x => max a x.abs) p.surplus.abs)
        max m ((parts.foldl (· + ·) 0 - p.surplus).abs / scale)) 0
      s.check s!"value-chain scenario {v.id}: the six parts add up to the surplus"
        (worst < 1e-12) s!"max relative error {worst}"

/-- A series of one country with yearly values. -/
def countrySeries (country indicator : String) (pts : List (Nat × Float)) : Series :=
  { annualSeries indicator pts with country }

def storeOf (series : List Series) : Store :=
  { series := series.foldl (fun m x => m.insert (x.country, x.indicator) x) {} }

def health (s : Suite) : IO Unit := do
  s.check "wage share" (approx (Health.wageShare 6000 50000) 12)
  let vals := #[("A", 3.0), ("B", 5.0), ("C", 5.0), ("D", 1.0)]
  s.check "rank of the highest" (Health.rank? vals "B" == some 1)
  s.check "rank after a tie" (Health.rank? vals "A" == some 3)
  s.check "rank of the lowest" (Health.rank? vals "D" == some 4)
  s.check "no rank for a missing country" (Health.rank? vals "E").isNone
  s.check "item of parts not reported" (Health.itemValue? #[none, none]).isNone
  s.check "item sums its parts"
    ((Health.itemValue? #[some 2, some 3]).map (approx · 5) == some true)
  s.check "item with a part missing is not reported"
    (Health.itemValue? #[some 2, none, some 3]).isNone
  let (items, rest) := Health.breakdown 10 #[#[some 2, some 1], #[none], #[some 4]]
  s.check "breakdown items" (items.size == 3 && items[1]!.isNone &&
    (items[0]!.map (approx · 3) == some true) && (items[2]!.map (approx · 4) == some true))
  s.check "breakdown rest" (approx rest 3)
  -- An item reported in part counts as not split, whole.
  let (items, rest) := Health.breakdown 10 #[#[some 2, none], #[some 4]]
  s.check "breakdown of a partial item" (items[0]!.isNone && approx rest 6)
  s.check "breakdown rest is never negative"
    (approx (Health.breakdown 5 #[#[some 4], #[some 3]]).2 0)
  let prose := Analyses.Health.andList
  s.check "names as prose" (prose #[] == "none" && prose #["A"] == "A" &&
    prose #["A", "B"] == "A and B" && prose #["A", "B", "C"] == "A, B and C")
  let ord := Analyses.Health.ordinal
  s.check "ordinals" (ord 1 == "1st" && ord 2 == "2nd" && ord 3 == "3rd" && ord 4 == "4th" &&
    ord 11 == "11th" && ord 13 == "13th" && ord 22 == "22nd")
  -- The wage lens divides spending in national currency by the wage of the same year, and leaves
  -- out, with a note, a country without both.
  let store := storeOf [countrySeries "DE" "health-spending-nac" [(2021, 5000), (2022, 6000)],
    countrySeries "DE" "average-wage" [(2022, 50000)],
    countrySeries "FR" "health-spending-nac" [(2022, 4000)]]
  let pts : Array Health.Point :=
    #[{ country := "DE", year := 2022, spending := 5000, outcome := 80 },
      { country := "FR", year := 2022, spending := 4000, outcome := 60 }]
  match (Analyses.Health.toWages pts).run store with
  | .ok (out, t) =>
    s.check "wage lens keeps the countries with a wage" (out.size == 1)
    s.check "wage lens divides by the wage of the year"
      (out.all fun p => p.country == "DE" && approx p.spending 12 && approx p.outcome 80)
    s.check "wage lens notes the countries left out" (t.notes.size == 1)
    s.check "wage lens names its model" (t.models.contains "spending-in-wages")
  | .error e => s.check "wage lens runs" false e
  -- Care outside hospital: the total is the sum of its series in the latest year of the first,
  -- an item missing is `none`, and what the items leave is the rest.
  let store := storeOf [countrySeries "DE" "health-outpatient-pps" [(2023, 90), (2024, 100)],
    countrySeries "DE" "health-pharmaceuticals-pps" [(2023, 40), (2024, 50)],
    countrySeries "DE" "health-general-outpatient-pps" [(2024, 30)],
    countrySeries "DE" "health-prescribed-medicines-pps" [(2023, 35), (2024, 40)]]
  match (Analyses.Health.ambulatorySplit "DE" Analyses.Health.ambulatoryFunctions
      Analyses.Health.ambulatoryFunctionTotal).run store with
  | .ok (some (y, total, items, rest, missing), _) =>
    s.check "ambulatory year" (y == 2024)
    s.check "ambulatory total" (approx total 150)
    s.check "ambulatory items" (items.size == Analyses.Health.ambulatoryFunctions.size &&
      (items[0]!.map (approx · 30) == some true) && items[1]!.isNone &&
      (items[7]!.map (approx · 40) == some true))
    s.check "ambulatory rest" (approx rest 80)
    s.check "ambulatory names the parts of the total missing"
      (missing == #["health-home-care-pps", "health-ancillary-pps", "health-appliances-pps"])
  | .ok (none, _) => s.check "ambulatory split" false "no split"
  | .error e => s.check "ambulatory split runs" false e
  -- Psychotherapy is set against other practitioners in the latest year with both, and turned
  -- into PPS per person by the share.
  let store := storeOf [countrySeries "DE" "psychotherapy-public" [(2023, 30), (2024, 40), (2025, 50)],
    countrySeries "DE" "health-other-practitioners-nac" [(2023, 150), (2024, 200)],
    countrySeries "DE" "health-other-practitioners-pps" [(2023, 100), (2024, 120)]]
  match (Analyses.Health.psychotherapyShare "DE").run store with
  | .ok (some (y, share, pps), _) =>
    s.check "psychotherapy year" (y == 2024)
    s.check "psychotherapy share" (approx share 20)
    s.check "psychotherapy in PPS" (approx pps 24)
  | .ok (none, _) => s.check "psychotherapy share" false "none"
  | .error e => s.check "psychotherapy share runs" false e
  s.check "no psychotherapy share without the series"
    ((Analyses.Health.psychotherapyShare "FR").run store matches .ok (none, _))
  -- A measure on which lower is better ranks from the lowest, leaves out stale values, and turns
  -- the distance from the line so that positive is better.
  let spending := [countrySeries "DE" "health-spending-pps" [(2023, 4000)],
    countrySeries "FR" "health-spending-pps" [(2023, 3000)],
    countrySeries "ES" "health-spending-pps" [(2023, 2000)],
    countrySeries "IT" "health-spending-pps" [(2018, 2500), (2023, 2500)]]
  let store := storeOf (spending ++ [
    countrySeries "DE" "treatable-mortality" [(2023, 80)],
    countrySeries "FR" "treatable-mortality" [(2023, 60)],
    countrySeries "ES" "treatable-mortality" [(2023, 70)],
    countrySeries "IT" "treatable-mortality" [(2018, 10)]])
  match (Analyses.Health.metricRow "treatable-mortality").run store with
  | .ok (r, _) =>
    s.check "metric leaves out a stale value" (r.count == 3)
    s.check "metric ranks lower as better" (r.rank == some 3)
    s.check "metric median" (approx r.median 70)
    s.check "metric is worse than the median" (r.better == some false)
    s.check "metric without breaks is comparable" r.comparable
    -- Germany lies above the line of mortality, which is worse: the distance is negative.
    s.check "metric distance is negative when worse than the line"
      (r.residualPps.isSome && r.residualPps.all (· < 0))
    s.check "metric has no distance in wages without wages" r.residualWages.isNone
  | .error e => s.check "metric row runs" false e
  -- The stale value is left out of the line too. With Italy's 10 of 2018 the line would fall
  -- steeply from Spain to Germany and Germany would lie below it; without it, the line through
  -- Spain, France and Germany is fitted on the three fresh points alone.
  match (Analyses.Health.points "treatable-mortality").run store with
  | .ok (pts, t) =>
    s.check "stale point left out of the line" (pts.size == 3 && !pts.any (·.country == "IT"))
    s.check "stale point named in a note" (t.notes.any fun n => (n.splitOn "Italy (2018)").length > 1)
  | .error e => s.check "points run" false e
  let fresh := storeOf (spending.take 3 ++ [
    countrySeries "DE" "treatable-mortality" [(2023, 80)],
    countrySeries "FR" "treatable-mortality" [(2023, 60)],
    countrySeries "ES" "treatable-mortality" [(2023, 70)]])
  match (Analyses.Health.betterThanLine "treatable-mortality" .pps).run store,
      (Analyses.Health.betterThanLine "treatable-mortality" .pps).run fresh with
  | .ok (some a, _), .ok (some b, _) => s.check "line distance ignores the stale point" (approx a b)
  | _, _ => s.check "line distance runs" false "no distance"
  -- Sick leave is neutral: no rank from the best, no distance from the line, and no place in the
  -- tallies of better and worse.
  s.check "sick leave is neutral" (!Analyses.Health.directed "sick-leave")
  let sick := storeOf (spending ++ [countrySeries "DE" "sick-leave" [(2023, 3.5)],
    countrySeries "FR" "sick-leave" [(2023, 4)], countrySeries "ES" "sick-leave" [(2023, 5)]])
  match (Analyses.Health.metricRow "sick-leave").run sick with
  | .ok (r, _) =>
    s.check "sick leave has no rank" r.rank.isNone
    s.check "sick leave has no distance" (r.residualPps.isNone && r.residualWages.isNone)
    s.check "sick leave is neither better nor worse" r.better.isNone
    s.check "sick leave is not comparable" (!r.comparable)
  | .error e => s.check "sick leave row runs" false e
  match (Analyses.Health.metricsWhere true).run sick, (Analyses.Health.metricsWhere false).run sick,
      (Analyses.Health.metricsSetAside true).run sick with
  | .ok (b, _), .ok (w, _), .ok (c, _) =>
    s.check "sick leave is not counted as better or worse"
      ((b.text.splitOn "sick leave").length == 1 && (w.text.splitOn "sick leave").length == 1)
    s.check "sick leave is set aside as context" (c.text == "sick leave")
  | _, _, _ => s.check "tallies run" false "error"
  -- The sick leave placed from the fewest: Germany has the fewest weeks.
  match (Analyses.Health.metricRankFromLowest "sick-leave").run sick with
  | .ok (q, _) => s.check "sick leave placed from the fewest" (q.value == 1)
  | .error e => s.check "sick leave place runs" false e
  -- A break in Germany's series near its latest value makes the measure not comparable; the
  -- value of 2019 stands in as a check.
  let broken := { countrySeries "DE" "activity-limitation" [(2019, 20), (2021, 22), (2022, 30), (2023, 30)] with
    observations := (obs [(.annual 2019, 20), (.annual 2021, 22), (.annual 2022, 30), (.annual 2023, 30)]).modify 2
      fun o => { o with flag := some "b" } }
  let store := storeOf [broken, countrySeries "FR" "activity-limitation" [(2023, 25)],
    countrySeries "ES" "activity-limitation" [(2023, 27)]]
  match (Analyses.Health.metricRow "activity-limitation").run store,
      (Analyses.Health.preBreak "activity-limitation").run store with
  | .ok (r, _), .ok (some (v, rank, n, better), _) =>
    s.check "break found" (r.breaks == #[2022])
    s.check "broken measure not comparable" (!r.comparable)
    s.check "broken measure ranked on its latest value" (r.rank == some 3)
    s.check "value before the break" (approx v 20 && rank == 1 && n == 3 && better)
  | _, _ => s.check "break runs" false "error"
  -- A break since the move into the Mikrozensus does not age: a measure whose value of 2019 lies on
  -- the other side of the median is set aside even when its latest value is years after the break,
  -- and one whose value of 2019 lies on the same side is compared.
  let flagged (pts : List (Nat × Float)) : Series :=
    { countrySeries "DE" "activity-limitation" pts with
      observations := (obs (pts.map fun (y, v) => (.annual y, v))).map fun o =>
        if o.period.year == 2020 then { o with flag := some "b" } else o }
  let others := [countrySeries "FR" "activity-limitation" [(2025, 25)],
    countrySeries "ES" "activity-limitation" [(2025, 27)]]
  match (Analyses.Health.metricRow "activity-limitation").run
      (storeOf (flagged [(2019, 20), (2020, 28), (2025, 30)] :: others)),
    (Analyses.Health.metricRow "activity-limitation").run
      (storeOf (flagged [(2019, 26), (2020, 28), (2025, 30)] :: others)) with
  | .ok (r, _), .ok (q, _) =>
    s.check "an old break is still found" (r.breaks == #[2020] && r.year == 2025)
    s.check "an old break that flips the side of the median sets the measure aside"
      (!r.comparable && r.preBreak.any (·.2.2.2) && r.better == some false)
    s.check "a break that keeps the side of the median leaves the measure compared"
      (q.comparable && q.preBreak.any (!·.2.2.2) && q.better == some false)
  | _, _ => s.check "old break runs" false "error"
  -- The measures of access overlap and count as one result.
  let rows : Array Analyses.Health.MetricRow := #["unmet-medical-needs", "unmet-medical-cost",
    "treatable-mortality"].map fun id => { (default : Analyses.Health.MetricRow) with id }
  s.check "access counted once" (Analyses.Health.resultCount rows == 2)
  -- The share able to work is averaged over its own counts, not over those of the GAF.
  match Analyses.Health.gafPatients.run (storeOf []), Analyses.Health.ablePatients.run (storeOf []),
      Analyses.Health.gafChange.run (storeOf []) with
  | .ok (g, _), .ok (a, _), .ok (c, _) =>
    s.check "GAF and work have their own counts" (g.value != a.value)
    let changes := Analyses.Health.gafGroups.map fun x => x.after - x.before
    s.check "GAF change lies between the groups'"
      (changes.any (· ≤ c.value) && changes.any (· ≥ c.value))
  | _, _, _ => s.check "GAF runs" false "error"
  -- On the stored data: the line comparison counts the measures of access once, and the sentences
  -- that describe the health systems of the high performers by name, the measures set aside and
  -- the closing still fit the data. A refresh that changes them fails here instead of leaving the
  -- text stale.
  let (data, _) ← Store.load "data"
  match Analyses.Health.metricRows.run data, (Analyses.Health.metricsAboveLine .pps).run data,
      (Analyses.Health.metricsAboveLine .wages).run data with
  | .ok (rows, _), .ok (pps, _), .ok (wages, _) =>
    let above (wages : Bool) := rows.filter fun r => r.comparable &&
      ((if wages then r.residualWages else r.residualPps).any (· > 0))
    s.check "line comparison in PPS counts access once"
      (pps.value == (Analyses.Health.resultCount (above false)).toFloat) pps.text
    s.check "line comparison in wages counts access once"
      (wages.value == (Analyses.Health.resultCount (above true)).toFloat) wages.text
    let nested (t : String) := (t.splitOn "(").length > 2
    s.check "line comparison has no nested parentheses" (!nested pps.text && !nested wages.text)
      pps.text
  | _, _, _ => s.check "line comparison runs" false "error"
  -- The side of the line is computed, and the clause on the countries further out follows it.
  s.check "a residual above the line says above"
    ((Analyses.Health.lineSide 28.6).text == "29 deaths per 100,000 above the line")
  s.check "a residual below the line says below"
    ((Analyses.Health.lineSide (-3.2)).text == "3 deaths per 100,000 below the line")
  s.check "four countries further out are counted, not named"
    (Analyses.Health.furtherText "above" #["A", "B", "C", "D"] == "four countries lie further above it")
  s.check "three countries further out are named"
    (Analyses.Health.furtherText "above" #["A", "B", "C"] ==
      "of all the countries, only A, B and C lie further above it")
  match Analyses.Health.focusResidual.run data, Analyses.Health.furtherAbove.run data with
  | .ok (r, _), .ok (f, _) =>
    let side := if r.value > 0 then "above" else "below"
    s.check "Germany's side of the line is named" ((r.text.splitOn side).length > 1) r.text
    s.check "the countries further out are on Germany's side"
      ((f.text.splitOn s!"further {side} it").length > 1) f.text
  | _, _ => s.check "distance from the line runs" false "error"
  match Analyses.Health.performerNames.run data, Analyses.Health.performerCount.run data with
  | .ok (n, _), .ok (c, _) =>
    s.check "the high performers are Spain, Italy and Slovenia"
      (n.text == "Spain, Italy and Slovenia") n.text
    s.check "there are three high performers" (c.value == 3)
  | _, _ => s.check "high performers run" false "error"
  match Analyses.Health.metricsBroken.run data, Analyses.Health.metricsBreakKept.run data with
  | .ok (b, _), .ok (k, _) =>
    s.check "healthy life years and limitation are set aside"
      (b.text == "healthy life years at birth, healthy life years at 65 and limitation in everyday \
        activities") b.text
    s.check "health as people rate it and access pass the check of 2019"
      ((k.text.splitOn "health as people rate it").length > 1 &&
        (k.text.splitOn "measures of access").length > 1) k.text
  | _, _ => s.check "set-aside measures run" false "error"
  -- A note is recorded once.
  match (do Calc.note "a"; Calc.note "a" : Calc Unit).run (storeOf []) with
  | .ok (_, t) => s.check "a note is recorded once" (t.notes.size == 1)
  | .error e => s.check "notes run" false e

open Analyses.ThenAndNow in
def thenAndNow (s : Suite) : IO Unit := do
  let some de := Catalog.country? "DE" | s.check "country DE" false
  -- 100 → 150 with consumer prices 100 → 120: +50% in money, +25% after inflation.
  let store := storeOf [annualSeries "net-earnings" [(2000, 100), (2001, 150)],
    annualSeries "cpi" [(2000, 100), (2001, 120)],
    annualSeries "unemployment-rate" [(2000, 8), (2001, 6)],
    annualSeries "population" [(1990, 1), (2000, 2)]]
  let rows := Api.compare store de 2000 2001
  let row (id : String) := rows.find? (·.indicator == id)
  s.check "compare: change in percent"
    ((row "net-earnings").bind (·.pctChange) |>.any (approx · 50))
  s.check "compare: change after inflation"
    ((row "net-earnings").bind (·.realPctChange) |>.any (approx · 25))
  s.check "compare: a rate changes in points"
    ((row "unemployment-rate").any fun r => r.pctChange.isNone && r.change.any (approx · (-2)))
  let rate := annualSeries "unemployment-rate" [(1996, 8), (2001, 6)]
  s.check "nearest year: the series starts later" (Api.nearestYear rate 1995 2 == some 1996)
  s.check "nearest year: the later one on a tie"
    (Api.nearestYear (annualSeries "x" [(1994, 1), (1996, 2)]) 1995 2 == some 1996)
  s.check "nearest year: none beyond the slack"
    (Api.nearestYear (annualSeries "x" [(1990, 1), (2000, 2)]) 1995 2).isNone
  s.check "compare: no value across a gap of more than the slack"
    ((Api.compare store de 1995 2000).find? (·.indicator == "population")
      |>.any fun r => r.fromValue.isNone && r.toValue.isSome && r.change.isNone)
  -- Then and now: breaks, means and changes from the rounded values.
  let flagged : Series := { annualSeries "median-income" [(1995, 10), (2005, 20), (2024, 30)] with
    observations := #[{ period := .annual 1995, value := 10 },
      { period := .annual 2005, value := 20, flag := some "b" },
      { period := .annual 2024, value := 30 }] }
  s.check "breaks between two years" (breaksBetween flagged 1995 2024 == #[2005])
  s.check "no break at the first year" (breaksBetween flagged 2005 2024).isEmpty
  s.check "mean of five years"
    ((meanUpTo (annualSeries "x" [(2019, 9), (2020, 1), (2021, 2), (2022, 3), (2024, 6)]) 2024)
      |>.any fun (m, f, l) => approx m 3 && f == 2020 && l == 2024)
  s.check "no mean of too few years"
    (meanUpTo (annualSeries "x" [(2023, 1), (2024, 2)]) 2024).isNone
  let some median := Catalog.indicator? "median-income" | s.check "median-income" false
  let some assets := Catalog.indicator? "pension-assets" | s.check "pension-assets" false
  let some life := Catalog.indicator? "life-expectancy" | s.check "life-expectancy" false
  let cmp (a b : Float) : Api.YearComparison :=
    { indicator := "", fromYear := some 1995, fromValue := some a, toYear := some 2024,
      toValue := some b, change := some (b - a), pctChange := some ((b / a - 1) * 100) }
  s.check "no change across a break"
    ((Row.of median flagged (cmp 10 30)).withheld == some .break)
  let plain (id : String) := annualSeries id [(1995, 1), (2024, 2)]
  s.check "a change in points from the rounded values"
    ((Row.of assets (plain "pension-assets") (cmp 2.676 6.361)).change.any (approx · 3))
  s.check "life expectancy changes in years"
    ((Row.of life (plain "life-expectancy") (cmp 76.44 80.81)).change.any (approx · 4.4 1e-9))
  s.check "no change in percent from a small start"
    ((Row.of median (plain "median-income") (cmp 5 30)).withheld == some .small)
  -- Net migration is immigration less emigration, period by period.
  let imm : Array Observation := #[{ period := .annual 2021, value := 10 },
    { period := .annual 2022, value := 20, flag := some "e" }, { period := .annual 2023, value := 5 }]
  let emi : Array Observation := #[{ period := .annual 2022, value := 3, flag := some "be" },
    { period := .annual 2023, value := 1 }]
  let net := subtractObservations imm emi
  s.check "a difference keeps the periods of both"
    (net.map (·.period) == #[.annual 2022, .annual 2023] && net.map (·.value) == #[17, 4])
  s.check "a difference keeps the flags of either" (net.map (·.flag) == #[some "eb", none])
  s.check "net migration is Eurostat's immigration less its emigration"
    ((Catalog.indicator? "net-migration").bind (·.sources[0]?) |>.any fun src =>
      src.dataset == "migr_imm8" && src.minus == some "migr_emi2")
  let (data, _) ← Store.load "data"
  match data.find? "DE" "net-migration" with
  | none => s.check "net migration stored for DE" false
  | some m =>
    -- Eurostat, 2022: immigration 1 977 121, emigration 452 713.
    s.check "net migration in 2022 is immigration less emigration"
      ((m.annualValue? 2022).any (approx · 1524408)) s!"{m.annualValue? 2022}"
    s.check "net migration names both datasets" (m.provenance.dataset == "migr_imm8 − migr_emi2")
  -- Health spending by provider and the items within a function are left out, in any unit.
  let healthIds := (indicatorsOf .health).map (·.id)
  s.check "no provider item in the Health table, in any unit"
    (!healthIds.contains "health-other-practitioners-nac" && !healthIds.contains "health-hospitals-pps"
      && !healthIds.contains "psychotherapy-public" && !healthIds.contains "remedies-public")
  s.check "the total and the main functions stay in the Health table"
    (healthIds.contains "health-spending-nac" && healthIds.contains "health-inpatient-pps"
      && healthIds.contains "health-administration-pps")
  -- The largest change in the unit, relative to where it started.
  let some doctors := Catalog.indicator? "physicians" | s.check "physicians" false
  let some homicide := Catalog.indicator? "homicide-rate" | s.check "homicide-rate" false
  let some confidence := Catalog.indicator? "industry-confidence" |
    s.check "industry-confidence" false
  let unitRow (i : Indicator) (a b : Float) : Row :=
    { indicator := i, fromValue := some a, toValue := some b, change := some (b - a) }
  let lifeRow := unitRow life 76.4 80.8
  s.check "a change in years is written in years" (lifeRow.changeText == "+4.4 years")
  s.check "a rate per population is written with its unit"
    ((unitRow homicide 2.5 0.93).changeText == s!"−1.57 {homicide.unit}") (unitRow homicide 2.5 0.93).changeText
  s.check "the largest change in the unit is relative to its start"
    ((largestOf #[lifeRow, unitRow doctors 305 475, unitRow confidence (-16.8) (-2.7)] .unit).map
      (·.indicator.id) == some "physicians")
  s.check "titles inside a sentence"
    (inSentence "Energy price shock" == "energy price shock"
      && inSentence "COVID-19 pandemic" == "COVID-19 pandemic")
  match (do return ((← shocksBefore 2024).text, (← fallsBefore 2024).text)).run data with
  | .ok ((shocks, fell), _) =>
    s.check "the shocks of the last window come from the catalog"
      (shocks == "the COVID-19 pandemic of 2020 and the energy price shock of 2022") shocks
    s.check "the years of the last window in which GDP fell"
      (fell == "GDP fell in 2020, 2023 and 2024") fell
  | .error e => s.check "shocks and falls run" false e
  -- An index of prices is written as before inflation; overlapping rows are named in the tally.
  let some energy := Catalog.indicator? "energy-prices" | s.check "energy-prices" false
  let energyRow : Row := { indicator := energy, fromValue := some 47.5, toValue := some 157.8,
                           change := some 232.2 }
  s.check "a change of a price index is before inflation"
    (energyRow.changeText == "+232.2% before inflation") energyRow.changeText
  s.check "a change after inflation says so"
    ({ energyRow with real := some 101.0 }.changeText == "+101.0% after inflation")
  let unemployment := #["unemployment-rate", "unemployment-rate-long", "youth-unemployment-rate",
    "youth-unemployment-long"].filterMap fun id => (Catalog.indicator? id).map fun i =>
      ({ indicator := i, change := some 1 } : Row)
  s.check "overlapping rows are counted by group"
    (overlapsAmong (unemployment.push lifeRow) == #["4 unemployment rates"])
  s.check "a single row of a group is no overlap" (overlapsAmong (unemployment.extract 0 1)).isEmpty
  match betterCount.run data with
  | .ok (q, _) =>
    s.check "the tally names the rows that overlap"
      ((q.text.splitOn "unemployment rates").length > 1 &&
        (q.text.splitOn "the tally is not a weighting").length > 1) q.text
  | .error e => s.check "the tally runs" false e
  match data.find? "DE" "net-migration" with
  | none => s.check "net migration stored for DE" false
  | some m =>
    s.check "net migration links both datasets"
      ((m.provenance.url.splitOn "migr_imm8").length > 1 &&
        m.provenance.less.any fun l => (l.url.splitOn "migr_emi2").length > 1)
      s!"{m.provenance.url} {repr m.provenance.less}"

/-- Reform pages: the chart of a reading cut short at a break, a trend drawn only over the years it
was fitted to, and the notes. -/
def reformPages (s : Suite) : IO Unit := do
  let (data, _) ← Store.load "data"
  let some minWage := Catalog.reform? "DE" "minimum-wage-2015" | s.check "minimum-wage-2015" false
  match (Analyses.Reforms.evaluationFigure minWage "poverty-risk-rate").run data with
  | .ok (f, _) =>
    let pts (id : String) := ((f.lines.find? (·.id == id)).map (·.points)).getD #[]
    let unread := pts "unread"
    let firstUnread := (unread[0]?.map (·.t)).getD 0
    s.check "observations past the break are drawn apart" (!unread.isEmpty) s!"{f.lines.map (·.id)}"
    s.check "the observed line ends before the break" ((pts "actual").all (·.t < firstUnread))
    s.check "the trend ends before the break" ((pts "trend").all (·.t < firstUnread))
    s.check "the range ends before the break"
      ((f.band.map (·.points)).getD #[] |>.all (·.t < firstUnread))
    s.check "the break is marked" (f.markers.any (·.id == "break"))
  | .error e => s.check "minimum wage chart runs" false e
  let some basic := Catalog.reform? "DE" "grundsicherungsgeld-2026" |
    s.check "grundsicherungsgeld-2026" false
  match (Analyses.Reforms.evaluationFigure basic "employment-rate").run data with
  | .ok (f, _) =>
    let trend := ((f.lines.find? (·.id == "trend")).map (·.points)).getD #[]
    -- Fixed again from the 2021 break, on 2021–25.
    s.check "a refrozen trend starts at its first fitted year"
      (trend[0]?.any (·.t == 2021.5)) s!"{trend.map (·.t)}"
  | .error e => s.check "refrozen chart runs" false e
  match Analyses.Reforms.unfrozenAfterBreak.run data with
  | .ok (q, _) =>
    s.check "two series lack a frozen trend for a break" (q.value == 2) q.text
  | .error e => s.check "series without a trend run" false e
  let some refugees := Catalog.reform? "DE" "refugee-arrivals-2015" |
    s.check "refugee-arrivals-2015" false
  match (Analyses.Reforms.headline refugees "net-migration").run data with
  | .ok (_, t) =>
    s.check "the year of the event counts as after it, and a note says why"
      (t.notes.any fun n => (n.splitOn "2015 still counts as after it").length > 1)
      s!"{t.notes}"
  | .error e => s.check "refugee headline runs" false e

def typeScript (s : Suite) : IO Unit := do
  let path : System.FilePath := "frontend/src/api/types.gen.ts"
  let current ← if ← path.pathExists then IO.FS.readFile path else pure ""
  s.check "frontend types are current (run `lake exe polity gen-ts`)"
    (current == Api.typeScript)
  for (file, contents) in PensionCalc.generatedFiles do
    let path : System.FilePath := file
    let current ← if ← path.pathExists then IO.FS.readFile path else pure ""
    s.check s!"{file} is current (run `lake exe polity gen-ts`)" (current == contents)

open Analyses.LivingStandards in
/-- Living standards: the stretches between breaks, the guard on claims in words, and the
comparisons within the first stretch without the largest rise of the spread, each recomputed
here from the stored series as published. -/
def livingStandards (s : Suite) : IO Unit := do
  s.check "stretches between breaks"
    (stretches 2005 2025 #[2020] == #[(2005, 2019), (2021, 2025)])
  s.check "stretches between two breaks"
    (stretches 2005 2025 #[2020, 2023] == #[(2005, 2019), (2021, 2022), (2024, 2025)])
  s.check "a claim that holds passes" ((holds "x" true).run {} matches .ok _)
  s.check "a claim that no longer holds fails" ((holds "x" false).run {} matches .error _)
  let (store, _) ← Store.load "data"
  let get {α : Type} (c : Calc α) : Option α := (c.run store).toOption.map (·.1)
  let raw (id : String) (y : Nat) : Option Float := (store.find? "DE" id).bind (·.yearValue? y)
  -- The real change as `real-prices` makes it: the published change, divided by that of prices.
  let real (id : String) (a b : Nat) : Option Float := do
    let cpiA ← raw Catalog.deflatorId a
    let cpiB ← raw Catalog.deflatorId b
    return ((← raw id b) / (← raw id a) * (cpiA / cpiB) - 1) * 100
  let ratio (y : Nat) : Option Float := do return (← raw "income-p90" y) / (← raw "income-p10" y)
  let share (y : Nat) : Option Float := do
    return (← raw "minimum-income-single" y) / ((← raw "median-income" y) / 12) * 100
  let close (q : Option Quantity) (v : Option Float) : Bool :=
    match q, v with
    | some q, some v => approx q.value v 1e-6
    | _, _ => false
  match get jumpYears, get afterJump, get lastStretch,
      get (distributionData "income-distribution") with
  | some (jf, j), some (a, b), some (t0, t1), some d =>
    s.check "the stretch without the step starts in its second year" (a == j && jf + 1 == j)
    let first := d.stretches[0]!
    s.check "the stretch without the step ends with the first stretch" (b == first.2)
    let steps := (List.range (first.2 - first.1)).filterMap fun i => do
      let y := first.1 + i
      return (y, (← ratio (y + 1)) - (← ratio y))
    s.check "the step is the largest rise of the spread in the first stretch"
      (steps.all fun (_, r) => r ≤ ((ratio j).getD 0 - (ratio jf).getD 0) + 1e-12)
    for (id, q) in [("income-p10", p10SinceJump), ("income-p90", p90SinceJump),
        ("median-income", medianSinceJump)] do
      s.check s!"{id} without the step" (close (get q) (real id a b)) s!"{(get q).map (·.value)}"
    s.check "median in the step" (close (get medianJumpStep) (real "median-income" jf j))
    s.check "spread at the start without the step" (close (get spreadJumpStart) (ratio a))
    s.check "spread at the end of the stretch" (close (get spreadStretchEnd) (ratio b))
    s.check "rise of the spread in the first stretch"
      (close (get stretchRise) (do return (← ratio first.2) - (← ratio first.1)))
    let p10 := (real "income-p10" a b).getD 0
    let p90 := (real "income-p90" a b).getD 0
    s.check "bottom against top in words"
      ((get bottomAgainstTop).map (·.text) == some (if p10 > p90 then "faster than"
        else "more slowly than"))
    s.check "the spread in words"
      ((get spreadSinceJump).map (·.text) ==
        some (if (ratio b).getD 0 < (ratio a).getD 0 then "narrowed" else "widened"))
    let jump := (ratio j).getD 0 - (ratio jf).getD 0
    let rise := (ratio first.2).getD 0 - (ratio first.1).getD 0
    s.check "the step against the rise of the stretch in words"
      ((get jumpAgainstStretch).map (·.text) == some (if jump > rise then "more than"
        else "less than"))
    let topBefore := (real "income-p90" first.1 first.2).getD 0 >
      (real "income-p10" first.1 first.2).getD 0
    s.check "whether the lead depends on the step"
      ((get leadDependsOnJump).map (·.text) ==
        some (if topBefore != (p90 > p10) then "depends on" else "does not depend on"))
    for (y, q) in [(jf, shareJumpFrom), (j, shareJumpTo), (b, shareStretchEnd),
        (t0, shareAfterStart), (t1, shareAfterEnd)] do
      s.check s!"minimum against the median in {y}" (close (get q) (share y))
        s!"{(get q).map (·.value)} {share y}"
    let fall := (share d.start).getD 0 - (share d.fin).getD 0
    let step := (share jf).getD 0 - (share j).getD 0
    s.check "most of the fall against the median in words"
      ((get shareFallPart).map (·.text) == some (if step > fall / 2 then "Most" else "Part"))
  | _, _, _, _ => s.check "living standards stretches compute" false
  -- Every figure with a guarded claim computes on the stored data.
  for (name, f) in [("payPrices", payPrices), ("incomes", incomes), ("minimum", minimum),
      ("housingShare", housingShare), ("overburden", overburden)] do
    s.check s!"living standards {name} claims hold" ((f.run store) matches .ok _)
      (match f.run store with | .error e => e | .ok _ => "")

/-- Lines broken at gaps, comparisons with the same period ten years before, and breaks. -/
def figureHelpers (s : Suite) : IO Unit := do
  let line (pts : List (Nat × Float)) : Line := Line.ofSeries (annualSeries "x" pts) "x" (gaps := true)
  s.check "no gap in an annual series"
    (line [(2018, 1), (2019, 2), (2020, 3)]).breaks.isEmpty
  s.check "one missing year breaks the line"
    ((line [(2018, 1), (2020, 2), (2021, 3)]).breaks == #[2020.5])
  s.check "a gap of three years breaks the line"
    ((line [(2019, 1), (2020, 2), (2024, 3)]).breaks == #[2024.5])
  s.check "triennial rounds with one of four years are no gap"
    (line [(2009, 1), (2012, 2), (2015, 3), (2018, 4), (2022, 5)]).breaks.isEmpty
  s.check "lines are not broken unless asked"
    (Line.ofSeries (annualSeries "x" [(1944, 1), (1991, 2), (1992, 3)]) "x").breaks.isEmpty
  s.check "ten years before a month" (Period.yearsBefore (.month 2026 10) 10 == .month 2016 10)
  let plain := annualSeries "x" []
  let flags : Array Observation := #[{ period := .annual 2014, value := 1, flag := some "b" },
    { period := .annual 2018, value := 2, flag := some "b" },
    { period := .annual 2024, value := 3, flag := some "bp" }]
  let flagged : Series := { plain with observations := flags }
  s.check "breaks after the start and up to the end"
    (flagged.breaksBetween (.annual 2014) (.annual 2024) == #[2018, 2024])
  s.check "year lists" (yearList #[2018] == "2018" && yearList #[2018, 2024] == "2018 and 2024"
    && yearList #[2020, 2021, 2024] == "2020, 2021 and 2024")
  -- The table compares a monthly series with the same month ten years before.
  let base := annualSeries "economic-sentiment" []
  let months : Array Observation := #[{ period := .month 2016 9, value := 100 },
    { period := .month 2016 10, value := 110 }, { period := .month 2026 10, value := 94 }]
  let monthly : Series := { base with frequency := .monthly, observations := months }
  let stored := (({} : Std.HashMap _ _).insert ("DE", "economic-sentiment") monthly).insert
    ("DE", "x") flagged
  let store : Store := { series := stored }
  match (Calc.latestTable "t" "DE" #["economic-sentiment", "x"]).run store with
  | .ok (f, t) =>
    s.check "same month ten years before" ((f.cells[0]?.bind (·[4]?)).bind (·.value) == some 110)
    s.check "a break between the periods compared is noted"
      (t.notes.size == 1 && t.notes.all (·.contains "2018 and 2024"))
  | .error e => s.check "latest table" false e
  -- A change counts as better or worse by the direction the catalog gives the indicator.
  s.check "a fall is better where lower is better"
    (Analyses.Society.improved .lowerIsBetter (-1) 1 == some true
      && Analyses.Society.improved .higherIsBetter (-1) 1 == some false)
  s.check "no better direction, or no change, counts neither way"
    (Analyses.Society.improved .neutral 5 1 == none
      && Analyses.Society.improved .higherIsBetter 0.04 1 == none)
  s.check "every trend of the closing but the polls has a better direction"
    (Analyses.Society.closingTrends.all fun (id, _, _) =>
      ((Catalog.indicator? id).map fun i => (i.polarity == .neutral) == id.startsWith "poll-")
        == some true)
  s.check "the answer says which trends got better and which worse"
    (Analyses.Society.answerText #["a"] #["b", "c"] #["d"] == "The trends do not point the same \
      way: a got better, while b and c got worse. Not counted either way: d.")
  let (data, _) ← Store.load "data"
  match Analyses.Society.trendAnswer.run data with
  | .ok (q, _) =>
    s.check "the answer is computed from the stored series"
      (q.text.startsWith "The trends do not point the same way: the share of young adults with \
        higher education (higher is better)") q.text
  | .error e => s.check "the answer runs" false e
  -- A source of Our World in Data can read another entity for one country.
  let gfr : SourceSpec :=
    { provider := .owid, dataset := "electoral-democracy-index",
      filters := #[{ key := "column", value := "v" }, { key := "country", value := "DE" },
        { key := "entity", value := "OWID_GFR" }] }
  s.check "an entity source covers its country only"
    (Ingest.Owid.covers gfr "DE" && !Ingest.Owid.covers gfr "AT")
  s.check "an entity source names the entity" (Ingest.Owid.entity gfr == some "OWID_GFR")
  s.check "entity and country are not sent to Our World in Data"
    (!(Ingest.Owid.url gfr).contains "OWID_GFR" && !(Ingest.Owid.url gfr).contains "country")
  let csv := "entity,code,year,v\nGermany,DEU,1944,0.07\nWest Germany,OWID_GFR,1949,0.79\n"
  s.check "parse an entity of Our World in Data"
    ((Ingest.Owid.parse csv "OWID_GFR" "v").toOption.map (·.map (·.value)) == some #[0.79])

section ModelLanguage
open Polity.Lang

/-- A function of the model language for the tests: a scan, a sum over it, a lookup, a call. -/
model_fn testSurvivalSum (q : num) : num :=
  let alive := scan s := 1 for i in [0 : 4] => s * (1 - q)
  sum i in [0 : len(alive)] => alive[i]

model_fn testCall (x : num) : num :=
  step doubled "twice x" := 2 * x
  testSurvivalSum(0.5) + doubled + (if x > 1 && !(x == 2) then 100 else 0)

end ModelLanguage

open Polity.Lang in
/-- The model language: the evaluator on hand-computed cases, the semantics it shares with the
generated TypeScript, exact number printing, and the generated code. -/
def modelLanguage (s : Suite) : IO Unit := do
  let num (f : Fn) (args : Array Value) : Float := (f.eval [] args).1.toFloat
  -- 0.5 + 0.25 + 0.125 + 0.0625
  s.check "scan and sum" (approx (num testSurvivalSum #[.num 0.5]) 0.9375 1e-15)
  s.check "a call, a step and a short-circuit" (approx (num testCall #[.num 3]) (0.9375 + 6 + 100) 1e-12)
  s.check "the condition is false at 2" (approx (num testCall #[.num 2]) (0.9375 + 4) 1e-12)
  let (_, r) := testCall.eval [] #[.num 3]
  s.check "a step is recorded with its value" (r.steps.map (·.name) == #["doubled"] &&
    r.steps.all (approx ·.value 6))
  s.check "steps inside loops are not recorded" (testSurvivalSum.eval [] #[.num 0.5]).2.steps.isEmpty
  s.check "rounding half away from zero" (fround 2.5 == 3 && fround (-2.5) == -3 && fround 0.49 == 0)
  s.check "min and max as the TypeScript twins" (fmin (0 / 0) 1 == 1 && fmax 2 3 == 3)
  s.check "indices are held within the table"
    (clampIndex (-3) 0 5 == 0 && clampIndex 2.7 0 5 == 2 && clampIndex 99 0 5 == 4 &&
      clampIndex (0 / 0) 0 5 == 0 && clampIndex 1966 1964 3 == 2)
  s.check "loops count whole steps" (loopCount 0 3 == 3 && loopCount 0 2.5 == 3 && loopCount 3 0 == 0
    && loopCount 0 (0 / 0) == 0)
  s.check "shortest numbers" (shortest 0.1 == "0.1" && shortest 40.79 == "40.79" &&
    shortest 1e-7 == "1e-7" && shortest (1 / 3) == "0.3333333333333333" && shortest 100 == "100" &&
    shortest (-2.5) == "-2.5" && shortest 1e20 == "100000000000000000000" && shortest 1e22 == "1e22")
  s.check "decimals parse exactly" (parseDecimal "0.06969" == some 0.06969 &&
    parseDecimal "1.5e-05" == some 1.5e-05 && parseDecimal "-4" == some (-4) &&
    (parseDecimal "x").isNone)
  s.check "formulas print as written" ((Expr.bin .mul (.bin .add (.num 1) (.var "x")) (.num 2)).formula
    == "(1 + x) * 2")
  s.check "an ill-typed function is refused"
    ((Fn.mk "bad" "" #[("x", .num)] .num (.ite (.var "x") (.num 1) (.num 2)) "").check matches .error _)
  let ts := ({ title := "t", origin := "o", inputs := #[], entries := #[testCall] } : Lang.Module).typeScript
  s.check "the generated TypeScript has the function and its callee"
    ((ts.splitOn "export function testCall(inp: Inputs, x: number, trace?: TraceStep[]): number").length == 2
      && (ts.splitOn "export function testSurvivalSum(").length == 2)
  s.check "the generated TypeScript pushes the step" ((ts.splitOn "trace?.push({ fn: \"testCall\", name: \"doubled\"").length == 2)

open Polity.Lang Polity.PensionCalc in
/-- The pension calculator's model against the law and hand-computed answers. -/
def pensionCalc (s : Suite) : IO Unit := do
  let eval (f : Fn) (changes : List (String × Float)) : Float := (f.eval (inputsWith grv changes)).1.toFloat
  -- The Regelaltersgrenze by birth year (§ 235 SGB VI), in months.
  for (year, months) in [(1940, 780), (1946, 780), (1947, 781), (1957, 791), (1958, 792), (1959, 794),
      (1963, 802), (1964, 804), (2000, 804)] do
    s.check s!"Regelaltersgrenze {year}" (normalAge.at #[year] == months)
  -- 45 years: 63 before 1953, 64 for 1958, 65 from 1964 (§ 236b).
  for (year, months) in [(1952, 756), (1953, 758), (1958, 768), (1964, 780)] do
    s.check s!"age after 45 years, {year}" (longServiceAge.at #[year] == months)
  -- The Besteuerungsanteil (§ 22 EStG).
  for (year, share) in [(2000, 50), (2005, 50), (2020, 80), (2021, 81), (2022, 82), (2023, 82.5),
      (2026, 84), (2040, 91), (2058, 100), (2070, 100)] do
    s.check s!"Besteuerungsanteil {year}" (taxableShare.at #[year] == share)
  -- The access factor at the boundary months (§ 77 SGB VI), born 1964 with 45 years from 18.
  for (start, factor) in [(804, 1.0), (805, 1.005), (840, 1.18), (780, 1.0), (779, 0.925), (756, 0.856)] do
    s.check s!"Rentenzugangsfaktor at {start} months" (approx (eval Grv.accessFactor [("startAge", start)]) factor 1e-12)
  -- 38 years by 63: the pension for long service, 48 months early.
  s.check "35 years: 14.4 % less at 63" (approx (eval Grv.accessFactor
    [("careerStart", 25), ("contributionYears", 38), ("startAge", 756)]) 0.856 1e-12)
  s.check "33 years: no pension at 63" ((Grv.startAllowed.eval (inputsWith grv
    [("careerStart", 30), ("contributionYears", 33), ("startAge", 756)])).1.toBool == false)
  s.check "33 years: earliest at the Regelaltersgrenze"
    (eval Grv.earliestStart [("careerStart", 30), ("contributionYears", 33)] == 804)
  -- The Standardrente: 45 points at the Rentenwert of July 2026, 45 × 42.52 € = 1 913.40 €.
  s.check "Standardrente" (approx (eval Grv.grossMonthly [("birthYear", 1959), ("careerStart", 21),
    ("startAge", 794), ("indexation", 0)]) 1913.40 1e-9)
  s.check "earnings capped at the ceiling of each year"
    (approx (eval Grv.points [("earnings", 5)]) (Id.run do
      let mut t := 0
      for a in [18:63] do t := t + ceilingRatio.at #[1964 + a.toFloat]
      return t) 1e-9)
  s.check "points for children" (approx (eval Grv.points [("childrenBefore1992", 1),
    ("childrenSince1992", 2)]) 54 1e-9)
  s.check "no points for children credited to the other parent" (approx (eval Grv.points
    [("childrenSince1992", 2), ("childCredit", 0)]) 45 1e-9)
  -- The tariff of 2026 (§ 32a EStG), computed by hand from its formula.
  let tax (x : Float) : Float := (incomeTax.eval [] #[.num x]).1.toFloat
  for (x, t) in [(12348, 0), (15000, 435), (17799, 1034), (17800, 1035), (30000, 4217), (69878, 18213),
      (69879, 18213), (100000, 30864), (277826, 105551), (400000, 160529)] do
    s.check s!"income tax on {x}" (tax x == t) s!"{tax x}"
  let taxes (x : Float) (joint : Bool) : Float :=
    (taxes.eval (inputsWith grv []) #[.num x, .bool joint]).1.toFloat
  s.check "splitting is twice the tax on half" (taxes 60000 true == 8434)
  s.check "no solidarity surcharge below the exemption" (taxes 69878 false == 18213)
  -- Above it: 5.5 % of the tax, at most 11.9 % of the excess.
  s.check "the solidarity surcharge phases in" (approx (taxes 100000 false)
    (30864 + min (0.055 * 30864) (0.119 * (30864 - 20350))) 1e-9)
  -- A hand-computed internal rate of return: −1 now and 1.1 a year later return 10 %.
  let irr := (internalRate.eval [] #[.vec #[-1, 1.1], .num 0.5]).1.toFloat
  s.check "internal rate of return of −1 and 1.1" (approx irr 10 1e-9) s!"{irr}"
  let pv := (presentValue.eval [] #[.vec #[1, 1], .num 0.1, .num 0.5]).1.toFloat
  s.check "present value" (approx pv (1 + 1 / 1.1) 1e-12)
  s.check "no rate of return without a change of sign"
    (internalRate.eval [] #[.vec #[1, 1], .num 0.5]).1.toFloat.isNaN
  -- Remaining life expectancy at 65 of the cohort 1960 against Destatis (12621-b09/b10: 18.92
  -- and 22.27); the open age group is counted as half a year, which makes it a little lower.
  let e65 (female : Bool) : Float :=
    let alive := (survival.eval [] #[.num 1960, .bool female, .num 65]).1.toVec
    (List.range 36).foldl (fun acc k => acc + (alive[65 + k]! + alive[66 + k]!) / 2) 0
  s.check "life expectancy at 65, men of 1960" (approx (e65 false) 18.92 0.05) s!"{e65 false}"
  s.check "life expectancy at 65, women of 1960" (approx (e65 true) 22.27 0.1) s!"{e65 true}"
  let alive := (survival.eval [] #[.num 1964, .bool false, .num 62]).1.toVec
  s.check "survival is 1 up to the condition age and 0 after the open age group"
    (alive.size == 102 && alive[62]! == 1 && alive[101]! == 0 &&
      (List.range 101).all fun a => decide (alive[a + 1]! ≤ alive[a]!))
  -- A survivor's pension adds to the expected pensions; tax after the deductions saves.
  s.check "a spouse adds a survivor's pension" (eval Grv.expectedLifetime [("married", 1)] >
    eval Grv.expectedLifetime [])
  s.check "net is below gross" (eval Grv.netMonthly [] < eval Grv.grossMonthly [])
  s.check "the subsidy to a private insurance raises the pension" (eval Grv.netMonthly
    [("insurance", 2)] > eval Grv.netMonthly [])
  s.check "women live longer" (eval Grv.expectedYears [("female", 1)] > eval Grv.expectedYears [])
  s.check "every input the model reads is declared" (TypeScript.undeclaredInputs grv.module).isEmpty

def main : IO UInt32 := do
  let s : Suite := { passed := ← IO.mkRef 0, failed := ← IO.mkRef #[] }
  periods s
  stats s
  transforms s
  evaluation s
  parsers s
  handlers s
  pensions s
  catalogIntegrity s
  crises s
  aiLabour s
  livingStandards s
  health s
  thenAndNow s
  reformPages s
  site s
  figureHelpers s
  typeScript s
  modelLanguage s
  pensionCalc s
  let failed ← s.failed.get
  for f in failed do IO.eprintln s!"FAIL {f}"
  IO.println s!"{← s.passed.get} passed, {failed.size} failed"
  return if failed.isEmpty then 0 else 1
