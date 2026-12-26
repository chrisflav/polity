import Polity.Models.PensionCalc.Grv
import Polity.Models.Lang.TypeScript

/-!
# The pension calculator

A pension scheme of the calculator is a `Scheme`: its inputs and the functions, written in the
model language, that give the numbers the calculator shows. The statutory pension (`grv`) is the
first; a second scheme, such as a physicians' Versorgungswerk, is a second value of the same
structure, with its own rules and flows and the shared functions of
`Polity.Models.PensionCalc.Common`. The website's calculator takes any scheme: the generated
TypeScript of each ends with an object of these functions by role.
-/

namespace Polity.PensionCalc

open Lean Polity Polity.Lang

/-- A pension scheme: what the calculator shows of it, each a function of the model language. -/
structure Scheme where
  id : String
  name : String
  /-- Where its TypeScript is written, relative to the repository. -/
  file : String
  inputs : Array Input
  /-- The earliest age, in months, the pension can start. -/
  earliestStart : Fn
  startAllowed : Fn
  grossMonthly : Fn
  netMonthly : Fn
  expectedYears : Fn
  expectedLifetime : Fn
  expectedLifetimeNet : Fn
  pensionWealth : Fn
  returnEmployee : Fn
  returnFull : Fn
  returnEmployeeNet : Fn
  returnFullNet : Fn
  breakEvenEmployee : Fn
  breakEvenFull : Fn

/-- The functions of a scheme by the role the calculator gives them. -/
def Scheme.roles (s : Scheme) : Array (String × Fn) :=
  #[("earliestStart", s.earliestStart), ("startAllowed", s.startAllowed),
    ("grossMonthly", s.grossMonthly), ("netMonthly", s.netMonthly),
    ("expectedYears", s.expectedYears), ("expectedLifetime", s.expectedLifetime),
    ("expectedLifetimeNet", s.expectedLifetimeNet), ("pensionWealth", s.pensionWealth),
    ("returnEmployee", s.returnEmployee), ("returnFull", s.returnFull),
    ("returnEmployeeNet", s.returnEmployeeNet), ("returnFullNet", s.returnFullNet),
    ("breakEvenEmployee", s.breakEvenEmployee), ("breakEvenFull", s.breakEvenFull)]

def Scheme.module (s : Scheme) : Lang.Module :=
  { title := s!"The pension calculator: {s.name}", origin := "Polity/Models/PensionCalc",
    inputs := s.inputs, entries := s.roles.map (·.2) }

/-- The scheme as a TypeScript file: the module, and the scheme object the calculator takes. -/
def Scheme.typeScript (s : Scheme) : String :=
  s.module.typeScript ++ "\n/** The scheme, its functions by the role the calculator gives them. */\n" ++
    s!"export const scheme = \{\n  id: {TypeScript.jsonString s.id},\n  name: {TypeScript.jsonString s.name},\n" ++
    String.join (s.roles.toList.map fun (r, f) => s!"  {r}: {f.name},\n") ++ "};\n"

/-- The statutory pension insurance. -/
def grv : Scheme :=
  { id := "grv", name := "Statutory pension insurance (gesetzliche Rentenversicherung)",
    file := "frontend/src/models/pension.gen.ts", inputs,
    earliestStart := Grv.earliestStart, startAllowed := Grv.startAllowed,
    grossMonthly := Grv.grossMonthly, netMonthly := Grv.netMonthly,
    expectedYears := Grv.expectedYears, expectedLifetime := Grv.expectedLifetime,
    expectedLifetimeNet := Grv.expectedLifetimeNet, pensionWealth := Grv.pensionWealth,
    returnEmployee := Grv.returnEmployee, returnFull := Grv.returnFull,
    returnEmployeeNet := Grv.returnEmployeeNet, returnFullNet := Grv.returnFullNet,
    breakEvenEmployee := Grv.breakEvenEmployee, breakEvenFull := Grv.breakEvenFull }

def schemes : Array Scheme := #[grv]

/-! ## Inputs as Lean values -/

/-- The value of an input as the evaluator takes it. -/
def inputValue (i : Input) (v : Float) : Value :=
  if i.ty == Ty.bool then Value.bool (v != 0) else Value.num v

/-- The default inputs of a scheme with some changed, by name. -/
def inputsWith (s : Scheme) (changes : List (String × Float)) : Inputs :=
  s.inputs.toList.map fun i => (i.name, inputValue i ((changes.lookup i.name).getD i.default))

/-! ## Golden cases

Inputs with the results Lean computes, written next to the generated TypeScript; a test of the
frontend (`pension.test.ts`) checks that the TypeScript gives the same. -/

/-- The cases: the defaults, and one or two inputs changed from them each. -/
def goldenChanges : Array (String × List (String × Float)) :=
  #[("defaults", []),
    ("start at 63", [("startAge", 756)]),
    ("start at 65", [("startAge", 780)]),
    ("start at 70", [("startAge", 840)]),
    ("start at 63 and 7 months", [("startAge", 763)]),
    ("a woman", [("female", 1)]),
    ("married", [("married", 1), ("spouseBirthYear", 1967), ("spousePension", 900)]),
    ("married to an older man, no own pension",
      [("married", 1), ("female", 1), ("spouseFemale", 0), ("spouseBirthYear", 1958),
        ("spousePension", 0)]),
    ("children before and after 1992", [("childrenBefore1992", 1), ("childrenSince1992", 2)]),
    ("private health insurance", [("insurance", 2), ("privatePremium", 650)]),
    ("church tax at 8 %", [("churchTax", 1), ("churchRate", 8)]),
    ("earnings above the ceiling", [("earnings", 2.3)]),
    ("low earnings", [("earnings", 0.5)]),
    ("35 years, start at 63", [("careerStart", 25), ("contributionYears", 38), ("startAge", 756)]),
    ("too few years for 63", [("careerStart", 30), ("contributionYears", 33), ("startAge", 756)]),
    ("born 1958", [("birthYear", 1958), ("startAge", 792)]),
    ("born 1990", [("birthYear", 1990), ("careerStart", 22), ("contributionYears", 45)]),
    ("faster growth, higher discount rate", [("indexation", 1.5), ("discount", 3)])]

def goldenJson (s : Scheme) : Json := Id.run do
  let cases := goldenChanges.map fun (name, changes) =>
    let inp := inputsWith s changes
    let inputsJson := Json.mkObj (s.inputs.toList.map fun (i : Input) =>
      let v := (changes.lookup i.name).getD i.default
      (i.name, if i.ty == Ty.bool then toJson (v != 0) else exactJson v))
    let results := Json.mkObj (s.roles.toList.map fun ((r, f) : String × Fn) =>
      let v := (f.eval inp).1
      (r, match v with
        | Value.bool b => toJson b
        | .num x => exactJson x
        | .vec _ => Json.null))
    Json.mkObj [("name", toJson name), ("inputs", inputsJson), ("results", results)]
  return Json.mkObj [("scheme", toJson s.id), ("cases", toJson cases)]

/-- The golden file of a scheme, next to its TypeScript. -/
def Scheme.goldenFile (s : Scheme) : String :=
  (s.file.dropEnd ".gen.ts".length).toString ++ ".golden.json"

/-- The generated files: each scheme's TypeScript and golden cases. -/
def generatedFiles : Array (String × String) :=
  schemes.flatMap fun s => #[(s.file, s.typeScript), (s.goldenFile, (goldenJson s).pretty ++ "\n")]

end Polity.PensionCalc
