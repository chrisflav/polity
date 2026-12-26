import Polity.Figure
import Polity.Models.Lang.Pretty

/-!
# Functions of the model language as `Calc` computations

`Fn.calc` evaluates a function of the language inside a `Calc`, so that a number of the analysis
text carries the trace of its evaluation: each `step` the evaluation passed becomes a trace step
with its value and formula, and each parameter and table it read is cited with its source.
-/

namespace Polity.Lang

open Polity

/-- A step's value as text: four decimals below 10, two from there. -/
def stepValueText (v : Float) (unit : String) : String :=
  let d := if v.abs < 10 then 4 else 2
  let u := if unit.isEmpty then "" else if unit == "%" then "%" else s!" {unit}"
  formatNumber v d ++ u

/-- Evaluate `f` on the inputs and arguments, recording its steps, parameters and tables. -/
def Fn.calc (f : Fn) (inputs : Inputs) (args : Array Value := #[]) : Calc Value := do
  let (v, r) := f.eval inputs args
  let decls := (closureOf #[f]).flatMap fun g => g.body.steps.map (g.name, ·)
  -- A function called twice records its steps twice: keep the first.
  let steps := r.steps.foldl (init := #[]) fun acc s =>
    if acc.any (fun (t : StepValue) => t.fn == s.fn && t.name == s.name) then acc else acc.push s
  for s in steps do
    let formula := (decls.find? fun (g, d) => g == s.fn && d.name == s.name).map
      fun (_, d) => s!"{s.name} = {d.expr.formula}"
    Calc.step s!"{s.description} ({s.fn}): {stepValueText s.value s.unit}" formula
  for p in r.params do
    Calc.cite { label := s!"{p.description} ({p.name} = {formatNumber p.value 4}{p.unit}): \
      {p.source.label}", url := p.source.url }
  for t in r.tables do
    Calc.cite { label := s!"{t.description}: {t.source.label}", url := t.source.url }
  return v

/-- The number `f` gives on the inputs and arguments, with its trace. -/
def Fn.calcNum (f : Fn) (inputs : Inputs) (args : Array Value := #[]) : Calc Float :=
  (·.toFloat) <$> f.calc inputs args

/-- Parse a decimal number as written in a CSV file: `0.0123`, `-4`, `1.5e-05`. -/
def parseDecimal (s : String) : Option Float := do
  let s := s.trimAscii.toString
  let (neg, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  let (mant, exp) := match s.splitOn "e" with
    | [m, e] => (m, e)
    | _ => match s.splitOn "E" with
      | [m, e] => (m, e)
      | _ => (s, "0")
  let (whole, frac) := match mant.splitOn "." with
    | [w, f] => (w, f)
    | _ => (mant, "")
  let digits ← (whole ++ frac).toNat?
  let e : Int ← (if exp.startsWith "+" then (exp.drop 1).toString else exp).toInt?
  let e := e - frac.length
  let v := if e ≥ 0 then Float.ofScientific digits false e.toNat
    else Float.ofScientific digits true (-e).toNat
  return if neg then -v else v

end Polity.Lang
