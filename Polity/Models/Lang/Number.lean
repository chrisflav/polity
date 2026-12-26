import Lean

/-!
# Numbers written exactly

Generated code and golden files must carry each `Float` exactly, so that TypeScript reads back the
very number Lean computed with. `Float.toString` rounds to a few digits; `shortest x` is the
shortest decimal that reads back as `x` (at most 17 significant digits), found with exact integer
arithmetic and Lean's correctly rounded `Float.ofScientific`.
-/

namespace Polity.Lang

open Lean

/-- `x` as `m · 2^e`, `m` a natural number, for finite `x > 0`. -/
private def binary (x : Float) : Nat × Int :=
  let (mant, e) := x.frExp
  ((mant * 9007199254740992).toUInt64.toNat, e - 53)

/-- `n / d` rounded to the nearest natural number, halves up. -/
private def roundDiv (n d : Nat) : Nat := (2 * n + d) / (2 * d)

/-- The `p`-digit decimal `d · 10^t` nearest to `m · 2^e`, given a guess of `t`. -/
private partial def digitsAt (m : Nat) (e : Int) (p : Nat) (t : Int) (tries : Nat := 4) :
    Nat × Int :=
  -- x / 10^t = m · 2^e / 10^t as a ratio of natural numbers.
  let num := m * (if e ≥ 0 then 2 ^ e.toNat else 1) * (if t < 0 then 10 ^ (-t).toNat else 1)
  let den := (if e < 0 then 2 ^ (-e).toNat else 1) * (if t > 0 then 10 ^ t.toNat else 1)
  let d := roundDiv num den
  if tries == 0 then (d, t)
  else if d ≥ 10 ^ p then digitsAt m e p (t + 1) (tries - 1)
  else if p > 0 && d < 10 ^ (p - 1) then digitsAt m e p (t - 1) (tries - 1)
  else (d, t)

private def readBack (d : Nat) (t : Int) : Float :=
  if t ≥ 0 then Float.ofScientific d false t.toNat else Float.ofScientific d true (-t).toNat

/-- The shortest decimal `(d, t)` with `d · 10^t = x` when read as a double, for finite `x > 0`. -/
def shortestParts (x : Float) : Nat × Int := Id.run do
  let (m, e) := binary x
  let guess : Int := (Float.log10 x).floor.toInt64.toInt
  for p in [1:18] do
    let (d, t) := digitsAt m e p (guess - p + 1)
    if readBack d t == x then return (d, t)
  return digitsAt m e 17 (guess - 16)

/-- The digits of `d · 10^t` as a JavaScript or JSON number literal. -/
private def render (d : Nat) (t : Int) : String :=
  let ds := toString d
  let n : Int := ds.length
  let pos := n + t
  if t ≥ 0 && pos ≤ 21 then ds ++ String.ofList (List.replicate t.toNat '0')
  else if 0 < pos && pos ≤ 21 then
    (ds.take pos.toNat).toString ++ "." ++ (ds.drop pos.toNat).toString
  else if -6 < pos && pos ≤ 0 then "0." ++ String.ofList (List.replicate (-pos).toNat '0') ++ ds
  else
    let rest := (ds.drop 1).toString
    (ds.take 1).toString ++ (if rest.isEmpty then "" else "." ++ rest) ++ s!"e{pos - 1}"

/-- The shortest literal that reads back as `x`: `0.003`, `40.79`, `-1e-7`; `NaN`, `Infinity`
and `-Infinity` for the values that are not finite. -/
def shortest (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if x > 0 then "Infinity" else "-Infinity")
  else if x == 0 then (if 1 / x < 0 then "-0" else "0")
  else
    let (d, t) := shortestParts x.abs
    (if x < 0 then "-" else "") ++ render d t

/-- `x` as a JSON number, exactly; `null` if it is not finite. -/
def exactJson (x : Float) : Json :=
  if x.isNaN || x.isInf then .null
  else if x == 0 then .num 0
  else
    let (d, t) := shortestParts x.abs
    let m : Int := if x < 0 then -(d : Int) else d
    if t ≥ 0 then .num { mantissa := m * 10 ^ t.toNat, exponent := 0 }
    else .num { mantissa := m, exponent := (-t).toNat }

end Polity.Lang
