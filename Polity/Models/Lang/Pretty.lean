import Polity.Models.Lang.Core
import Polity.Models.Lang.Number

/-!
# Expressions as formulas

`Expr.formula` writes an expression back in the syntax of the language, with only the
parentheses it needs. The trace of a computation and the "how this is computed" panel of the
website show each step's formula this way.
-/

namespace Polity.Lang

def BinOp.symbol : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .pow => "^"
  | .min => "min" | .max => "max"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="
  | .and => "&&" | .or => "||"

/-- The precedence of an infix operator and of its left and right operands, as in the parser. -/
def BinOp.prec : BinOp → Nat × Nat × Nat
  | .pow => (75, 76, 75)
  | .mul | .div => (70, 70, 71)
  | .add | .sub => (65, 65, 66)
  | .lt | .le | .gt | .ge | .eq | .ne => (50, 51, 51)
  | .and => (35, 36, 35)
  | .or => (30, 31, 30)
  | .min | .max => (1024, 0, 0)

def UnOp.name : UnOp → String
  | .neg => "-" | .not => "!" | .floor => "floor" | .round => "round" | .abs => "abs"

/-- The expression as text, parenthesised if its precedence is below `p`. -/
partial def Expr.fmt (p : Nat := 0) : Expr → String
  | .num v => if v < 0 then paren (p > 0) (shortest v) else shortest v
  | .bool b => toString b
  | .var n => n
  | .param q => q.name
  | .input i => i.name
  | .un .neg a => paren (p > 1023) s!"-{a.fmt 1024}"
  | .un .not a => paren (p > 1023) s!"!{a.fmt 1024}"
  | .un op a => s!"{op.name}({a.fmt})"
  | .bin .min a b => s!"min({a.fmt}, {b.fmt})"
  | .bin .max a b => s!"max({a.fmt}, {b.fmt})"
  | .bin op a b =>
    let (q, l, r) := op.prec
    paren (p > q) s!"{a.fmt l} {op.symbol} {b.fmt r}"
  | .ite c a b => paren (p > 0) s!"if {c.fmt} then {a.fmt} else {b.fmt}"
  | .let_ n v b => paren (p > 0) s!"let {n} := {v.fmt}; {b.fmt}"
  | .step n _ _ v b => paren (p > 0) s!"let {n} := {v.fmt}; {b.fmt}"
  | .lookup t ks => s!"{t.name}[{", ".intercalate (ks.map (·.fmt)).toList}]"
  | .index v i => s!"{v.fmt 1024}[{i.fmt}]"
  | .len v => s!"len({v.fmt})"
  | .call f args => s!"{f.name}({", ".intercalate (args.map (·.fmt)).toList})"
  | .loop .tabulate _ _ i lo hi b =>
    paren (p > 0) s!"tabulate {i} in [{lo.fmt} : {hi.fmt}] => {b.fmt}"
  | .loop .fold acc init i lo hi b =>
    -- A sum written with `sum` reads as one.
    match b with
    | .bin .add (.var a) e =>
      if a == acc && acc == "sum_" ++ i && init matches .num 0 then
        paren (p > 0) s!"sum {i} in [{lo.fmt} : {hi.fmt}] => {e.fmt}"
      else paren (p > 0) s!"fold {acc} := {init.fmt} for {i} in [{lo.fmt} : {hi.fmt}] => {b.fmt}"
    | _ => paren (p > 0) s!"fold {acc} := {init.fmt} for {i} in [{lo.fmt} : {hi.fmt}] => {b.fmt}"
  | .loop .scan acc init i lo hi b =>
    paren (p > 0) s!"scan {acc} := {init.fmt} for {i} in [{lo.fmt} : {hi.fmt}] => {b.fmt}"
where
  paren (b : Bool) (s : String) : String := if b then s!"({s})" else s

/-- The expression as a formula. -/
def Expr.formula (e : Expr) : String := e.fmt

end Polity.Lang
