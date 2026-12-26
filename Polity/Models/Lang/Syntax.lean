import Lean
import Polity.Models.Lang.Core

/-!
# The front end of the model language

A function of the language is declared with `model_fn`:

```
/-- The Rentenzugangsfaktor: 0.3 % less per month drawn early, 0.5 % more per month late. -/
model_fn accessFactor (startMonths : num) (normalMonths : num) : num :=
  let early := max(0, normalMonths - startMonths)
  let late := max(0, startMonths - normalMonths)
  1 - earlyDeduction * early + lateIncrease * late
```

which defines `accessFactor : Polity.Lang.Fn` and type-checks it at once, so that an ill-typed
model does not compile. Inside, expressions are written as formulas:

* numbers `0.5`, `true`, `false`, variables, `(e)`;
* `a + b`, `a - b`, `a * b`, `a / b`, `a ^ b`, `-a`, comparisons `<`, `<=`, `>`, `>=`, `==`, `!=`,
  `a && b`, `a || b`, `!a`;
* the built-in functions `min(a, b)`, `max(a, b)`, `floor(a)`, `round(a)`, `abs(a)`, `len(v)`;
* `f(a, b)`, a call of another `model_fn` `f`;
* `p`, a `Param` or an `Input` of that name in Lean; `T[k]` and `T[k, l]`, a lookup in a `Table` `T`; `v[i]`,
  the element `i` of a local vector `v`;
* `if c then a else b`;
* `let x := e` and `step x "what it is" "unit" := e`, each followed by the rest on the next line;
* `sum i in [lo : hi] => e`, `fold acc := init for i in [lo : hi] => e`,
  `scan acc := init for i in [lo : hi] => e` and `tabulate i in [lo : hi] => e`, with `i` running
  over the integers from `lo` while below `hi`, as in Lean's `[lo:hi]`.

A name bound by `let`, `step`, a loop or a parameter is a local; any other name is a Lean constant:
a `Param`, a `Table` or a `Fn`.
-/

namespace Polity.Lang

open Lean Elab Command Term Meta

declare_syntax_cat mexpr (behavior := both)

syntax:max num : mexpr
syntax:max scientific : mexpr
syntax:max ident : mexpr
syntax:max ident noWs "(" mexpr,* ")" : mexpr
syntax:max ident noWs "[" mexpr,+ "]" : mexpr
syntax:max "(" mexpr ")" : mexpr
syntax:max "-" mexpr:max : mexpr
syntax:max "!" mexpr:max : mexpr
syntax:75 mexpr:76 " ^ " mexpr:75 : mexpr
syntax:70 mexpr:70 " * " mexpr:71 : mexpr
syntax:70 mexpr:70 " / " mexpr:71 : mexpr
syntax:65 mexpr:65 " + " mexpr:66 : mexpr
syntax:65 mexpr:65 " - " mexpr:66 : mexpr
syntax:50 mexpr:51 " < " mexpr:51 : mexpr
syntax:50 mexpr:51 " <= " mexpr:51 : mexpr
syntax:50 mexpr:51 " > " mexpr:51 : mexpr
syntax:50 mexpr:51 " >= " mexpr:51 : mexpr
syntax:50 mexpr:51 " == " mexpr:51 : mexpr
syntax:50 mexpr:51 " != " mexpr:51 : mexpr
syntax:35 mexpr:36 " && " mexpr:35 : mexpr
syntax:30 mexpr:31 " || " mexpr:30 : mexpr
syntax:lead "if " mexpr " then " mexpr " else " mexpr : mexpr
syntax:lead "let " ident " := " mexpr (";")? mexpr : mexpr
syntax:lead "step " ident str (str)? " := " mexpr (";")? mexpr : mexpr
syntax:lead "sum " ident " in " "[" mexpr " : " mexpr "]" " => " mexpr : mexpr
syntax:lead "tabulate " ident " in " "[" mexpr " : " mexpr "]" " => " mexpr : mexpr
syntax:lead "fold " ident " := " mexpr " for " ident " in " "[" mexpr " : " mexpr "]" " => "
  mexpr : mexpr
syntax:lead "scan " ident " := " mexpr " for " ident " in " "[" mexpr " : " mexpr "]" " => "
  mexpr : mexpr

/-- The built-in functions of one argument. -/
def unaryBuiltins : List (String × Name) :=
  [("floor", ``Polity.Lang.UnOp.floor), ("round", ``Polity.Lang.UnOp.round), ("abs", ``Polity.Lang.UnOp.abs)]

/-- The built-in functions of two arguments. -/
def binaryBuiltins : List (String × Name) :=
  [("min", ``Polity.Lang.BinOp.min), ("max", ``Polity.Lang.BinOp.max), ("pow", ``Polity.Lang.BinOp.pow)]

private def strOf (i : Ident) : String := i.getId.toString

private def quoteStr (s : String) : Term := Syntax.mkStrLit s

/-- The term of type `Expr` an expression of the language stands for, given the names bound in
the language around it. -/
partial def translate (locals : List String) (stx : TSyntax `mexpr) : MacroM Term := do
  let go := translate locals
  let bin (op : Name) (a b : TSyntax `mexpr) : MacroM Term := do
    `(Polity.Lang.Expr.bin $(mkIdent op) $(← go a) $(← go b))
  match stx with
  | `(mexpr| $n:num) => `(Polity.Lang.Expr.num ($n : Float))
  | `(mexpr| $s:scientific) => `(Polity.Lang.Expr.num ($s : Float))
  | `(mexpr| ($e)) => go e
  | `(mexpr| $i:ident) =>
    let n := strOf i
    if n == "true" then `(Polity.Lang.Expr.bool true)
    else if n == "false" then `(Polity.Lang.Expr.bool false)
    else if locals.contains n then `(Polity.Lang.Expr.var $(quoteStr n))
    else `(Polity.Lang.Ref.expr $i)
  | `(mexpr| $f:ident($args,*)) =>
    let n := strOf f
    let as := args.getElems
    if let some op := unaryBuiltins.lookup n then
      unless as.size == 1 do Macro.throwErrorAt f s!"{n} takes one argument"
      `(Polity.Lang.Expr.un $(mkIdent op) $(← go as[0]!))
    else if let some op := binaryBuiltins.lookup n then
      unless as.size == 2 do Macro.throwErrorAt f s!"{n} takes two arguments"
      bin op as[0]! as[1]!
    else if n == "len" then
      unless as.size == 1 do Macro.throwErrorAt f "len takes one argument"
      `(Polity.Lang.Expr.len $(← go as[0]!))
    else if locals.contains n then Macro.throwErrorAt f s!"{n} is a local, not a function"
    else
      let ts ← as.mapM go
      `(Polity.Lang.Expr.call $f #[$ts,*])
  | `(mexpr| $t:ident[$keys,*]) =>
    let n := strOf t
    let ks := keys.getElems
    if locals.contains n then
      unless ks.size == 1 do Macro.throwErrorAt t "a vector takes one index"
      `(Polity.Lang.Expr.index (Polity.Lang.Expr.var $(quoteStr n)) $(← go ks[0]!))
    else
      let ts ← ks.mapM go
      `(Polity.Lang.Expr.lookup $t #[$ts,*])
  | `(mexpr| -$a) => do `(Polity.Lang.Expr.un .neg $(← go a))
  | `(mexpr| !$a) => do `(Polity.Lang.Expr.un .not $(← go a))
  | `(mexpr| $a ^ $b) => bin ``Polity.Lang.BinOp.pow a b
  | `(mexpr| $a * $b) => bin ``Polity.Lang.BinOp.mul a b
  | `(mexpr| $a / $b) => bin ``Polity.Lang.BinOp.div a b
  | `(mexpr| $a + $b) => bin ``Polity.Lang.BinOp.add a b
  | `(mexpr| $a - $b) => bin ``Polity.Lang.BinOp.sub a b
  | `(mexpr| $a < $b) => bin ``Polity.Lang.BinOp.lt a b
  | `(mexpr| $a <= $b) => bin ``Polity.Lang.BinOp.le a b
  | `(mexpr| $a > $b) => bin ``Polity.Lang.BinOp.gt a b
  | `(mexpr| $a >= $b) => bin ``Polity.Lang.BinOp.ge a b
  | `(mexpr| $a == $b) => bin ``Polity.Lang.BinOp.eq a b
  | `(mexpr| $a != $b) => bin ``Polity.Lang.BinOp.ne a b
  | `(mexpr| $a && $b) => bin ``Polity.Lang.BinOp.and a b
  | `(mexpr| $a || $b) => bin ``Polity.Lang.BinOp.or a b
  | `(mexpr| if $c then $a else $b) => do `(Polity.Lang.Expr.ite $(← go c) $(← go a) $(← go b))
  | `(mexpr| let $x := $v $[;]? $body) => do
    `(Polity.Lang.Expr.let_ $(quoteStr (strOf x)) $(← go v) $(← translate (strOf x :: locals) body))
  | `(mexpr| step $x $d $[$u]? := $v $[;]? $body) => do
    let unit := quoteStr ((u.map (·.getString)).getD "")
    `(Polity.Lang.Expr.step $(quoteStr (strOf x)) $d $unit $(← go v)
        $(← translate (strOf x :: locals) body))
  | `(mexpr| sum $i in [$lo : $hi] => $body) => do
    let acc := "sum_" ++ strOf i
    let inner ← translate (strOf i :: acc :: locals) body
    `(Polity.Lang.Expr.loop .fold $(quoteStr acc) (Polity.Lang.Expr.num 0) $(quoteStr (strOf i)) $(← go lo) $(← go hi)
        (Polity.Lang.Expr.bin .add (Polity.Lang.Expr.var $(quoteStr acc)) $inner))
  | `(mexpr| tabulate $i in [$lo : $hi] => $body) => do
    `(Polity.Lang.Expr.loop .tabulate "" (Polity.Lang.Expr.num 0) $(quoteStr (strOf i)) $(← go lo) $(← go hi)
        $(← translate (strOf i :: locals) body))
  | `(mexpr| fold $acc := $init for $i in [$lo : $hi] => $body) => do
    `(Polity.Lang.Expr.loop .fold $(quoteStr (strOf acc)) $(← go init) $(quoteStr (strOf i)) $(← go lo)
        $(← go hi) $(← translate (strOf i :: strOf acc :: locals) body))
  | `(mexpr| scan $acc := $init for $i in [$lo : $hi] => $body) => do
    `(Polity.Lang.Expr.loop .scan $(quoteStr (strOf acc)) $(← go init) $(quoteStr (strOf i)) $(← go lo)
        $(← go hi) $(← translate (strOf i :: strOf acc :: locals) body))
  | _ => Macro.throwErrorAt stx "not an expression of the model language"

/-- `[mexpr| e]` is the `Expr` that `e` stands for, with no locals bound. -/
syntax "[mexpr| " mexpr "]" : term

macro_rules
  | `([mexpr| $e]) => translate [] e

syntax modelBinder := "(" ident " : " ident ")"

/-- Declare a function of the model language: see the module docstring. -/
syntax (name := modelFn) (docComment)? "model_fn " ident modelBinder* " : " ident " := " mexpr :
  command

private def tyOf (i : Ident) : CommandElabM Term :=
  match i.getId.toString with
  | "num" => `(Polity.Lang.Ty.num)
  | "bool" => `(Polity.Lang.Ty.bool)
  | "vec" => `(Polity.Lang.Ty.vec)
  | t => throwErrorAt i s!"unknown type {t}: num, bool or vec"

/-- The doc comment's text. -/
private def docText (d : Option (TSyntax ``Lean.Parser.Command.docComment)) : String :=
  match d with
  | some d => d.getDocString.trimAscii.toString
  | none => ""

@[command_elab modelFn]
def elabModelFn : CommandElab := fun stx => do
  match stx with
  | `($[$doc?]? model_fn $name $bs:modelBinder* : $ret := $body) =>
    let params ← bs.mapM fun b => match b with
      | `(modelBinder| ($x : $t)) => return (x, t)
      | _ => throwUnsupportedSyntax
    let paramTerms ← params.mapM fun (x, t) => do
      `(($(quoteStr (strOf x)), $(← tyOf t)))
    let locals := (params.map (strOf ·.1)).toList
    let bodyTerm ← liftMacroM (translate locals body)
    let fnName := match name.getId with
      | .str _ s => s
      | n => n.toString
    let file := (← getMainModule).components.foldl (init := "") fun acc c =>
      if acc.isEmpty then c.toString else acc ++ "/" ++ c.toString
    let line := ((← getFileMap).toPosition (stx.getPos?.getD 0)).line
    let source := s!"{file}.lean:{line}"
    let retTerm ← tyOf ret
    let docStr := quoteStr (docText doc?)
    let cmd ← match doc? with
      | some d => `($d:docComment def $name : Polity.Lang.Fn :=
          .mk $(quoteStr fnName) $docStr #[$paramTerms,*] $retTerm $bodyTerm $(quoteStr source))
      | none => `(def $name : Polity.Lang.Fn :=
          .mk $(quoteStr fnName) $docStr #[$paramTerms,*] $retTerm $bodyTerm $(quoteStr source))
    elabCommand cmd
    -- Check the function as soon as it is defined.
    let declName := (← getCurrNamespace) ++ name.getId
    let fn ← liftTermElabM do
      unsafe evalConst Fn declName
    match fn.check with
    | .ok () => pure ()
    | .error e => throwErrorAt name e
  | _ => throwUnsupportedSyntax

end Polity.Lang
