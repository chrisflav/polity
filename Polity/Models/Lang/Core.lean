import Polity.Data.Crisis

/-!
# A small typed language for interactive models

A model the website runs in the browser is written once, in this language, and then both evaluated
in Lean (for the analysis text and the tests, `Polity.Lang.Fn.eval`) and translated to TypeScript
(for the browser, `Polity.Lang.TypeScript`). The language has only what such models need:

* values of three types: numbers (`Float`, IEEE double precision as in JavaScript), booleans, and
  vectors of numbers;
* arithmetic, comparisons, `min`, `max`, `floor`, `round`, `abs`, `pow`, `if … then … else …`;
* `let` and `step`, a `let` whose value is recorded in the trace under its name;
* cited parameters (`Param`) and tables (`Table`) looked up by an integer key;
* bounded loops over a range of integers: `fold` (one accumulator), `scan` (the vector of the
  accumulator's values) and `tabulate` (a vector of values);
* calls of other functions of the language (`Fn`).

There are no records, no recursion and no higher-order functions, so that every program
terminates and translates to plain TypeScript. A second scheme is written as further `Fn`s; a
generic computation over schemes is a Lean function from the scheme's `Fn`s to new `Fn`s.

The front end (`Polity.Lang.Syntax`) makes programs read like formulas; the checker
(`Fn.check`) types them when they are declared. See `docs/model-language.md` for the semantics.
-/

namespace Polity.Lang

open Lean

/-- The types of the language. -/
inductive Ty where
  | num
  | bool
  | vec
  deriving Repr, Inhabited, BEq, DecidableEq, ToJson, FromJson

instance : ToString Ty where
  toString | .num => "num" | .bool => "bool" | .vec => "vec"

/-- A number the model takes from a law, a table or a publication, with where it comes from. -/
structure Param where
  /-- The name in generated code: a valid identifier. -/
  name : String
  value : Float
  /-- Written after the value: `€`, `%`, ` EP`. -/
  unit : String := ""
  description : String
  /-- The law or publication, and the date it applies from. -/
  source : Link
  deriving Repr, Inhabited, ToJson, FromJson

/-- An input of a model: what the reader sets with a slider, a box or a choice. Every function of
the model can read every input; the website draws the controls from these declarations. -/
structure Input where
  /-- The name in generated code: a valid identifier. -/
  name : String
  ty : Ty := .num
  label : String
  description : String := ""
  /-- The default, and for a number its range and step; a boolean's default is 1 or 0. -/
  default : Float
  min : Float := 0
  max : Float := 0
  step : Float := 1
  unit : String := ""
  /-- For a choice: the values and their labels. -/
  options : Array (Float × String) := #[]
  deriving Repr, Inhabited, ToJson, FromJson

/-- A table looked up by one or two integer keys: the value at key `k` (or `k`, `l`) is
`values[(k - start) * cols + (l - colStart)]`, with each index held within the table. -/
structure Table where
  name : String
  description : String
  source : Link
  /-- The key of the first row. -/
  start : Int
  rows : Nat
  /-- The key of the first column, and the number of columns; one column for a 1-D table. -/
  colStart : Int := 0
  cols : Nat := 1
  values : Array Float
  /-- What the keys are, for the documentation: `birth year`, `age`. -/
  keys : Array String := #[]
  deriving Repr, Inhabited, ToJson, FromJson

/-- Operators of one argument. -/
inductive UnOp where
  | neg | not | floor | round | abs
  deriving Repr, Inhabited, BEq

/-- Operators of two arguments. -/
inductive BinOp where
  | add | sub | mul | div | pow | min | max
  | lt | le | gt | ge | eq | ne
  | and | or
  deriving Repr, Inhabited, BEq

/-- The kinds of bounded loop. -/
inductive LoopKind where
  /-- The accumulator after the last step. -/
  | fold
  /-- The vector of the accumulator after each step. -/
  | scan
  /-- The vector of the body's values; it has no accumulator. -/
  | tabulate
  deriving Repr, Inhabited, BEq

mutual

/-- An expression. Variables are named; `Fn.check` makes sure each is bound and well typed. -/
inductive Expr where
  | num (v : Float)
  | bool (b : Bool)
  | var (name : String)
  | param (p : Param)
  | input (i : Input)
  | un (op : UnOp) (a : Expr)
  | bin (op : BinOp) (a b : Expr)
  | ite (c a b : Expr)
  | let_ (name : String) (v body : Expr)
  /-- A `let` whose value is recorded in the trace, with what it is in words. -/
  | step (name description unit : String) (v body : Expr)
  | lookup (t : Table) (keys : Array Expr)
  /-- The element of a vector, the index held within the vector. -/
  | index (v i : Expr)
  /-- The length of a vector. -/
  | len (v : Expr)
  | call (f : Fn) (args : Array Expr)
  /-- `kind acc := init for i in [lo : hi] => body`: `i` runs over the integers from `lo` while
  below `hi`. -/
  | loop (kind : LoopKind) (acc : String) (init : Expr) (i : String) (lo hi body : Expr)

/-- A function of the language. -/
inductive Fn where
  | mk (name : String) (doc : String) (params : Array (String × Ty)) (ret : Ty) (body : Expr)
    (source : String)

end

instance : Inhabited Expr := ⟨.num 0⟩
instance : Inhabited Fn := ⟨.mk "" "" #[] .num default ""⟩

namespace Fn

def name : Fn → String | .mk n .. => n
def doc : Fn → String | .mk _ d .. => d
def params : Fn → Array (String × Ty) | .mk _ _ ps .. => ps
def ret : Fn → Ty | .mk _ _ _ r .. => r
def body : Fn → Expr | .mk _ _ _ _ b _ => b
def source : Fn → String | .mk _ _ _ _ _ s => s

end Fn

/-- What a name outside the language stands for in an expression: a parameter or an input. -/
class Ref (α : Type) where
  expr : α → Expr

instance : Ref Param := ⟨.param⟩
instance : Ref Input := ⟨.input⟩

/-! ## Values -/

/-- A value of the language. -/
inductive Value where
  | num (v : Float)
  | bool (b : Bool)
  | vec (v : Array Float)
  deriving Repr, Inhabited

instance : ToJson Value where
  toJson
    | .num v => toJson v
    | .bool b => toJson b
    | .vec v => toJson v

namespace Value

def ty : Value → Ty
  | .num _ => .num | .bool _ => .bool | .vec _ => .vec

/-- The number of a value; a boolean is 1 or 0. The checker rules out the other cases. -/
def toFloat : Value → Float
  | .num v => v
  | .bool b => if b then 1 else 0
  | .vec _ => 0

def toBool : Value → Bool
  | .bool b => b
  | .num v => v != 0
  | .vec _ => false

def toVec : Value → Array Float
  | .vec v => v
  | _ => #[]

end Value

/-! ## Semantics shared with the generated TypeScript

Every operation below has a twin in the prelude of the generated file
(`Polity.Lang.TypeScript.prelude`), written to give the same result bit for bit, except `pow`,
which both sides take from their platform's library and may differ in the last place. -/

/-- The smaller of two numbers: `a` if `a ≤ b`, else `b` (so `min NaN 1 = 1`, as in the
TypeScript twin `min`). -/
def fmin (a b : Float) : Float := if a ≤ b then a else b

def fmax (a b : Float) : Float := if a ≥ b then a else b

/-- Rounding half away from zero, as C's `round`. -/
def fround (x : Float) : Float := x.round

/-- An index into `n` elements: `floor k - start`, held within `0 … n - 1`. -/
def clampIndex (k : Float) (start : Int) (n : Nat) : Nat :=
  let i := k.floor - Float.ofInt start
  if n == 0 then 0
  else if !(i > 0) then 0  -- also NaN
  else if i ≥ (n - 1).toFloat then n - 1
  else i.toUInt64.toNat

def Table.at (t : Table) (keys : Array Float) : Float :=
  let r := clampIndex (keys[0]?.getD 0) t.start t.rows
  let c := if t.cols > 1 then clampIndex (keys[1]?.getD 0) t.colStart t.cols else 0
  t.values[r * t.cols + c]?.getD (0 / 0)

/-- The number of steps of a loop from `lo` while below `hi`: none if `hi ≤ lo` or either is not
a number, and at most a million. -/
def loopCount (lo hi : Float) : Nat :=
  let n := (hi - lo).ceil
  if !(n > 0) then 0 else if n > 1e6 then 1000000 else n.toUInt64.toNat

/-! ## Checking -/

abbrev Ctx := List (String × Ty)

mutual

/-- The type of an expression in a context of variables, or why it has none. `inLoop` forbids
`step`, whose value would be recorded once per iteration. -/
partial def Expr.check (ctx : Ctx) (inLoop : Bool) : Expr → Except String Ty
  | .num _ => pure .num
  | .bool _ => pure .bool
  | .var n => match ctx.lookup n with
    | some t => pure t
    | none => throw s!"unbound variable {n}"
  | .param _ => pure .num
  | .input i => pure i.ty
  | .un op a => do
    let t ← a.check ctx inLoop
    match op with
    | .not => expect "!" .bool t; pure .bool
    | _ => expect s!"{repr op}" .num t; pure .num
  | .bin op a b => do
    let ta ← a.check ctx inLoop
    let tb ← b.check ctx inLoop
    match op with
    | .and | .or => expect "&&/||" .bool ta; expect "&&/||" .bool tb; pure .bool
    | .eq | .ne =>
      unless ta == tb && ta != .vec do throw s!"cannot compare {ta} with {tb}"
      pure .bool
    | .lt | .le | .gt | .ge => expect "comparison" .num ta; expect "comparison" .num tb; pure .bool
    | _ => expect s!"{repr op}" .num ta; expect s!"{repr op}" .num tb; pure .num
  | .ite c a b => do
    expect "if" .bool (← c.check ctx inLoop)
    let ta ← a.check ctx inLoop
    let tb ← b.check ctx inLoop
    unless ta == tb do throw s!"the branches of an if have types {ta} and {tb}"
    pure ta
  | .let_ n v body => do
    let t ← v.check ctx inLoop
    body.check ((n, t) :: ctx) inLoop
  | .step n _ _ v body => do
    if inLoop then throw s!"step {n} inside a loop: use let"
    let t ← v.check ctx inLoop
    unless t == .num || t == .bool do throw s!"step {n} records a {t}: only numbers and booleans"
    body.check ((n, t) :: ctx) inLoop
  | .lookup t keys => do
    unless keys.size == (if t.cols > 1 then 2 else 1) do
      throw s!"table {t.name} takes {if t.cols > 1 then 2 else 1} keys"
    unless t.values.size == t.rows * t.cols do
      throw s!"table {t.name} has {t.values.size} values, not {t.rows} × {t.cols}"
    for k in keys do expect s!"key of {t.name}" .num (← k.check ctx inLoop)
    pure .num
  | .index v i => do
    expect "indexing" .vec (← v.check ctx inLoop)
    expect "index" .num (← i.check ctx inLoop)
    pure .num
  | .len v => do expect "len" .vec (← v.check ctx inLoop); pure .num
  | .call f args => do
    unless args.size == f.params.size do
      throw s!"{f.name} takes {f.params.size} arguments, given {args.size}"
    for (a, (p, t)) in args.zip f.params do
      let ta ← a.check ctx inLoop
      unless ta == t do throw s!"argument {p} of {f.name} is a {t}, given a {ta}"
    pure f.ret
  | .loop kind acc init i lo hi body => do
    expect "loop bound" .num (← lo.check ctx inLoop)
    expect "loop bound" .num (← hi.check ctx inLoop)
    match kind with
    | .tabulate =>
      expect "tabulate" .num (← body.check ((i, .num) :: ctx) true)
      pure .vec
    | _ =>
      let ti ← init.check ctx inLoop
      let tb ← body.check ((i, .num) :: (acc, ti) :: ctx) true
      unless tb == ti do throw s!"the accumulator {acc} starts as a {ti} but the body gives a {tb}"
      if kind == .scan then
        expect "scan" .num ti
        pure .vec
      else pure ti
where
  expect (what : String) (want got : Ty) : Except String Unit :=
    unless want == got do throw s!"{what}: expected a {want}, got a {got}"

/-- Check a function: its body has its return type in the context of its parameters. -/
partial def Fn.check (f : Fn) : Except String Unit := do
  let t ← (f.body.check f.params.toList.reverse false).mapError (s!"{f.name}: " ++ ·)
  unless t == f.ret do throw s!"{f.name}: declared {f.ret}, body is a {t}"

end

/-! ## Evaluation -/

/-- A step's value as recorded: the function and step names, the description and the value. -/
structure StepValue where
  fn : String
  name : String
  description : String
  unit : String
  value : Float
  deriving Repr, Inhabited, ToJson, FromJson

/-- What an evaluation records: the steps outside loops, in order, and the parameters and tables
it read, once each. -/
structure Record where
  steps : Array StepValue := #[]
  params : Array Param := #[]
  tables : Array Table := #[]
  deriving Inhabited

/-- The values of a model's inputs, by name. -/
abbrev Inputs := List (String × Value)

abbrev EvalM := ReaderT Inputs (StateM Record)

abbrev Env := List (String × Value)

mutual

/-- The value of an expression. `quiet` (inside loops) records nothing. -/
partial def Expr.eval (fn : String) (env : Env) (quiet : Bool) : Expr → EvalM Value
  | .num v => pure (.num v)
  | .bool b => pure (.bool b)
  | .var n => pure ((env.lookup n).getD (.num (0 / 0)))
  | .param p => do
    unless quiet do
      modify fun r => if r.params.any (·.name == p.name) then r else { r with params := r.params.push p }
    pure (.num p.value)
  | .input i => do
    match (← read).lookup i.name with
    | some v => pure v
    | none => pure (if i.ty == .bool then .bool (i.default != 0) else .num i.default)
  | .un op a => do
    let v ← a.eval fn env quiet
    pure <| match op with
      | .neg => .num (-v.toFloat)
      | .not => .bool (!v.toBool)
      | .floor => .num v.toFloat.floor
      | .round => .num (fround v.toFloat)
      | .abs => .num v.toFloat.abs
  | .bin .and a b => do
    if (← a.eval fn env quiet).toBool then return .bool (← b.eval fn env quiet).toBool
    else return .bool false
  | .bin .or a b => do
    if (← a.eval fn env quiet).toBool then return .bool true
    else return .bool (← b.eval fn env quiet).toBool
  | .bin op a b => do
    let va ← a.eval fn env quiet
    let vb ← b.eval fn env quiet
    let x := va.toFloat
    let y := vb.toFloat
    pure <| match op with
      | .add => .num (x + y) | .sub => .num (x - y) | .mul => .num (x * y)
      | .div => .num (x / y) | .pow => .num (Float.pow x y)
      | .min => .num (fmin x y) | .max => .num (fmax x y)
      | .lt => .bool (x < y) | .le => .bool (x ≤ y) | .gt => .bool (x > y)
      | .ge => .bool (x ≥ y)
      | .eq => match va, vb with
        | .bool p, .bool q => .bool (p == q)
        | _, _ => .bool (x == y)
      | .ne => match va, vb with
        | .bool p, .bool q => .bool (p != q)
        | _, _ => .bool (x != y)
      | .and | .or => .bool false
  | .ite c a b => do
    if (← c.eval fn env quiet).toBool then a.eval fn env quiet else b.eval fn env quiet
  | .let_ n v body => do
    let x ← v.eval fn env quiet
    body.eval fn ((n, x) :: env) quiet
  | .step n d u v body => do
    let x ← v.eval fn env quiet
    unless quiet do
      let sv : StepValue := { fn, name := n, description := d, unit := u, value := x.toFloat }
      modify fun r => { r with steps := r.steps.push sv }
    body.eval fn ((n, x) :: env) quiet
  | .lookup t keys => do
    let ks ← keys.mapM fun k => (·.toFloat) <$> k.eval fn env quiet
    unless quiet do
      modify fun r => if r.tables.any (·.name == t.name) then r else { r with tables := r.tables.push t }
    pure (.num (t.at ks))
  | .index v i => do
    let xs := (← v.eval fn env quiet).toVec
    let k := (← i.eval fn env quiet).toFloat
    pure (.num (xs[clampIndex k 0 xs.size]?.getD (0 / 0)))
  | .len v => do pure (.num (← v.eval fn env quiet).toVec.size.toFloat)
  | .call f args => do
    let vs ← args.mapM (·.eval fn env quiet)
    f.apply vs quiet
  | .loop kind acc init i lo hi body => do
    let l := (← lo.eval fn env quiet).toFloat
    let h := (← hi.eval fn env quiet).toFloat
    let n := loopCount l h
    match kind with
    | .tabulate =>
      let mut out : Array Float := Array.mkEmpty n
      for k in [0:n] do
        out := out.push (← body.eval fn ((i, .num (l + k.toFloat)) :: env) true).toFloat
      return .vec out
    | .fold =>
      let mut a ← init.eval fn env quiet
      for k in [0:n] do
        a ← body.eval fn ((i, .num (l + k.toFloat)) :: (acc, a) :: env) true
      return a
    | .scan =>
      let mut a ← init.eval fn env quiet
      let mut out : Array Float := Array.mkEmpty n
      for k in [0:n] do
        a ← body.eval fn ((i, .num (l + k.toFloat)) :: (acc, a) :: env) true
        out := out.push a.toFloat
      return .vec out

/-- Apply a function to argument values. -/
partial def Fn.apply (f : Fn) (args : Array Value) (quiet : Bool) : EvalM Value :=
  let env := (f.params.zip args).toList.reverse.map fun ((p, _), v) => (p, v)
  f.body.eval f.name env quiet

end

/-- Evaluate a function on the inputs and its arguments, with what it recorded. An input not
given takes its default. -/
def Fn.eval (f : Fn) (inputs : Inputs) (args : Array Value := #[]) : Value × Record :=
  ((f.apply args false).run inputs).run {}

/-! ## Traversal -/

mutual

/-- The functions an expression calls, directly or not, each once, callees first. -/
partial def Expr.calls (acc : Array Fn) : Expr → Array Fn
  | .un _ a | .len a => a.calls acc
  | .bin _ a b | .index a b => b.calls (a.calls acc)
  | .ite c a b => b.calls (a.calls (c.calls acc))
  | .let_ _ v b | .step _ _ _ v b => b.calls (v.calls acc)
  | .lookup _ ks => ks.foldl (fun acc k => k.calls acc) acc
  | .call f args =>
    let acc := args.foldl (fun acc a => a.calls acc) acc
    if acc.any (·.name == f.name) then acc else (f.closure acc).push f
  | .loop _ _ init _ lo hi body => body.calls (hi.calls (lo.calls (init.calls acc)))
  | _ => acc

/-- The functions a function calls, directly or not, added to `acc` callees first. -/
partial def Fn.closure (f : Fn) (acc : Array Fn) : Array Fn := f.body.calls acc

end

/-- The functions given and every function they call, callees first, each once. -/
def closureOf (fs : Array Fn) : Array Fn :=
  fs.foldl (init := #[]) fun acc f =>
    if acc.any (·.name == f.name) then acc else (f.closure acc).push f

/-- The inputs an expression reads, directly (not through calls). -/
partial def Expr.inputs (acc : Array Input) : Expr → Array Input
  | .input i => if acc.any (·.name == i.name) then acc else acc.push i
  | .un _ a | .len a => a.inputs acc
  | .bin _ a b | .index a b => b.inputs (a.inputs acc)
  | .ite c a b => b.inputs (a.inputs (c.inputs acc))
  | .let_ _ v b | .step _ _ _ v b => b.inputs (v.inputs acc)
  | .lookup _ ks | .call _ ks => ks.foldl (fun acc k => k.inputs acc) acc
  | .loop _ _ init _ lo hi body => body.inputs (hi.inputs (lo.inputs (init.inputs acc)))
  | _ => acc

/-- The parameters and tables an expression reads, directly (not through calls). -/
partial def Expr.reads (acc : Array Param × Array Table) : Expr → Array Param × Array Table
  | .param p => if acc.1.any (·.name == p.name) then acc else (acc.1.push p, acc.2)
  | .lookup t ks =>
    let acc := ks.foldl (fun acc k => k.reads acc) acc
    if acc.2.any (·.name == t.name) then acc else (acc.1, acc.2.push t)
  | .un _ a | .len a => a.reads acc
  | .bin _ a b | .index a b => b.reads (a.reads acc)
  | .ite c a b => b.reads (a.reads (c.reads acc))
  | .let_ _ v b | .step _ _ _ v b => b.reads (v.reads acc)
  | .call _ args => args.foldl (fun acc a => a.reads acc) acc
  | .loop _ _ init _ lo hi body => body.reads (hi.reads (lo.reads (init.reads acc)))
  | _ => acc

/-- Whether a variable occurs free in an expression. -/
partial def Expr.mentions (x : String) : Expr → Bool
  | .var n => n == x
  | .un _ a | .len a => a.mentions x
  | .bin _ a b | .index a b => a.mentions x || b.mentions x
  | .ite c a b => c.mentions x || a.mentions x || b.mentions x
  | .let_ n v b | .step n _ _ v b => v.mentions x || (n != x && b.mentions x)
  | .lookup _ ks | .call _ ks => ks.any (·.mentions x)
  | .loop _ acc init i lo hi body =>
    init.mentions x || lo.mentions x || hi.mentions x || (acc != x && i != x && body.mentions x)
  | _ => false

/-- A step of a function as declared: its name, description, unit and expression. -/
structure StepDecl where
  name : String
  description : String
  unit : String
  expr : Expr

/-- The steps of an expression, in order. -/
partial def Expr.steps : Expr → Array StepDecl
  | .step n d u v b => v.steps.push { name := n, description := d, unit := u, expr := v } ++ b.steps
  | .let_ _ v b => v.steps ++ b.steps
  | .ite c a b => c.steps ++ a.steps ++ b.steps
  | .un _ a | .len a => a.steps
  | .bin _ a b | .index a b => a.steps ++ b.steps
  | _ => #[]

end Polity.Lang
