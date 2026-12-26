import Polity.Models.Lang.Pretty

/-!
# TypeScript from the model language

`Module.typeScript` writes a module of the language as one TypeScript file: a small prelude that
gives the operations the semantics of the Lean evaluator, the parameters and tables as constants,
every function the module's entry points call, and the description of every step, parameter and
table, for the website's "how this is computed" panel. Nothing in the file is written by hand.

The translation is direct: a `let` or `step` is a `const`; `if` is a conditional expression, or an
`if` statement when a branch needs statements of its own, so that only the branch taken is
evaluated, as in Lean; a loop is a `for` loop over `count(lo, hi)` steps; a call passes the trace
on, except inside loops, where nothing is recorded. Each function takes its arguments in order and
an optional trace, into which it pushes every step as Lean records it.
-/

namespace Polity.Lang

open Lean

/-- A module to generate: its entry points, with the parameters and tables they read found by
walking them. -/
structure Module where
  /-- What the file is for, in its first comment. -/
  title : String
  /-- The Lean module that defines it, for the header. -/
  origin : String
  /-- The inputs, in the order the website shows them. -/
  inputs : Array Input
  /-- The functions the frontend calls; every function they call is included. -/
  entries : Array Fn

namespace TypeScript

/-- The words a generated name must not be. -/
def reserved : List String :=
  ["break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
    "else", "enum", "export", "extends", "false", "finally", "for", "function", "if", "import",
    "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true", "try",
    "typeof", "var", "void", "while", "with", "let", "static", "yield", "await", "implements",
    "interface", "package", "private", "protected", "public", "arguments", "eval", "undefined",
    "NaN", "Infinity", "Math", "Number", "trace", "inp", "params", "tables", "min", "max", "round",
    "count", "at", "lookup", "len"]

def tsType : Ty → String
  | .num => "number" | .bool => "boolean" | .vec => "number[]"

/-- The generator's state: the lines of the current function, its names in use, and a counter
for temporaries. -/
structure GenState where
  lines : Array String := #[]
  indent : Nat := 1
  used : List String := []
  fresh : Nat := 0
  /-- Whether the trace was passed on or pushed to. -/
  traced : Bool := false

abbrev GenM := StateM GenState

/-- A local in scope: its name in the language, in TypeScript, and its type. -/
abbrev Scope := List (String × String × Ty)

def line (s : String) : GenM Unit :=
  modify fun st => { st with lines := st.lines.push (String.ofList (List.replicate (2 * st.indent) ' ') ++ s) }

/-- A TypeScript name for a local of the language, distinct from every name in use. -/
def bind (n : String) : GenM String := do
  let st ← get
  let base := if reserved.contains n then n ++ "_" else n
  let mut name := base
  let mut k := 2
  while st.used.contains name do
    name := s!"{base}_{k}"
    k := k + 1
  set { st with used := name :: st.used }
  return name

def temp : GenM String := do
  let st ← get
  set { st with fresh := st.fresh + 1 }
  bind s!"t{st.fresh + 1}"

/-- Run `m` with its lines captured instead of written. -/
def capture {α : Type} (m : GenM α) (extra : Nat := 0) : GenM (α × Array String) := do
  let saved := (← get).lines
  modify fun st => { st with lines := #[], indent := st.indent + extra }
  let a ← m
  let st ← get
  set { st with lines := saved, indent := st.indent - extra }
  return (a, st.lines)

def emitLines (ls : Array String) : GenM Unit :=
  modify fun st => { st with lines := st.lines ++ ls }

/-- The type of an expression in scope; the checker has made sure it has one. -/
def typeOf (scope : Scope) (inLoop : Bool) (e : Expr) : Ty :=
  match e.check (scope.map fun (n, _, t) => (n, t)) inLoop with
  | .ok t => t
  | .error _ => .num

def binOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "===" | .ne => "!=="
  | .and => "&&" | .or => "||"
  | .pow | .min | .max => ""

/-- The TypeScript expression of an expression, with the statements it needs written first.
`fn` is the function's name, for the trace; `inLoop` means nothing is recorded. -/
partial def emit (fn : String) (scope : Scope) (inLoop : Bool) : Expr → GenM String
  | .num v => pure (if v < 0 then s!"({shortest v})" else shortest v)
  | .bool b => pure (toString b)
  | .var n => pure ((scope.lookup n).map (·.1) |>.getD "NaN")
  | .param p => pure s!"params.{p.name}"
  | .input i => pure s!"inp.{i.name}"
  | .un op a => do
    let x ← emit fn scope inLoop a
    pure <| match op with
      | .neg => s!"(-{x})" | .not => s!"(!{x})" | .floor => s!"Math.floor({x})"
      | .round => s!"round({x})" | .abs => s!"Math.abs({x})"
  | .bin .pow a b => do pure s!"Math.pow({← emit fn scope inLoop a}, {← emit fn scope inLoop b})"
  | .bin .min a b => do pure s!"min({← emit fn scope inLoop a}, {← emit fn scope inLoop b})"
  | .bin .max a b => do pure s!"max({← emit fn scope inLoop a}, {← emit fn scope inLoop b})"
  | .bin op a b => do
    let x ← emit fn scope inLoop a
    if op == .and || op == .or then
      -- The right operand is evaluated only if needed: its statements go under an `if`.
      let (y, ls) ← capture (emit fn scope inLoop b) 1
      if ls.isEmpty then return s!"({x} {binOp op} {y})"
      let t ← temp
      line s!"let {t}: boolean = {x};"
      line s!"if ({if op == .and then t else s!"!{t}"}) \{"
      emitLines ls
      line s!"  {t} = {y};"
      line "}"
      return t
    let y ← emit fn scope inLoop b
    pure s!"({x} {binOp op} {y})"
  | e@(.ite c a b) => do
    let x ← emit fn scope inLoop c
    let (y, la) ← capture (emit fn scope inLoop a) 1
    let (z, lb) ← capture (emit fn scope inLoop b) 1
    if la.isEmpty && lb.isEmpty then return s!"({x} ? {y} : {z})"
    let t ← temp
    line s!"let {t}: {tsType (typeOf scope inLoop e)};"
    line s!"if ({x}) \{"
    emitLines la
    line s!"  {t} = {y};"
    line "} else {"
    emitLines lb
    line s!"  {t} = {z};"
    line "}"
    return t
  | .let_ n v body => do
    let x ← emit fn scope inLoop v
    let t := typeOf scope inLoop v
    let name ← bind n
    line s!"const {name}: {tsType t} = {x};"
    unless body.mentions n do line s!"void {name};"
    emit fn ((n, name, t) :: scope) inLoop body
  | .step n _ _ v body => do
    let x ← emit fn scope inLoop v
    let t := typeOf scope inLoop v
    let name ← bind n
    line s!"const {name}: {tsType t} = {x};"
    let value := if t == .bool then s!"Number({name})" else name
    modify fun st => { st with traced := true }
    line s!"trace?.push(\{ fn: \"{fn}\", name: \"{n}\", value: {value} });"
    emit fn ((n, name, t) :: scope) inLoop body
  | .lookup t keys => do
    let ks ← keys.mapM (emit fn scope inLoop)
    pure s!"lookup(tables.{t.name}, {", ".intercalate ks.toList})"
  | .index v i => do pure s!"at({← emit fn scope inLoop v}, {← emit fn scope inLoop i})"
  | .len v => do pure s!"{← emit fn scope inLoop v}.length"
  | .call f args => do
    let xs ← args.mapM (emit fn scope inLoop)
    unless inLoop do modify fun st => { st with traced := true }
    let all := #["inp"] ++ (if inLoop then xs else xs.push "trace")
    pure s!"{f.name}({", ".intercalate all.toList})"
  | e@(.loop kind acc init i lo hi body) => do
    let l ← emit fn scope inLoop lo
    let h ← emit fn scope inLoop hi
    let lo' ← temp
    line s!"const {lo'} = {l};"
    let n ← temp
    line s!"const {n} = count({lo'}, {h});"
    let k ← temp
    match kind with
    | .tabulate =>
      let out ← temp
      line s!"const {out}: number[] = [];"
      line s!"for (let {k} = 0; {k} < {n}; {k}++) \{"
      let iv ← bind i
      let (y, ls) ← capture (do
        if body.mentions i then line s!"const {iv} = {lo'} + {k};"
        emit fn ((i, iv, .num) :: scope) true body) 1
      emitLines ls
      line s!"  {out}.push({y});"
      line "}"
      return out
    | _ =>
      let x ← emit fn scope inLoop init
      let ti := typeOf scope inLoop init
      let a ← bind acc
      line s!"let {a}: {tsType ti} = {x};"
      let out ← if kind == .scan then do
          let o ← temp
          line s!"const {o}: number[] = [];"
          pure (some o)
        else pure none
      line s!"for (let {k} = 0; {k} < {n}; {k}++) \{"
      let iv ← bind i
      let (y, ls) ← capture (do
        if body.mentions i then line s!"const {iv} = {lo'} + {k};"
        emit fn ((i, iv, .num) :: (acc, a, ti) :: scope) true body) 1
      emitLines ls
      line s!"  {a} = {y};"
      if let some o := out then line s!"  {o}.push({a});"
      line "}"
      let _ := e
      return out.getD a

/-- Whether an expression reads an input or calls a function (which takes the inputs). -/
partial def usesInputs : Expr → Bool
  | .input _ | .call .. => true
  | .un _ a | .len a => usesInputs a
  | .bin _ a b | .index a b => usesInputs a || usesInputs b
  | .ite c a b => usesInputs c || usesInputs a || usesInputs b
  | .let_ _ v b | .step _ _ _ v b => usesInputs v || usesInputs b
  | .lookup _ ks => ks.any usesInputs
  | .loop _ _ init _ lo hi body => usesInputs init || usesInputs lo || usesInputs hi || usesInputs body
  | _ => false

/-- A function as TypeScript. -/
def function (f : Fn) : String :=
  let st : GenState := { used := reserved }
  let ((params, result), st) := (do
      let ps ← f.params.mapM fun (p, t) => do return (p, ← bind p, t)
      let scope : Scope := ps.toList.reverse
      let r ← emit f.name scope false f.body
      for (p, n, _) in ps do
        unless f.body.mentions p do line s!"void {n};"
      unless (← get).traced do line "void trace;"
      unless usesInputs f.body do line "void inp;"
      return (ps, r) : GenM _).run st
  let sig := ", ".intercalate (params.toList.map fun (_, n, t) => s!"{n}: {tsType t}")
  let doc := if f.doc.isEmpty then "" else
    "/**\n" ++ String.join ((f.doc.splitOn "\n").map fun l =>
      if l.trimAscii.isEmpty then " *\n" else s!" * {l.trimAscii}\n") ++ " */\n"
  let sep := if sig.isEmpty then "" else ", "
  s!"{doc}export function {f.name}(inp: Inputs, {sig}{sep}trace?: TraceStep[]): {tsType f.ret} \{\n" ++
    String.join (st.lines.toList.map (· ++ "\n")) ++ s!"  return {result};\n}\n"

/-- The operations whose semantics must match the Lean evaluator's (`Polity.Lang.Core`). -/
def prelude : String := "/** A step of a computation, as recorded: the function, the step and its value. */
export interface TraceStep {
  fn: string;
  name: string;
  value: number;
}

export interface Table {
  start: number;
  rows: number;
  colStart: number;
  cols: number;
  values: number[];
}

/** The smaller of two numbers: `a` if `a <= b`, else `b`, as `fmin` in Lean. */
export const min = (a: number, b: number): number => (a <= b ? a : b);
/** The larger of two numbers: `a` if `a >= b`, else `b`, as `fmax` in Lean. */
export const max = (a: number, b: number): number => (a >= b ? a : b);
/** Rounding half away from zero, as `Float.round` in Lean. */
export const round = (x: number): number => (x < 0 ? -Math.round(-x) : Math.round(x));
/** An index into `n` elements: `floor(k) - start`, held within `0 … n - 1`, as `clampIndex`. */
export function index(k: number, start: number, n: number): number {
  const i = Math.floor(k) - start;
  if (n === 0 || !(i > 0)) return 0;
  return i >= n - 1 ? n - 1 : i;
}
/** The number of steps of a loop from `lo` while below `hi`, as `loopCount`. */
export function count(lo: number, hi: number): number {
  const n = Math.ceil(hi - lo);
  return !(n > 0) ? 0 : n > 1e6 ? 1e6 : n;
}
/** The element `k` of a vector, the index held within it; `NaN` for an empty vector. */
export const at = (v: number[], k: number): number => (v.length === 0 ? NaN : v[index(k, 0, v.length)]);
/** The value of a table at one or two keys, as `Table.at`. */
export function lookup(t: Table, k: number, l: number = 0): number {
  const r = index(k, t.start, t.rows);
  const c = t.cols > 1 ? index(l, t.colStart, t.cols) : 0;
  return t.values[r * t.cols + c] ?? NaN;
}
"

def jsonString (s : String) : String := (toJson s).compress

/-- The values of a table as a literal, ten to a line. -/
def valuesLiteral (vs : Array Float) : String :=
  let chunks := (List.range ((vs.size + 9) / 10)).map fun k =>
    "      " ++ ", ".intercalate ((vs.extract (10 * k) (10 * k + 10)).toList.map shortest) ++ ","
  "[\n" ++ "\n".intercalate chunks ++ "\n    ]"

/-- The inputs the functions read that the module does not declare. -/
def undeclaredInputs (m : Module) : Array String :=
  let used := (closureOf m.entries).foldl (fun acc f => f.body.inputs acc) #[]
  (used.filter fun i => !m.inputs.any (·.name == i.name)).map (·.name)

/-- The parameters and tables the functions read, each once. -/
def readsOf (fs : Array Fn) : Array Param × Array Table :=
  fs.foldl (fun acc f => f.body.reads acc) (#[], #[])

end TypeScript

open TypeScript in
/-- The module as a TypeScript file. -/
def Module.typeScript (m : Module) : String := Id.run do
  let fns := closureOf m.entries
  -- Two functions of one name would be one in TypeScript.
  let (params, tables) := readsOf fns
  let header := s!"// {m.title}\n// Generated by `lake exe polity gen-ts` from {m.origin}. Do not edit.\n\n"
  let paramLines := params.toList.map fun p => s!"  {p.name}: {shortest p.value},"
  let paramsBlock := "/** The parameters of the model, each cited in `paramInfo`. */\n" ++
    "export const params = {\n" ++ "\n".intercalate paramLines ++ "\n} as const;\n"
  let paramInfo := "export const paramInfo = [\n" ++ String.join (params.toList.map fun p =>
    s!"  \{ name: {jsonString p.name}, value: {shortest p.value}, unit: {jsonString p.unit}, " ++
    s!"description: {jsonString p.description}, source: {jsonString p.source.label}, " ++
    s!"url: {jsonString p.source.url} },\n") ++ "];\n"
  let tableLines := tables.toList.map fun t =>
    s!"  {t.name}: \{\n    start: {t.start},\n    rows: {t.rows},\n    colStart: {t.colStart},\n" ++
    s!"    cols: {t.cols},\n    values: {valuesLiteral t.values},\n  },"
  let tablesBlock := "/** The tables of the model, each cited in `tableInfo`. */\n" ++
    "export const tables: Record<string, Table> = {\n" ++ "\n".intercalate tableLines ++ "\n};\n"
  let tableInfo := "export const tableInfo = [\n" ++ String.join (tables.toList.map fun t =>
    s!"  \{ name: {jsonString t.name}, keys: {(toJson t.keys).compress}, " ++
    s!"description: {jsonString t.description}, source: {jsonString t.source.label}, " ++
    s!"url: {jsonString t.source.url} },\n") ++ "];\n"
  let inputsBlock := "/** The inputs of the model, as the website's controls set them. */\n" ++
    "export interface Inputs {\n" ++ String.join (m.inputs.toList.map fun i =>
      s!"  /** {i.label}{if i.unit.isEmpty then "" else s!" ({i.unit})"} */\n  {i.name}: {tsType i.ty};\n") ++ "}\n"
  let defaultValue (i : Input) : String :=
    if i.ty == .bool then toString (i.default != 0) else shortest i.default
  let defaults := "export const defaultInputs: Inputs = {\n" ++ String.join (m.inputs.toList.map
    fun i => s!"  {i.name}: {defaultValue i},\n") ++ "};\n"
  let options (i : Input) : String :=
    "[" ++ ", ".intercalate (i.options.toList.map fun (v, l) =>
      s!"\{ value: {shortest v}, label: {jsonString l} }") ++ "]"
  let inputInfo := "export const inputInfo = [\n" ++ String.join (m.inputs.toList.map fun i =>
    s!"  \{ name: {jsonString i.name}, type: {jsonString (toString i.ty)}, label: {jsonString i.label}, " ++
    s!"description: {jsonString i.description}, unit: {jsonString i.unit}, min: {shortest i.min}, " ++
    s!"max: {shortest i.max}, step: {shortest i.step}, options: {options i} },\n") ++
    "] as const;\n"
  let functions := "\n".intercalate (fns.toList.map function)
  let stepInfo := "/** Every step of every function, in order, with its formula. */\n" ++
    "export const stepInfo = [\n" ++ String.join (fns.toList.flatMap fun f =>
      f.body.steps.toList.map fun s =>
        s!"  \{ fn: {jsonString f.name}, name: {jsonString s.name}, " ++
        s!"description: {jsonString s.description}, unit: {jsonString s.unit}, " ++
        s!"formula: {jsonString s.expr.formula} },\n") ++ "];\n"
  let fnInfo := "/** Every function, with its parameters and where it is defined. */\n" ++
    "export const functionInfo = [\n" ++ String.join (fns.toList.map fun f =>
      s!"  \{ name: {jsonString f.name}, params: {(toJson (f.params.map (·.1))).compress}, " ++
      s!"doc: {jsonString f.doc}, source: {jsonString f.source} },\n") ++ "];\n"
  return header ++ prelude ++ "\n" ++ inputsBlock ++ "\n" ++ defaults ++ "\n" ++ inputInfo ++
    "\n" ++ paramsBlock ++ "\n" ++ paramInfo ++ "\n" ++ tablesBlock ++
    "\n" ++ tableInfo ++ "\n" ++ functions ++ "\n" ++ stepInfo ++ "\n" ++ fnInfo

end Polity.Lang
