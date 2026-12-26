# The model language

polity's website is static: it reads JSON that `polity build-site` writes, and runs no server. An
analysis that lets the reader change its inputs, such as the
[pension calculator](../Polity/Analyses/PensionCalculator.lean), must therefore compute in the
browser. So that the browser and the analysis text compute the same thing, the model is written
once, in a small typed language embedded in Lean, and

* **evaluated in Lean** (`Polity.Lang.Fn.eval`, and `Fn.calc` inside a `Calc`), for the numbers of
  the text, the tests and the golden cases; each named step becomes a step of the number's trace,
  each parameter and table read a citation;
* **translated to TypeScript** (`Polity.Lang.Module.typeScript`), which `lake exe polity gen-ts`
  writes to `frontend/src/models/<scheme>.gen.ts`, with the parameters and tables as constants
  and the description of every input, step, parameter and table. Nothing in it is written by
  hand; the website's components only set inputs and call the generated functions.

The code is in `Polity/Models/Lang/`: `Core.lean` (syntax tree, checker, evaluator),
`Syntax.lean` (the `model_fn` command), `Pretty.lean` (formulas), `Number.lean` (exact number
literals), `TypeScript.lean` (the generator) and `Calc.lean` (traces).

## Declaring a function

```lean
/-- The Rentenzugangsfaktor. -/
model_fn accessFactor : num :=
  step normal "Regelaltersgrenze" "months" := normalAge[birthYear]
  step early "Months drawn early" "months" := max(0, normal - startAge)
  1 - earlyDeduction * early

model_fn presentValue (flows : vec) (rate : num) (base : num) : num :=
  sum a in [0 : len(flows)] => flows[a] / (1 + rate) ^ (a + 0.5 - base)
```

`model_fn` defines a Lean constant of type `Polity.Lang.Fn` and **type-checks it when it is
declared**: an unbound variable, a wrong argument, `if` on a number, a step inside a loop are
errors at compile time.

## Types and values

| Type   | Lean       | TypeScript | |
|--------|------------|------------|---|
| `num`  | `Float`    | `number`   | IEEE 754 double precision on both sides |
| `bool` | `Bool`     | `boolean`  | |
| `vec`  | `Array Float` | `number[]` | made by `scan` and `tabulate`, passed to functions, indexed |

There are no records, no recursion, no strings and no higher-order functions: every program
terminates and translates to plain TypeScript. A model's **inputs** (`Input`) are a fixed record
every function can read by name; the generator writes them as an `Inputs` interface, with
defaults, ranges, units and choices from which the website draws its controls.

## Constructs

| Construct | Meaning |
|---|---|
| `1`, `0.003`, `true`, `false` | literals |
| `x` | a parameter of the function, or a name bound by `let`, `step` or a loop |
| `p` (a Lean constant) | a cited `Param` (a number with its source) or an `Input` |
| `T[k]`, `T[k, l]` | a `Table` looked up by one or two integer keys |
| `v[i]`, `len(v)` | the element of a vector, its length |
| `f(a, b)` | a call of another `model_fn` |
| `+ - * / ^`, unary `-` | arithmetic; `^` is `pow` |
| `< <= > >= == !=` | comparisons (`==` and `!=` also on booleans) |
| `&& \|\| !` | logic, `&&` and `\|\|` short-circuit |
| `min(a, b)`, `max(a, b)`, `floor(a)`, `round(a)`, `abs(a)`, `pow(a, b)` | built-ins |
| `if c then a else b` | only the branch taken is evaluated |
| `let x := e` *newline* `body` | a local |
| `step x "what" "unit" := e` *newline* `body` | a local whose value is recorded in the trace |
| `sum i in [lo : hi] => e` | the sum over `i = lo, lo + 1, …` while `i < hi` |
| `fold acc := init for i in [lo : hi] => e` | the accumulator after the last step |
| `scan acc := init for i in [lo : hi] => e` | the vector of the accumulator after each step |
| `tabulate i in [lo : hi] => e` | the vector of `e` for each `i` |

Precedence follows Lean: `^` (right-associative) above `* /` above `+ -` above comparisons above
`&&` above `||`; `let`, `step`, `if` and the loops extend as far to the right as they can.

## Semantics shared by both sides

The generated file begins with a prelude that gives each operation the meaning the Lean evaluator
gives it; the two are written to agree bit for bit:

* **Floating point.** Both compute with IEEE doubles and the same operations in the same order
  (the generator keeps the tree's order and parenthesises every operation). Literals are written
  as the shortest decimal that reads back as the same double (`Polity.Lang.shortest`), so
  parameters and tables are exact. The one exception is `^`: Lean calls C's `pow`, TypeScript
  `Math.pow`, which may differ in the last binary place; the golden test allows a relative
  difference of 1e-9.
* **`round`** rounds half away from zero (C's `round`): `round(2.5) = 3`, `round(-2.5) = -3`.
  JavaScript's `Math.round` rounds halves up, so the prelude rounds the absolute value.
* **`min(a, b)`** is `a` if `a <= b`, else `b`, and `max` likewise: with a `NaN` the result is the
  other argument's comparison, as in Lean, not `NaN` as in `Math.min`.
* **Indices** into tables and vectors are `floor(key) - start`, held within the table: a key
  below the first row reads the first row, a key beyond the last the last (so the Regelaltersgrenze
  of anyone born after 1964 is that of 1964). An empty vector reads `NaN`.
* **Loops** run `ceil(hi - lo)` times, none if that is not positive or not a number, at most a
  million; the loop variable is `lo + k` for `k = 0, 1, …`.
* **Division by zero** gives `Infinity` or `NaN` on both sides; a function's result may be `NaN`
  (as an internal rate of return that does not exist) and the website shows it as "none".
* **Traces.** A `step` outside loops records `{ fn, name, value }` (a boolean as 1 or 0) when it is
  evaluated; steps inside loops are refused by the checker, and calls from inside a loop record
  nothing. A function called twice records its steps twice; `Fn.calc` and the website keep the
  first.

## Checks

* `Tests.lean` checks that the generated files are what `polity gen-ts` would write now (CI fails
  otherwise, as for `types.gen.ts`), and tests the evaluator and the models on hand-computed cases.
* `polity gen-ts` also writes `<scheme>.golden.json`: inputs with the results Lean computes. The
  vitest test `frontend/src/models/pension.test.ts` checks that the generated TypeScript gives the
  same.

## Adding a scheme

A scheme of the pension calculator is a `Polity.PensionCalc.Scheme`: its inputs and the
functions that give what the calculator shows (gross and net pension, expected years and sums,
present value, internal rates of return, break-even ages, the earliest start). Write the scheme's
rules as `model_fn`s in their own namespace (as `Polity.PensionCalc.Grv`), using the shared ones
of `Polity/Models/PensionCalc/Common.lean` (survival from the life tables, income tax, health
contributions, present values, internal rates of return), add the `Scheme` value to
`PensionCalc.schemes` with the file it is generated to, and add a loader for its id in
`frontend/src/components/PensionCalculator.tsx`. `polity gen-ts` then writes its TypeScript and
golden cases, and the tests check both.

## What the language leaves out

A construct that would not translate cleanly is left out rather than hand-written in TypeScript:
records and tuples (a function returns one value; a model with several results has one function
for each, or a vector), recursion (loops are bounded), strings, and functions as values (a
computation generic over schemes is a Lean function that builds `Fn`s).
