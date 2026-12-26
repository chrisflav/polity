import Polity.Doc.Genre
import Polity.Models.Catalog

/-!
# The statutory pension by the age it starts

The analysis of the pension calculator: the calculator itself, as a figure the website runs with
the TypeScript generated from the model, and a worked example computed in Lean from the same
model. Every number is the model evaluated on stated inputs (`Polity.Lang.Fn.calc`), so that its
trace lists the steps, rules and tables it used.
-/

namespace Polity.Analyses.PensionCalculator

open Polity Polity.Lang Polity.PensionCalc

/-- The ages the worked exampleInputs starts the pension at, in months: 63, 65, 67 and 70. -/
def exampleStarts : Array Float := #[756, 780, 804, 840]

/-- The ages of the figures: every quarter from 63 to 70, in months. -/
def curveStarts : Array Float := (List.range 29).toArray.map fun k => 756 + 3 * k.toFloat

/-- The example with the start and some inputs changed. -/
def exampleInputs (start : Float) (changes : List (String × Float) := []) : Inputs :=
  inputsWith grv (("startAge", start) :: changes)

/-- A woman of the example. -/
def woman : List (String × Float) := [("female", 1)]

/-- The example, married to a woman three years younger with a pension of her own. -/
def couple : List (String × Float) :=
  [("married", 1), ("spouseBirthYear", 1967), ("spouseFemale", 1), ("spousePension", 900)]

/-- An age in months as words: `63`, `63 and 3 months`. -/
def ageText (months : Float) : String :=
  let y := (months / 12).floor
  let m := months - 12 * y
  if m == 0 then formatNumber y 0 else s!"{formatNumber y 0} and {formatNumber m 0} months"

def modelStep (what : String) : Calc Unit :=
  Calc.uses Models.pensionCalculator s!"Evaluated the pension calculator's model: {what}."

/-- The value of a function of the model on the example with a start and changes. -/
def evalAt (f : Fn) (start : Float) (changes : List (String × Float) := []) : Calc Float := do
  modelStep s!"{f.name}, starting at {ageText start}"
  f.calcNum (exampleInputs start changes)

/-- A quantity of the model on the example. -/
def quantity (f : Fn) (start : Float) (changes : List (String × Float) := [])
    (decimals : Nat := 0) (unit : String := " €") : Calc Quantity := do
  return { value := ← evalAt f start changes, decimals, unit }

/-- A quantity in euros, rounded to hundreds. -/
def hundreds (f : Fn) (start : Float) (changes : List (String × Float) := []) : Calc Quantity := do
  let v ← evalAt f start changes
  return { value := (v / 100).round * 100, decimals := 0, unit := " €" }

/-- A parameter of the model, cited. -/
def param (p : Param) (decimals : Nat) (unit : String) (scale : Float := 1) : Calc Quantity := do
  Calc.cite ⟨s!"{p.description}: {p.source.label}", p.source.url⟩
  return { value := p.value * scale, decimals, unit }

/-- A year as written: `1964`. -/
def yearText (y : Float) : String := toString y.toUInt64

/-- A result that is a text. -/
def textQ (text : String) : Quantity := { value := 0, text }

/-! ## The example -/

/-- The example in words, from its inputs. -/
def exampleText : Calc Quantity := do
  let d (i : Input) := formatNumber i.default 0
  Calc.step "Described the example from the defaults of the calculator's inputs."
  return textQ s!"born in {yearText birthYear.default}, single, who paid contributions from {d careerStart} for \
    {d contributionYears} years on the average earnings of all insured, and so has \
    {d contributionYears} earnings points"

def regularAge : Calc Quantity := do
  Calc.cite ⟨s!"{normalAge.description}: {normalAge.source.label}", normalAge.source.url⟩
  Calc.step s!"Looked up the Regelaltersgrenze of the birth year {formatNumber birthYear.default 0}."
  return textQ (ageText (normalAge.at #[birthYear.default]))

def longServiceAgeQ : Calc Quantity := do
  Calc.cite ⟨s!"{longServiceAge.description}: {longServiceAge.source.label}", longServiceAge.source.url⟩
  Calc.step s!"Looked up the age without deductions after 45 years for the birth year \
    {formatNumber birthYear.default 0}."
  return textQ (ageText (longServiceAge.at #[birthYear.default]))

def earliestAgeQ : Calc Quantity := do
  Calc.cite ⟨s!"{earliestAge.description}: {earliestAge.source.label}", earliestAge.source.url⟩
  return textQ (ageText earliestAge.value)

def latestAgeQ : Calc Quantity := do
  Calc.step "The calculator lets the pension start up to this age."
  return textQ (ageText startAge.max)

def pensionValueQ : Calc Quantity := param pensionValue 2 " €"
def earlyDeductionQ : Calc Quantity := param earlyDeduction 1 "%" 100
def lateIncreaseQ : Calc Quantity := param lateIncrease 1 "%" 100
def contributionRateQ : Calc Quantity := param contributionRate 1 "%"
def employeeRateQ : Calc Quantity := param contributionRate 1 "%" 0.5
def widowShareQ : Calc Quantity := param widowShare 0 "%" 100
def offsetQ : Calc Quantity := param survivorOffset 0 "%" 100
def childPointsQ : Calc Quantity := param childPointsSince1992 0 ""
def careRateQ : Calc Quantity := param careRate 1 "%"
def childlessQ : Calc Quantity := param childlessSurcharge 1 "%"

/-- The pensioner's share of the health contribution at the average additional contribution. -/
def healthShareQ : Calc Quantity := do
  Calc.cite ⟨s!"{healthRate.description}: {healthRate.source.label}", healthRate.source.url⟩
  Calc.cite ⟨s!"{averageTopUp.description}: {averageTopUp.source.label}", averageTopUp.source.url⟩
  Calc.step "Half the general rate plus half the average additional contribution."
    (some "(14.6 % + 2.9 %) ÷ 2")
  return { value := (healthRate.value + averageTopUp.value) / 2, decimals := 2, unit := "%" }

/-- The taxable share for a pension starting in the year the example reaches the
Regelaltersgrenze. -/
def taxableShareQ : Calc Quantity := do
  let year := birthYear.default + normalAge.at #[birthYear.default] / 12
  Calc.cite ⟨s!"{taxableShare.description}: {taxableShare.source.label}", taxableShare.source.url⟩
  Calc.step s!"Looked up the taxable share of a pension starting in {formatNumber year 0}."
  return { value := taxableShare.at #[year], decimals := 1, unit := "%" }

def startYearQ : Calc Quantity := do
  Calc.step "The birth year plus the Regelaltersgrenze."
  return textQ (yearText (birthYear.default + normalAge.at #[birthYear.default] / 12))

/-! ## Numbers of the example -/

def gross63 : Calc Quantity := quantity Grv.grossMonthly 756
def gross65 : Calc Quantity := quantity Grv.grossMonthly 780
def gross67 : Calc Quantity := quantity Grv.grossMonthly 804
def gross70 : Calc Quantity := quantity Grv.grossMonthly 840
def net63 : Calc Quantity := quantity Grv.netMonthly 756
def net67 : Calc Quantity := quantity Grv.netMonthly 804
def factor63 : Calc Quantity := quantity Grv.accessFactor 756 [] 3 ""
def factor70 : Calc Quantity := quantity Grv.accessFactor 840 [] 2 ""
def years67 : Calc Quantity := quantity Grv.expectedYears 804 [] 1 " years"
def years70 : Calc Quantity := quantity Grv.expectedYears 840 [] 1 " years"
def lifetime65 : Calc Quantity := hundreds Grv.expectedLifetime 780
def lifetime67 : Calc Quantity := hundreds Grv.expectedLifetime 804
def lifetime70 : Calc Quantity := hundreds Grv.expectedLifetime 840
def lifetimeNet67 : Calc Quantity := hundreds Grv.expectedLifetimeNet 804
def wealth67 : Calc Quantity := hundreds Grv.pensionWealth 804
def returnEmployee67 : Calc Quantity := quantity Grv.returnEmployee 804 [] 1 "%"
def returnEmployeeNet67 : Calc Quantity := quantity Grv.returnEmployeeNet 804 [] 1 "%"
def returnFull67 : Calc Quantity := quantity Grv.returnFull 804 [] 1 "%"
def returnFullNet67 : Calc Quantity := quantity Grv.returnFullNet 804 [] 1 "%"
def breakEven67 : Calc Quantity := quantity Grv.breakEvenEmployee 804 [] 0 ""
def breakEvenFull67 : Calc Quantity := quantity Grv.breakEvenFull 804 [] 0 ""
def returnWoman67 : Calc Quantity := quantity Grv.returnEmployee 804 woman 1 "%"
def returnFullWoman67 : Calc Quantity := quantity Grv.returnFull 804 woman 1 "%"
def years67Woman : Calc Quantity := quantity Grv.expectedYears 804 woman 1 " years"
def lifetimeCouple67 : Calc Quantity := hundreds Grv.expectedLifetime 804 couple
def returnCouple67 : Calc Quantity := quantity Grv.returnEmployee 804 couple 1 "%"
def returnFullSlow : Calc Quantity := quantity Grv.returnFull 804 [("indexation", 0)] 1 "%"
def returnFullFast : Calc Quantity := quantity Grv.returnFull 804 [("indexation", 1.5)] 1 "%"
def indexationQ : Calc Quantity := do
  Calc.step "The calculator's default assumption."
  return { value := indexation.default, decimals := 1, unit := "%" }
def discountQ : Calc Quantity := do
  Calc.step "The calculator's default assumption."
  return { value := discount.default, decimals := 0, unit := "%" }

/-- The start, among every quarter from 63 to 70, at which a function of the example is highest. -/
def bestStart (f : Fn) (changes : List (String × Float) := []) : Calc Float := do
  modelStep s!"{f.name} for every quarter of a year from 63 to 70, and took the highest"
  let vals := curveStarts.map fun m => (m, (f.eval (exampleInputs m changes)).1.toFloat)
  let best := vals.foldl (init := (0, -1e300)) fun acc (m, v) => if v > acc.2 then (m, v) else acc
  return best.1

def bestLifetimeStart : Calc Quantity := do
  return textQ (ageText (← bestStart Grv.expectedLifetime))

def bestReturnStartWoman : Calc Quantity := do
  return textQ (ageText (← bestStart Grv.returnEmployee woman))

/-! ## Figures -/

/-- The cells of a row of the example's table. -/
def exampleRow (start : Float) : Calc (Array Cell) := do
  let i := exampleInputs start
  let v (f : Fn) := (f.eval i).1.toFloat
  let cell (x : Float) (d : Nat) : Cell := { text := formatNumber x d, value := some x }
  return #[{ text := ageText start }, cell (v Grv.grossMonthly) 0, cell (v Grv.netMonthly) 0,
    cell (v Grv.expectedYears) 1, cell (v Grv.expectedLifetime) 0, cell (v Grv.pensionWealth) 0,
    cell (v Grv.returnEmployee) 2, cell (v Grv.returnEmployeeNet) 2, cell (v Grv.returnFull) 2,
    cell (v Grv.returnFullNet) 2]

def exampleColumns : Array String :=
  #["Start", "Gross a month, €", "Net a month, €", "Expected years", "Expected pensions, €",
    "Value today, €", "Return, employee's half, %", "after tax, %", "Return, whole contribution, %",
    "after tax, %"]

/-- The calculator, run by the website; its table is the worked example, computed in Lean. -/
def calculator : Calc Figure := do
  modelStep "every number of the example at the starts of the table"
  let _ ← Grv.grossMonthly.calc (exampleInputs 804)
  let rows ← exampleStarts.mapM exampleRow
  return { title := "The pension calculator", kind := .custom, component := "pensionCalculator",
           payload := Lean.Json.mkObj [("scheme", Lean.Json.str grv.id)], columns := exampleColumns,
           cells := rows }

/-- The example's numbers at four starts, as a table. -/
def exampleTable : Calc Figure := do
  modelStep "every number of the example at 63, 65, 67 and 70"
  let _ ← Grv.returnFullNet.calc (exampleInputs 804)
  return { title := "The example at four starts", kind := .table, columns := exampleColumns,
           cells := ← exampleStarts.mapM exampleRow }

/-- A line of a function of the example by start age. -/
def curve (f : Fn) (id name color : String) (changes : List (String × Float) := [])
    (scale : Float := 1) : Line :=
  { id, name, color := some color,
    points := curveStarts.filterMap fun m =>
      let v := (f.eval (exampleInputs m changes)).1.toFloat
      if v.isNaN then none else some { t := m / 12, v := v * scale, period := ageText m } }

def returnsByStart : Calc Figure := do
  modelStep "the internal rates of return of the example for every quarter from 63 to 70"
  let _ ← Grv.returnFullNet.calc (exampleInputs 804)
  return { title := "The return by the age the pension starts", kind := .line, decimals := 2,
           xUnit := "age the pension starts", yUnit := "% a year, real",
           lines := #[curve Grv.returnEmployee "e" "Employee's half, gross" "--cat-1",
             curve Grv.returnEmployeeNet "en" "Employee's half, after tax" "--cat-2",
             curve Grv.returnFull "f" "Whole contribution, gross" "--cat-3",
             curve Grv.returnFullNet "fn" "Whole contribution, after tax" "--cat-4",
             curve Grv.returnEmployee "w" "Employee's half, gross, a woman" "--cat-5" woman] }

def sumsByStart : Calc Figure := do
  modelStep "the expected pensions of the example for every quarter from 63 to 70"
  let _ ← Grv.expectedLifetime.calc (exampleInputs 804)
  Calc.note "Expected pensions are summed in euros of 2026 without discounting; the value today \
    discounts them at the real rate of the calculator's default."
  return { title := "Expected pensions by the age the pension starts", kind := .line, decimals := 0,
           xUnit := "age the pension starts", yUnit := "thousand € of 2026",
           lines := #[curve Grv.expectedLifetime "g" "Expected pensions, gross" "--cat-1" [] 0.001,
             curve Grv.expectedLifetimeNet "n" "Expected pensions, net" "--cat-2" [] 0.001,
             curve Grv.pensionWealth "w" "Value today, gross" "--cat-3" [] 0.001] }

/-- Fail the build if a claim of the text no longer holds on the model. -/
def holds (claim : String) (ok : Bool) : Calc Unit := do
  unless ok do throw s!"the text claims that {claim}, which no longer holds"
  Calc.step s!"Checked that {claim}."

def bestReturnStart : Calc Quantity := do
  let best ← bestStart Grv.returnEmployee
  holds "the return on the employee's half is highest at the earliest age without deductions"
    (best == longServiceAge.at #[birthYear.default])
  holds "the expected pensions are highest at the same start"
    (best == (← bestStart Grv.expectedLifetime))
  return textQ (ageText best)

def afterTaxHigher : Calc Quantity := do
  let gross ← evalAt Grv.returnEmployee 804
  let net ← evalAt Grv.returnEmployeeNet 804
  holds "the return on the employee's half is higher after tax than before" (net > gross)
  return textQ "higher"

def coupleText : Calc Quantity := do
  let v (n : String) := ((couple.lookup n).getD 0)
  Calc.step "Described the couple of the example from its inputs."
  return textQ s!"a woman born in {yearText (v "spouseBirthYear")} with her own pension of \
    {formatNumber (v "spousePension") 0} € a month"

def fastGrowthQ : Calc Quantity := do
  Calc.step "The growth of the alternative assumption."
  return { value := 1.5, decimals := 1, unit := "%" }

def widowAgeQ : Calc Quantity := param widowAge 0 ""

end Polity.Analyses.PensionCalculator

open Polity Polity.Doc Polity.Analyses.PensionCalculator

def Polity.Analyses.PensionCalculator.doc : Verso.Doc.VersoDoc Analysis := #doc (Analysis) "The statutory pension by the age it starts" =>
%%%
slug := "pension-calculator"
date := "2026-12-26"
summary := "What the statutory pension pays, gross and net, and what it is worth in expectation, depending on when it starts: a calculator for one person, with a worked example."
tags := #["pensions", "Germany", "calculator"]
buildsOn := #["pensions"]
%%%

This analysis asks, for one person in Germany, how the statutory pension and what it is worth depend on the age at which it starts: what it pays a month, gross and net of health insurance and tax, how much it pays in expectation over the rest of a life, and the return it earns on the contributions. The calculator below answers this for a person the reader describes; the text works through one example, a man {value exampleText}[]. Everything is computed by the {model "pension-calculator"}[model of the statutory pension of one person], under the law as it stands at the end of 2026, in euros of 2026. The analysis {analysis "pensions"}[Pensions across countries] asks what a contribution earns for a whole country; this one asks it for a person.

:::figure calculator
The calculator: the inputs on the left, the results for the chosen start on the right, and below them the return and the expected pensions for every start from the earliest allowed to the latest. The table under the figure gives the worked example of the text.
:::

# How the pension is computed

A pension a month is the number of earnings points times the access factor times the Rentenwert, which is {value pensionValueQ}[] a month from July 2026. A year's contributions on the average earnings of all insured give one earnings point; on more, up to the contribution ceiling, more. Raising a child gives {value childPointsQ}[] points to one parent, for children born before 1992 too from 2027.

The pension can start at the Regelaltersgrenze, which for the example is {value regularAge}[], or from {value earliestAgeQ}[] after 35 years of contributions. Each month before the Regelaltersgrenze lowers the access factor by {value earlyDeductionQ}[], for good; each month after it raises it by {value lateIncreaseQ}[]. After 45 years the deductions fall away from an earlier age, {value longServiceAgeQ}[] for the example. So the example, with 45 years by {value earliestAgeQ}[], has an access factor of {value factor63}[] if the pension starts then, none below one from {value longServiceAgeQ}[], and {value factor70}[] at {value latestAgeQ}[]. Starting at {value earliestAgeQ}[], the pension is {value gross63}[] a month, at {value longServiceAgeQ}[] {value gross65}[], at {value regularAge}[] {value gross67}[] and at {value latestAgeQ}[] {value gross70}[]. These amounts are in euros of 2026, and grow with the Rentenwert until the start: the model assumes wages and pensions rise {value indexationQ}[] a year faster than prices.

If the person dies, a spouse gets {value widowShareQ}[] of the pension (less, and for two years only, if younger than {value widowAgeQ}[]), less {value offsetQ}[] of the spouse's own income above an allowance.

# From gross to net

A pensioner in the statutory health insurance pays half its contribution, {value healthShareQ}[] of the pension at the average additional contribution, and the whole care contribution, {value careRateQ}[] plus {value childlessQ}[] for the childless. The pension insurance pays the other half of the health contribution; for a private insurance it pays a subsidy instead.

Of a pension starting in {value startYearQ}[], the year the example reaches the Regelaltersgrenze, {value taxableShareQ}[] is taxable; the rest is fixed in euros, so that its share falls as the pension rises and as prices rise. The tax is that of 2026: the model assumes the tariff rises with prices. The contributions to the pension are deductible during the working life, and the employer's half is not taxed as wages; the model counts the tax they save when it computes the return after tax. For the example, the net pension is {value net63}[] a month if it starts at {value earliestAgeQ}[] and {value net67}[] at {value regularAge}[].

# What a pension is worth

A pension is paid for as long as one lives, so what it is worth depends on how long that is. The model weights each year's pension by the probability of being alive in it, from the cohort life tables of the Federal Statistical Office for the person's birth year and sex, given that the person is alive today. For the example, a pension from {value regularAge}[] is paid for {value years67}[] in expectation, and from {value latestAgeQ}[] for {value years70}[].

Summed over these years, the example's expected pensions are {value lifetime67}[] gross and {value lifetimeNet67}[] net if the pension starts at {value regularAge}[], in euros of 2026, without discounting. Starting at {value longServiceAgeQ}[], they are {value lifetime65}[]; at {value latestAgeQ}[], {value lifetime70}[]. Of all starts from {value earliestAgeQ}[] to {value latestAgeQ}[], the expected sum is highest at {value bestLifetimeStart}[]. Discounted at {value discountQ}[] a year above prices, the pensions from {value regularAge}[] are worth {value wealth67}[] today.

The return is the rate at which the expected pensions are worth as much as the expected contributions: the internal rate of return, above prices. It depends on what counts as the contribution. The employee pays {value employeeRateQ}[] of the wage; the employer pays as much again, and the total is {value contributionRateQ}[]. Seen from the employee's payslip, only the employee's half is paid. Seen as part of what the job costs the employer, the whole contribution is. The calculator shows both. For the example starting at {value regularAge}[], the return on the employee's half is {value returnEmployee67}[] a year before tax and {value returnEmployeeNet67}[] after; on the whole contribution, {value returnFull67}[] and {value returnFullNet67}[]. After tax the return is {value afterTaxHigher}[], because the contributions save tax at the rate of a working life and the pension is taxed at the lower rate of a smaller income, and only partly. A man who lives long enough gets his own half back by {value breakEven67}[] and the whole contribution by {value breakEvenFull67}[], in euros of 2026 and without discounting.

:::figure returnsByStart
The internal rate of return of the example by the age the pension starts, above prices, for the employee's half and for the whole contribution, before and after tax and health insurance; and the return on the employee's half for a woman with the same working life.
:::

The example's return on his half is highest if the pension starts at {value bestReturnStart}[], the earliest age without deductions. Starting earlier costs {value earlyDeductionQ}[] a month for life; starting later gains {value lateIncreaseQ}[] a month, but for a man of this cohort the extra does not make up for the years forgone.

:::figure sumsByStart
The expected pensions of the example, own and a survivor's, by the age the pension starts: summed, gross and net, and their value today, gross.
:::

# Women, spouses and the assumptions

Women live longer: a woman with the example's working life draws a pension from {value regularAge}[] for {value years67Woman}[] in expectation, and her return on the employee's half is {value returnWoman67}[] ({value returnFullWoman67}[] on the whole contribution). Her return is highest at {value bestReturnStartWoman}[]. The life tables are averages of a whole cohort: people with more education and income live longer than the average, others shorter, and the return differs accordingly.

A spouse adds the survivor's pension. Married to {value coupleText}[], the example's expected pensions, his own and hers after his death, are {value lifetimeCouple67}[] from {value regularAge}[], and the return on his half {value returnCouple67}[].

The return on the whole contribution depends on how fast wages and pensions grow, which the model assumes. With no real growth it is {value returnFullSlow}[]; with growth of {value fastGrowthQ}[] a year, {value returnFullFast}[].

:::figure exampleTable
The worked example at four starts: the pension a month at the start, gross and net, in euros of 2026; the expected years of drawing it; the expected sum of pensions, own and a survivor's, undiscounted; its value today; and the internal rates of return.
:::

# What this shows, and what it does not

For the example, a man {value exampleText}[], the pension a month is {value gross63}[] gross if it starts at {value earliestAgeQ}[] and {value gross70}[] at {value latestAgeQ}[]; net of health insurance and tax {value net63}[] and {value net67}[] at {value earliestAgeQ}[] and {value regularAge}[]. His expected pensions are highest if he starts at {value bestLifetimeStart}[], and so is his return ({value bestReturnStart}[]); starting later raises the pension a month but, for a man with the average life expectancy of his cohort, not what he gets in all. His return on his own half of the contributions is about {value returnEmployee67}[] a year above prices, on the whole contribution {value returnFull67}[], against the growth of wages and pensions of {value indexationQ}[] a year the model assumes.

What the calculator does not do is as important:

1. It is not advice for a person. The pension of a person is set by the Deutsche Rentenversicherung from the insurance account; the Renteninformation and the Rentenauskunft are authoritative, and its advice centres answer questions about one's own case. The model's earnings points are a stylised working life, the same multiple of the average every year.
2. Life expectancy is the average of a cohort and sex. Health, education, income and occupation make it differ from person to person, and the return with it. Survivors' pensions assume that the spouses die independently of each other.
3. The model takes the law of 2026 as lasting: the contribution rate, the tax tariff (assumed to rise with prices), the rules of the start and of survivors. Changes already planned are left out, such as the higher surcharge for the childless in the care insurance and the income tax reform proposed for 2027, and so are those not yet foreseen. Wages and pensions are assumed to grow at one steady rate, without the factors that slow the Rentenwert when there are more pensioners per contributor.
4. Left out are pensions for reduced earning capacity, orphans' pensions, survivors' pensions after a death before the start, the Grundrente, remarriage, income other than pensions in taxes and in a voluntary health insurance, and the cap of child-raising points at the contribution ceiling.
5. The return compares expected money in and out. It does not price the insurance the scheme gives, against a long life, disability and the death of a spouse, nor the risk that the law changes.
6. The model is written once and evaluated twice: in Lean for this text and in the browser for the calculator, from TypeScript generated from it. Tests check that both give the same numbers.
