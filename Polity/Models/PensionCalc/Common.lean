import Polity.Models.Lang.Syntax
import Polity.Models.PensionCalc.Params

/-!
# What every pension scheme of the calculator shares

The inputs that describe a person, a spouse, the health insurance, the taxes and the assumptions,
and the functions any scheme needs: growth in real terms, survival from the cohort life tables,
income tax, contributions to health and care insurance in retirement, present values and internal
rates of return. A scheme (`Polity.Models.PensionCalc.Grv`, later others) adds its own rules and
the flows by age that these turn into statistics.

The time grid is the person's age in whole years, `a = 0 … 101`; a payment in the year of age `a`
is made, on average, at `a + ½`, and weighted by the probability of being alive then, given that
the person is alive today (the age reached in 2026, or the start of the career if later).
Everything is in euros of 2026, real: wages and pensions are assumed to rise by `indexation` a
year above prices, the tax tariff with prices.
-/

namespace Polity.PensionCalc

open Polity Polity.Lang

/-! ## Inputs -/

def birthYear : Input :=
  { name := "birthYear", label := "Year of birth", default := 1964, min := 1940, max := 2005 }
def female : Input :=
  { name := "female", ty := .bool, label := "Woman", default := 0,
    description := "Chooses the life table: women live longer." }
def earnings : Input :=
  { name := "earnings", label := "Earnings, in multiples of the average", default := 1,
    min := 0.2, max := 2.5, step := 0.05,
    description := "Gross earnings as a multiple of the average earnings of all insured: one \
      earnings point a year at the average, capped at the contribution ceiling (1.95 times the \
      average in 2026)." }
def careerStart : Input :=
  { name := "careerStart", label := "Age at the first contribution", default := 18, min := 15,
    max := 35, unit := "years" }
def contributionYears : Input :=
  { name := "contributionYears", label := "Years of contributions", default := 45, min := 5,
    max := 52, unit := "years",
    description := "Years with contributions, counted from the first. They end at the start of \
      the pension if that comes first. Include periods of raising children and others the \
      Renteninformation counts for the 35 and 45 years." }
def childrenBefore1992 : Input :=
  { name := "childrenBefore1992", label := "Children born before 1992", default := 0, max := 6 }
def childrenSince1992 : Input :=
  { name := "childrenSince1992", label := "Children born in 1992 or later", default := 0, max := 6 }
def childCredit : Input :=
  { name := "childCredit", ty := .bool, label := "Credited with raising them", default := 1,
    description := "The earnings points for raising a child go to one parent, usually the mother." }
def startAge : Input :=
  { name := "startAge", label := "Age the pension starts", default := 804, min := 756, max := 840,
    unit := "months", description := "From 63, the earliest legal age, to 70, by month." }
def married : Input :=
  { name := "married", ty := .bool, label := "Married", default := 0 }
def spouseBirthYear : Input :=
  { name := "spouseBirthYear", label := "Spouse's year of birth", default := 1964, min := 1940,
    max := 2005 }
def spouseFemale : Input :=
  { name := "spouseFemale", ty := .bool, label := "Spouse is a woman", default := 1 }
def spousePension : Input :=
  { name := "spousePension", label := "Spouse's own pension a month", default := 1200, max := 4000,
    step := 50, unit := "€",
    description := "Gross, in euros of 2026. It is taxed with the spouse's income, and reduces a \
      survivor's pension above an allowance." }
def insurance : Input :=
  { name := "insurance", label := "Health insurance in retirement", default := 0, max := 2,
    options := #[(0, "Statutory, compulsory (KVdR)"), (1, "Statutory, voluntary"),
      (2, "Private")] }
def topUp : Input :=
  { name := "topUp", label := "Additional contribution of the fund (Zusatzbeitrag)", default := 2.9,
    max := 5, step := 0.1, unit := "%" }
def privatePremium : Input :=
  { name := "privatePremium", label := "Private premium a month", default := 700, max := 2000,
    step := 10, unit := "€",
    description := "Only the pension insurance's subsidy depends on the pension: the premium is \
      due either way." }
def churchTax : Input :=
  { name := "churchTax", ty := .bool, label := "Church tax", default := 0 }
def churchRate : Input :=
  { name := "churchRate", label := "Church tax rate", default := 9, min := 8, max := 9,
    unit := "%", options := #[(8, "8 % (Baden-Württemberg, Bavaria)"), (9, "9 % (other Länder)")] }
def indexation : Input :=
  { name := "indexation", label := "Real growth of wages and pensions a year", default := 0.5,
    min := -1, max := 2.5, step := 0.1, unit := "%",
    description := "The Rentenwert follows wages; both are assumed to rise this much faster than \
      prices, before and after the start." }
def inflation : Input :=
  { name := "inflation", label := "Inflation a year", default := 2, max := 5, step := 0.1,
    unit := "%", description := "Only the tax-free part of the pension, fixed in euros, depends on it." }
def discount : Input :=
  { name := "discount", label := "Real discount rate a year", default := 2, min := -1, max := 5,
    step := 0.1, unit := "%", description := "For the value today of the expected pensions." }

/-- The inputs in the order the calculator shows them. -/
def inputs : Array Input :=
  #[birthYear, female, earnings, careerStart, contributionYears, childrenBefore1992,
    childrenSince1992, childCredit, startAge, married, spouseBirthYear, spouseFemale,
    spousePension, insurance, topUp, privatePremium, churchTax, churchRate, indexation,
    inflation, discount]

/-- How much wages and pensions have grown, in real terms, from mid-2026 to the middle of the
year of age `a`. -/
model_fn growth (a : num) : num :=
  (1 + indexation / 100) ^ (birthYear + a - baseYear)

/-! ## Survival -/

/-- The probability of dying within the year of age `a`, for a cohort and sex. -/
model_fn deathRate (cohort : num) (isFemale : bool) (a : num) : num :=
  if isFemale then deathFemale[cohort, a] else deathMale[cohort, a]

/-- The probability of being alive at each exact age `0 … 101`, given alive at `fromAge`. -/
model_fn survival (cohort : num) (isFemale : bool) (fromAge : num) : vec :=
  scan alive := 1 for a in [0 : 102] =>
    if a <= fromAge then 1 else alive * (1 - deathRate(cohort, isFemale, a - 1))

/-- The age the statistics are conditional on: the person is alive at it. -/
model_fn conditionAge : num :=
  max(careerStart, baseYear - birthYear)

/-- The person's survival, given alive today. -/
model_fn ownSurvival : vec :=
  survival(birthYear, female, conditionAge())

/-- The spouse's survival, given alive today, by the person's age. -/
model_fn spouseSurvival : vec :=
  let sv := survival(spouseBirthYear, spouseFemale, baseYear - spouseBirthYear)
  tabulate a in [0 : 102] => sv[a + birthYear - spouseBirthYear]

/-- The probability of being alive in the middle of the year of age `a`. -/
model_fn midYear (alive : vec) (a : num) : num :=
  (alive[a] + alive[a + 1]) / 2

/-! ## Tax and health insurance -/

/-- The income tax of 2026 on a taxable income, single (§ 32a EStG), both rounded down to euros. -/
model_fn incomeTax (income : num) : num :=
  let x := floor(income)
  let y := (x - taxFree) / 10000
  let z := (x - zone2End) / 10000
  floor(if x <= taxFree then 0
    else if x <= zone2End then (a2 * y + b2) * y
    else if x <= zone3End then (a3 * z + b3) * z + c3
    else if x <= zone4End then 0.42 * x - c4
    else 0.45 * x - c5)

/-- Income tax, solidarity surcharge and church tax on a taxable income, single or assessed
jointly (splitting: twice the tax on half the income). -/
model_fn taxes (income : num) (joint : bool) : num :=
  let tax := if joint then 2 * incomeTax(income / 2) else incomeTax(income)
  let free := if joint then 2 * soliFree else soliFree
  let soli := if tax <= free then 0 else min(soliRate / 100 * tax, soliPhaseIn / 100 * (tax - free))
  tax + soli + (if churchTax then churchRate / 100 * tax else 0)

/-- The contribution to health and care insurance a pensioner pays on a gross pension a year, or
for a private insurance minus the subsidy (a negative cost). -/
model_fn healthCost (gross : num) : num :=
  let base := min(gross, healthCeiling)
  let care := careRate + (if childrenBefore1992 + childrenSince1992 == 0 then childlessSurcharge else 0)
  if insurance == 2 then -min(base * (healthRate + averageTopUp) / 200, 6 * privatePremium)
  else base * ((healthRate + topUp) / 2 + care) / 100

/-- The spouse's own pension a year in the year of the person's age `a`, gross. -/
model_fn spouseGross (a : num) : num :=
  12 * spousePension * growth(a)

/-- The spouse's taxable income a year from the spouse's own pension. -/
model_fn spouseTaxable (a : num) : num :=
  let gross := spouseGross(a)
  let share := taxableShare[spouseBirthYear + normalAge[spouseBirthYear] / 12] / 100
  max(0, gross * share - pensionAllowance - healthCost(gross))

/-! ## Statistics -/

/-- The value at the condition age of flows by age, discounted at `rate` (a fraction). -/
model_fn presentValue (flows : vec) (rate : num) (base : num) : num :=
  sum a in [0 : len(flows)] => flows[a] / (1 + rate) ^ (a + 0.5 - base)

/-- The internal rate of return, in %, of flows by age: the rate at which their present value is
zero, by bisection between −10 % and 20 %; not a number if there is none in between. -/
model_fn internalRate (flows : vec) (base : num) : num :=
  let lo0 := -0.1
  let width := 0.3
  let low := presentValue(flows, lo0, base) > 0
  let high := presentValue(flows, lo0 + width, base) > 0
  if low == high then 0 / 0
  else 100 * (fold lo := lo0 for k in [0 : 60] =>
    let mid := lo + width / 2 ^ (k + 1)
    if (presentValue(flows, mid, base) > 0) == low then mid else lo)

end Polity.PensionCalc
