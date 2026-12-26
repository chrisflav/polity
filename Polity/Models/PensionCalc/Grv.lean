import Polity.Models.PensionCalc.Common

/-!
# The statutory pension of one person

The model of the calculator, in the model language (`Polity.Lang`): from a person's birth year,
earnings, years of contributions, children, spouse, health insurance and the age the pension
starts, the gross and net pension, and what it is worth in expectation, given the cohort life
tables. Everything is in euros of 2026, real: wages and the Rentenwert are assumed to rise by
`indexation` a year above prices, the tax tariff with prices.

The time grid is the person's age in whole years, `a = 0 … 101`; a payment in the year of age `a`
is made, on average, at `a + ½`, and weighted by the probability of being alive then, given that
the person is alive today (the age reached in 2026, or the start of the career if later).

The functions every scheme gives (`Scheme` in `Polity.Models.PensionCalc`): the contributions by
age, the own and the survivors' benefits by age, gross and net. The statistics (expected sums,
internal rates of return, break-even ages) are computed from these.
-/

namespace Polity.PensionCalc.Grv

open Polity Polity.Lang

/-! ## The rules of the pension -/

/-- The years of contributions made by the start of the pension. -/
model_fn yearsPaid : num :=
  max(0, min(contributionYears, startAge / 12 - careerStart))

/-- The share of the year of age `a` with contributions. -/
model_fn contributionShare (a : num) : num :=
  let stop := min(careerStart + contributionYears, startAge / 12)
  if a < careerStart then 0 else min(1, max(0, stop - a))

/-- The earnings points from contributions: each year the earnings, capped at the ceiling of that
year (from 1.47 to 2.14 times the average since 1957). -/
model_fn workPoints : num :=
  sum a in [0 : 102] => contributionShare(a) * min(earnings, ceilingRatio[birthYear + a])

/-- The contribution of the year of age `a`, the employee's half, in euros of 2026, at the rate
and ceiling of that year. -/
model_fn halfContribution (a : num) : num :=
  let year := birthYear + a
  rateByYear[year] / 200 * min(earnings, ceilingRatio[year]) * averageEarnings * growth(a)
    * contributionShare(a)

/-- The age, in months, the person can draw a pension from: 63 after 35 years, else the
Regelaltersgrenze. -/
model_fn earliestStart : num :=
  let years := max(0, min(contributionYears, earliestAge / 12 - careerStart))
  if years >= 35 then earliestAge else normalAge[birthYear]

/-- Whether the pension can start at `startAge`: from the Regelaltersgrenze, or from 63 after 35
years of contributions. -/
model_fn startAllowed : bool :=
  startAge >= normalAge[birthYear] || (yearsPaid() >= 35 && startAge >= earliestAge)

/-- The Rentenzugangsfaktor: 0.3 % less for each month drawn before the Regelaltersgrenze, unless
45 years entitle to a pension without deductions, and 0.5 % more for each month after it. -/
model_fn accessFactor : num :=
  step normal "Regelaltersgrenze" "months" := normalAge[birthYear]
  step waiting "Years of contributions by the start" "years" := yearsPaid()
  let free := waiting >= 45 && startAge >= longServiceAge[birthYear]
  step early "Months drawn before the Regelaltersgrenze, with deductions" "months" :=
    if free then 0 else max(0, normal - startAge)
  step late "Months drawn after the Regelaltersgrenze" "months" := max(0, startAge - normal)
  step factor "Rentenzugangsfaktor" := 1 - earlyDeduction * early + lateIncrease * late
  factor

/-- The earnings points: from contributions, the earnings capped at the ceiling, and for
raising children. -/
model_fn points : num :=
  step work "Earnings points from contributions" "EP" := workPoints()
  step children "Earnings points for raising children" "EP" :=
    if childCredit then childrenBefore1992 * childPointsBefore1992
      + childrenSince1992 * childPointsSince1992 else 0
  work + children

/-- The gross pension a month at the start, in euros of 2026: points × access factor ×
Rentenwert, the Rentenwert grown to the start. -/
model_fn grossMonthly : num :=
  step ep "Earnings points" "EP" := points()
  step zf "Rentenzugangsfaktor" := accessFactor()
  step value "Rentenwert at the start, in euros of 2026" "€" :=
    pensionValue * growth(startAge / 12 - 0.5)
  step monthly "Gross pension a month at the start" "€" := ep * zf * value
  monthly

/-- The share of the year of age `a` in which the pension is paid. -/
model_fn paidShare (a : num) : num :=
  min(1, max(0, a + 1 - startAge / 12))

/-- The gross pension in the year of age `a`, in euros of 2026, if the person is alive. -/
model_fn grossAt (monthly : num) (a : num) : num :=
  12 * monthly * paidShare(a) * growth(a) / growth(startAge / 12 - 0.5)

/-- The taxable part of the own pension of a year: the pension less the allowance fixed in euros
at the start, worth less each year by inflation. -/
model_fn taxablePart (monthly : num) (gross : num) (a : num) : num :=
  let share := taxableShare[birthYear + startAge / 12] / 100
  let fixed := (1 - share) * 12 * monthly * paidShare(a)
  let years := max(0, a + 0.5 - startAge / 12)
  max(0, gross - fixed / (1 + inflation / 100) ^ years)

/-- The tax the own pension adds in the year of age `a`: with the spouse's income, assessed
jointly, while the spouse is alive, else alone. -/
model_fn ownTax (monthly : num) (gross : num) (a : num) (spouseAlive : num) : num :=
  let own := max(0, taxablePart(monthly, gross, a) - pensionAllowance - healthCost(gross)) - specialAllowance
  let partner := spouseTaxable(a) - specialAllowance
  let alone := taxes(max(0, own), false)
  let together := taxes(max(0, own + partner), true) - taxes(max(0, partner), false)
  if married then spouseAlive * together + (1 - spouseAlive) * alone else alone

/-! ## Benefits and contributions by age -/

/-- The expected own pension by age, gross or net of health insurance and tax. -/
model_fn ownFlows (net : bool) : vec :=
  let monthly := grossMonthly()
  let alive := ownSurvival()
  let spouse := spouseSurvival()
  tabulate a in [0 : 102] =>
    let gross := grossAt(monthly, a)
    let value := if net && gross > 0
      then gross - healthCost(gross) - ownTax(monthly, gross, a, midYear(spouse, a))
      else gross
    midYear(alive, a) * value

/-- The survivor's pension a year for a death in or before the year of age `a`: 55 % of the
pension (25 % for a survivor below 47, for two years), less 40 % of the survivor's income above
the allowance. -/
model_fn survivorPension (monthly : num) (a : num) (share : num) : num :=
  let gross := grossAt(monthly, a) / max(paidShare(a), 0.000001)
  let income := pensionNetShare * spouseGross(a)
  let allowance := 12 * survivorAllowance * pensionValue * growth(a)
  max(0, share * gross - survivorOffset * max(0, income - allowance))

/-- The expected survivor's pension by the deceased's age, gross or net, from deaths after the
start of the pension; in the year of death the full pension for three months. -/
model_fn survivorFlows (net : bool) : vec :=
  let monthly := grossMonthly()
  let alive := ownSurvival()
  let spouse := spouseSurvival()
  let start := floor(startAge / 12)
  tabulate a in [0 : 102] =>
    let spouseAge := a + birthYear - spouseBirthYear
    let big := spouseAge >= widowAge
    let share := if big then widowShare else smallWidowShare
    let deadFrom := if big then start else max(start, a - 2)
    let dead := max(0, alive[deadFrom] - midYear(alive, a))
    let dying := max(0, alive[a] - alive[a + 1])
    let pension := survivorPension(monthly, a, share)
    let quarter := deathQuarter / 12 * (grossAt(monthly, a) / max(paidShare(a), 0.000001) - pension)
    let gross := if married && a >= start then
      midYear(spouse, a) * (dead * pension + dying * quarter) else 0
    let partner := spouseTaxable(a)
    let added := taxes(max(0, partner + pension * taxableShare[birthYear + startAge / 12] / 100
      - healthCost(pension)), false) - taxes(max(0, partner), false)
    if net && gross > 0 then gross * (1 - (healthCost(pension) + added) / max(pension, 1)) else gross

/-- The contributions by age, expected: the employee's half or the whole, before or after
the income tax they save (the employee's half is deductible; the employer's would be taxed as
wages if paid out). -/
model_fn contributionFlows (full : bool) (net : bool) : vec :=
  let alive := ownSurvival()
  tabulate a in [0 : 102] =>
    let share := contributionShare(a)
    let wage := earnings * averageEarnings * growth(a)
    let half := halfContribution(a) / max(share, 0.000001)
    let others := min(wage, healthCeiling * growth(a)) * ((healthRate + topUp) / 2 + careRate) / 100
    let income := max(0, wage - workAllowance - specialAllowance - half - others)
    let saved := taxes(income + half, false) - taxes(income, false)
    let wageTax := taxes(income + 2 * half, false) - taxes(income + half, false)
    let paid := if full then (if net then 2 * half - saved - wageTax else 2 * half)
      else (if net then half - saved else half)
    if share > 0 then midYear(alive, a) * share * paid else 0

/-! ## Statistics -/

/-- Benefits less contributions, by age. -/
model_fn netFlows (net : bool) (full : bool) : vec :=
  let own := ownFlows(net)
  let surv := survivorFlows(net)
  let paid := contributionFlows(full, net)
  tabulate a in [0 : 102] => own[a] + surv[a] - paid[a]

/-- The expected pensions of the person and the survivor, by age. -/
model_fn benefitFlows (net : bool) : vec :=
  let own := ownFlows(net)
  let surv := survivorFlows(net)
  tabulate a in [0 : 102] => own[a] + surv[a]

/-- The first age by which the pensions received, summed in euros of 2026, reach the
contributions paid, for a person who lives that long; not a number if never by 101. -/
model_fn breakEven (full : bool) : num :=
  let monthly := grossMonthly()
  let times := if full then 2 else 1
  let balance := scan acc := 0 for a in [0 : 102] =>
    acc + grossAt(monthly, a) - times * halfContribution(a)
  fold found := 0 / 0 for a in [0 : 102] =>
    if found >= 0 then found
    else if balance[a] >= 0 && a >= startAge / 12 then a + 1 else found

/-! ## The numbers the calculator shows -/

/-- The net pension a month in the first full year, after health and care insurance and the tax
it adds (jointly assessed if married). -/
model_fn netMonthly : num :=
  step gross "Gross pension a month at the start" "€" := grossMonthly()
  let a := floor(startAge / 12) + 1
  let annual := grossAt(gross, a) / growth(a) * growth(startAge / 12 - 0.5)
  step health "Health and care insurance a month" "€" := healthCost(annual) / 12
  step tax "Income tax, surcharge and church tax the pension adds, a month" "€" :=
    ownTax(gross, annual, a, if married then 1 else 0) / 12
  gross - health - tax

/-- The expected years of drawing the own pension, given alive today. -/
model_fn expectedYears : num :=
  let alive := ownSurvival()
  sum a in [0 : 102] => midYear(alive, a) * paidShare(a)

/-- The expected sum of all pensions, own and survivor's, gross, in euros of 2026, undiscounted. -/
model_fn expectedLifetime : num :=
  let flows := benefitFlows(false)
  step total "Expected pensions, own and survivor's, gross, undiscounted" "€" :=
    sum a in [0 : len(flows)] => flows[a]
  total

/-- The expected sum of all pensions, net of health insurance and tax. -/
model_fn expectedLifetimeNet : num :=
  let flows := benefitFlows(true)
  sum a in [0 : len(flows)] => flows[a]

/-- The value today of the expected pensions, gross, at the real discount rate. -/
model_fn pensionWealth : num :=
  step rate "Real discount rate" "%" := discount
  presentValue(benefitFlows(false), rate / 100, conditionAge())

/-- The internal rate of return on the employee's half of the contributions, gross. -/
model_fn returnEmployee : num :=
  step irr "Internal rate of return on the employee's contributions, gross" "%" :=
    internalRate(netFlows(false, false), conditionAge())
  irr

/-- The internal rate of return on the whole contribution, gross. -/
model_fn returnFull : num :=
  step irr "Internal rate of return on the whole contribution, gross" "%" :=
    internalRate(netFlows(false, true), conditionAge())
  irr

/-- The internal rate of return on the employee's half after tax: net pensions against the
contributions less the tax they save. -/
model_fn returnEmployeeNet : num :=
  step irr "Internal rate of return on the employee's contributions, after tax and health insurance" "%" :=
    internalRate(netFlows(true, false), conditionAge())
  irr

/-- The internal rate of return on the whole contribution after tax. -/
model_fn returnFullNet : num :=
  step irr "Internal rate of return on the whole contribution, after tax and health insurance" "%" :=
    internalRate(netFlows(true, true), conditionAge())
  irr

/-- The age by which the gross pensions received reach the employee's contributions. -/
model_fn breakEvenEmployee : num := breakEven(false)

/-- The age by which the gross pensions received reach the whole contributions. -/
model_fn breakEvenFull : num := breakEven(true)

end Polity.PensionCalc.Grv
