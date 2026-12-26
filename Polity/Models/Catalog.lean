import Polity.Figure
import Polity.Doc.Source
import Polity.Models.Pensions
import Polity.Models.Crises
import Polity.Models.Evaluation
import Polity.Models.Health
import Polity.Models.AiLabour.Doc
import Polity.Data.Catalog
import Polity.Models.PensionCalc

/-!
# The models, documented

Each model of the website has a page made from its entry here: what it does, its formulas, what
it assumes and where its code is. A figure names the models it uses (`Calc.uses`), and the site
build checks that each is listed in `Models.all`.
-/

namespace Polity.Models

/-- Pension spending per old person, against national income per person of working age. -/
def costPerOldPerson : Model where
  id := "cost-per-old-person"
  name := "Pension cost per old person"
  summary := "What a country spends on pensions for each person of 65 and over, as a share of the \
    national income per person of working age."
  description := #[
    "Countries spend very different shares of their GDP on pensions, mostly because they have \
    different numbers of old people. Dividing the share by the number of people of 65 and over \
    per person aged 15 to 64 takes out the age of the population. What is left is the spending \
    on each old person, as a share of the output of each person of working age.",
    "The OECD gives spending as a share of GDP. Multiplying by GDP over gross national income \
    (GNI) of the same year, both in the national currency, turns it into a share of national \
    income. GNI is GDP without the income that leaves the country: the profits of foreign-owned \
    firms, which make Ireland's GDP 40% larger than its national income, and the wages of \
    commuters from abroad, which do the same for Luxembourg. Against GDP, both would look cheaper \
    than they are.",
    "Since both sides are shares of the same country's income in the same year, currencies and \
    price levels cancel."]
  formulas := #[
    "cost = spending (% of GDP) × GDP ÷ GNI ÷ (people 65+ ÷ people 15–64) × 100"]
  assumptions := #[
    "The dependency ratio and GDP are taken from the same year as the spending, or up to two \
    years away if that year is missing.",
    "Private pension spending, where counted, is the OECD's mandatory and voluntary private \
    spending; it is not published for every country.",
    "Spending is gross, before the taxes pensioners pay on their pensions. Where pensions are \
    taxed heavily, part of the spending flows back to the state, and the cost looks higher than \
    it is net.",
    "The cost is a ratio, not money paid to each old person: the spending includes survivors' \
    pensions and pensions paid before 65, and pensions paid to people living abroad, while the \
    count is of the people 65 and over living in the country.",
    "It takes no account of when people retire or of how much the old still work."]
  implementation := "Polity.Pensions.countryPensions"
  source := source% Polity.Pensions.countryPensions

/-- The countries that no other country beats on both cost and outcome. -/
def costFrontier : Model where
  id := "cost-frontier"
  name := "Frontier of cost and outcome"
  summary := "The countries that no other country beats on both cost and outcome: along it, a \
    better outcome costs more."
  description := #[
    "A country is beaten if another costs as little or less and has an outcome as good or better, \
    and is strictly better on one of the two. The countries no one beats form the frontier, also \
    called the Pareto frontier after the economist Vilfredo Pareto.",
    "A country off the frontier could, on these two measures alone, have the same outcome for \
    less money, or a better one for the same. The frontier says nothing about why: other measures \
    left out of the picture may explain the gap."]
  formulas := #[
    "a beats b ⇔ cost(a) ≤ cost(b) ∧ outcome(a) ≥ outcome(b) ∧ \
      (cost(a) < cost(b) ∨ outcome(a) > outcome(b))",
    "frontier = { b | no a beats b }, ordered by cost"]
  assumptions := #["Lower cost is better and a higher outcome is better."]
  implementation := "Polity.Pensions.frontier"
  source := source% Polity.Pensions.frontier

/-- The contribution rate a pension needs, by the return contributions earn. -/
def lifeCycle : Model where
  id := "life-cycle"
  name := "Contribution over a working life"
  summary := "The share of every wage a worker must pay in for a given pension, at a given return \
    above inflation."
  description := #[
    "A worker pays the same share of the wage every year of work. Wages rise by a fixed rate \
    above inflation. Each year's contribution earns a fixed real return until retirement. The \
    pension is a fixed share of the last wage and rises with wages every year of retirement; \
    what is left of the savings keeps earning the same return.",
    "The contribution rate is the one at which the savings at retirement pay for the pensions \
    exactly. A pension paid from current wages earns, in this sense, the growth of total wages \
    (Samuelson 1958, Aaron 1966); a saved and invested one earns what markets pay."]
  formulas := #[
    "C(r) = Σₖ₌₀ⁿ⁻¹ gᵏ (1 + r)ⁿ⁻¹⁻ᵏ ÷ gⁿ⁻¹, the savings at retirement per unit of the last wage",
    "P(r) = Σⱼ₌₀ᵐ⁻¹ gʲ⁺¹ ÷ (1 + r)ʲ, the pensions' value at retirement per unit of the last wage",
    "contribution rate = replacement × P(r) ÷ C(r)"]
  assumptions := #[
    "The working life, the retirement and the growth of wages are the same for everyone and fixed.",
    "Returns are steady and certain: no year of losses, no fees, no taxes, no cost of turning \
    savings into a pension for life. A market return carries risk that the growth of total \
    wages does not carry in the same way, so the two rates are what each return would buy if \
    it were earned for certain.",
    "Moving from one system to the other makes one generation pay twice, for its parents' \
    pensions and for its own; the model leaves that out.",
    "Every parameter is assumed, not measured. The analysis shows the result also for 25 years \
    of retirement."]
  parameters := #[("Working years", "45, assumed: work from 20 to 65"),
    ("Years of retirement", "20, assumed: about the life expectancy at 65"),
    ("Real growth of wages", "1% a year, assumed"),
    ("Pension", "48% of the last wage, assumed. Germany's legal floor (Sicherungsniveau vor \
      Steuern) is a different measure: a standard pension against the average wage, not \
      against one's own last wage")]
  references := #[
    "Samuelson, P. A. (1958), An Exact Consumption-Loan Model of Interest, Journal of Political \
    Economy 66(6).",
    "Aaron, H. (1966), The Social Insurance Paradox, Canadian Journal of Economics 32(3)."]
  implementation := "Polity.Pensions.LifeCycle.contributionRate"
  source := source% Polity.Pensions.LifeCycle.contributionRate

/-- The return of paying pensions from current wages: the growth of the wage bill. -/
def wageBillReturn : Model where
  id := "wage-bill-return"
  name := "Return of paying from current wages"
  summary := "The average growth of total wages above inflation over twenty years: what a pension \
    paid from current wages earns."
  description := #[
    "When today's workers pay today's pensioners, the contributions of each year pay that year's \
    pensions. The pensions can grow only as fast as the total wages the contributions are taken \
    from: the number of workers times their wages. That growth is the return of the system.",
    "Total wages here are the compensation of employees in the national accounts, employers' \
    contributions included, deflated by the consumer price index. The return is the average \
    yearly growth over twenty years: from the level of 2004 to that of 2024, the same twenty \
    years 2005–2024 the OECD averages the returns of pension funds over.",
    "Total wages grow because more people work or because each earns more. Dividing by the \
    growth of the average wage per full-time job splits the two."]
  formulas := #["return = ((W_last ÷ P_last) ÷ (W_first ÷ P_first))^(1 ÷ years) − 1"]
  assumptions := #[
    "The past twenty years say something about the next forty. They include rising employment \
    in many countries, Germany among them; a shrinking workforce lowers the return unless wages \
    grow faster.",
    "National accounts of the latest years are provisional and may be revised."]
  implementation := "Polity.Pensions.realGrowth"
  source := source% Polity.Pensions.realGrowth

/-- The median of the countries, used as a reference line. -/
def median : Model where
  id := "median"
  name := "Median"
  summary := "The middle value: half the countries are above it and half below."
  description := #[
    "The median of a set of numbers is the one in the middle when they are sorted, or the mean \
    of the two in the middle when there is an even number of them. Unlike the average, a few \
    extreme values do not move it."]
  implementation := "Polity.Pensions.median"
  source := source% Polity.Pensions.median

/-- Crises counted by a rule for each domain. -/
def crisisRules : Model where
  id := "crisis-rules"
  name := "Crises counted by rule"
  summary := "An event counts as a crisis only if it meets the written rule of its domain, with a \
    threshold and a source."
  description := #[
    "Whether some decades had more crises than others depends on what counts as one. Each \
    domain (war and military threat, the economy, pandemics, disasters, terrorism, refugee \
    movements) has a rule that says what counts and what does not, and every event on record is \
    checked against it.",
    "A crisis is counted in the decade it began in. Besides the count, each decade gives the \
    number of its years in which some crisis was going on, and the most domains in crisis in the \
    same year: crises that overlap weigh differently from crises that follow one another.",
    "One event can be a crisis in several domains: a war that drives out refugees, a pandemic \
    that brings a recession. Such a crisis is recorded with the crisis it follows from, and the \
    count once per event leaves it out. An economic crisis takes the link of the events that name \
    it, those of its first year or the year before; an event later in the run cannot have caused \
    its first years.",
    "A decade not yet over has fewer years: crises a year compare decades of different length. \
    A decade in which a domain can be counted only from a later year is counted from that \
    year, in every domain."]
  assumptions := #[
    "The rules count events, not how threatening they felt or how present they were in the news.",
    "Every crisis weighs the same: a single attack counts as much as a war of many years or a \
    long inflation.",
    "One event can count in several domains; the count once per event is shown beside the full \
    count.",
    "A crisis lasts from the first to the last year that meets its rule, the years between \
    included even when they do not meet it.",
    "The rules were written by someone who knew the events: a clause that only one event meets \
    is said in the rule's exclusions."]
  implementation := "Polity.Crises.byDecade"
  source := source% Polity.Crises.byDecade

/-- How many crises would come by chance. -/
def crisesAtRandom : Model where
  id := "crises-at-random"
  name := "Crises at random"
  summary := "How much the count of a decade would vary if crises came independently at a \
    constant rate: the range a Poisson count falls in."
  description := #[
    "If crises came independently of one another, at the same average rate in every year, the \
    number in a span of years would follow a Poisson distribution with mean rate × years. The \
    range it falls in nine times out of ten shows how far decades can differ by chance alone.",
    "A count outside the range is unusual for a constant rate; a count inside it does not show \
    that the rate was constant.",
    "A decade picked because it was the busiest is not one picked in advance: of several \
    decades, one is likely to fall outside its range. The fairer check is the chance that the \
    busiest of all of them reaches the rate observed."]
  formulas := #["P(k) = e^(−λ) λ^k ÷ k!, λ = rate × years",
    "P(busiest ≥ r) = 1 − Π_i P(X_i < r × years_i)"]
  assumptions := #[
    "Crises are independent: crises that follow from one another make counts vary more.",
    "The rate is the average over all decades counted."]
  implementation := "Polity.Crises.poissonRange"
  source := source% Polity.Crises.poissonRange

/-- Economic crises found in the data. -/
def economicCrisis : Model where
  id := "economic-crisis"
  name := "Economic crises found in the data"
  summary := s!"A year in which real GDP fell, or consumer prices rose by \
    {Catalog.inflationThreshold.toUInt64}% or more, is a year of economic crisis."
  description := #[
    "Economic crises are not chosen from a list but found in two series: the growth of real GDP \
    and the rise of consumer prices. Consecutive years that meet the rule form one crisis.",
    "A crisis is named after a catalogued economic event of its first year or the year before; \
    an event that comes later in the run is only mentioned, for it cannot explain the years \
    before it.",
    "The series are for West Germany until 1990 and for Germany from 1991. Before 1960 they \
    come from the long series of the Federal Statistical Office."]
  formulas := #[s!"crisis year ⇔ GDP growth < 0 ∨ inflation ≥ \
    {Catalog.inflationThreshold.toUInt64}%"]
  parameters := #[("Inflation threshold", s!"{Catalog.inflationThreshold.toUInt64}% a year")]
  assumptions := #[
    "A fall of output of any size counts; a slowdown without a fall does not.",
    "Economic crises are counted only from the first year with both series.",
    "The inflation threshold is a choice: the analysis shows how many crises other thresholds \
    would find."]
  implementation := "Polity.Crises.economic"
  source := source% Polity.Crises.economic

/-- Amounts in the prices of one year. -/
def realPrices : Model where
  id := "real-prices"
  name := "In today's prices"
  summary := "An amount of money in the prices of one year, usually the latest, by the consumer \
    price index."
  description := #[
    "A euro of 2005 bought more than a euro of today. Multiplying each year's amount by the \
    consumer price index of the base year over that of its own year gives what it was worth in \
    the prices of the base year: amounts of different years can then be compared.",
    "The consumer price index measures the prices of what households buy on average. For a \
    household that spends more than the average on rent or energy, prices rose differently."]
  formulas := #["real value(t) = value(t) × CPI(base) ÷ CPI(t)"]
  assumptions := #["Sub-annual series are deflated by the annual index of their year."]
  implementation := "Polity.Transform.apply"
  source := source% Polity.Transform.apply

/-- A series rebased to 100 in a year. -/
def indexNumbers : Model where
  id := "index"
  name := "Index, base year = 100"
  summary := "A series divided by its mean in a base year, times 100: series in different units \
    can be drawn on one scale."
  description := #[
    "An index of 120 means 20% more than in the base year. Two series rebased to the same year \
    show which grew faster since, but not which was larger: the choice of the base year decides \
    where they start."]
  formulas := #["index(t) = value(t) ÷ mean of the values in the base year × 100"]
  implementation := "Polity.Transform.apply"
  source := source% Polity.Transform.apply

/-- A reform read against the trend of the years before it. -/
def trendEvaluation : Model where
  id := "trend-evaluation"
  name := "Reform against the trend before it"
  summary := "A trend fitted to the years before a reform, carried forward with its 95% \
    prediction interval: what the series would likely have done had nothing changed."
  description := #[
    "A trend is fitted by least squares to the observations of the years before the reform took \
    effect, or before it was announced if people could act on it then. It is carried forward \
    over the years after, with the 95% prediction interval of the fit: the range in which a new \
    observation would fall 95 times in 100 if the trend went on as before.",
    "An observation counts as before the reform only if its period has ended when the reform \
    became known, and as after it once its period ends after the reform took effect: the year of \
    a reform that took effect in September belongs to the years after, not to the trend.",
    "A trend is not fitted across a break in the series that the provider flags or the catalogue \
    records. If the series breaks among the years before, the trend is fitted to the years from \
    the break on. If it breaks after the reform, only the years after the reform up to the break \
    are read; if it breaks before any of them, the years before are not comparable with those \
    after and no gap is given. A stored trend fitted across a break is not read against.",
    "After the reform, each observation is compared with the trend: the gap is the observation \
    less the trend, and an observation outside the interval is unlikely under the trend alone. \
    The same model is fitted to the years after the reform, to compare the rates.",
    "Three trends are possible: a straight line, steady growth (a straight line through the \
    logarithms), and a constant level, the average of the years before. Each series has the one \
    that suits it; amounts of money are read after inflation.",
    "For a reform that has not shown in the data yet, the trend is fitted and stored before any \
    data after the reform are published (`polity freeze`), and is not refitted once they are in: \
    the yardstick is fixed before the result. A stored trend found to run across a break is \
    fitted again from the break on while no data after the reform are out, and the page says \
    when.",
    "The gap shows what happened, not what caused it: other reforms and events of the same years \
    move the same series. Those in the catalogue are listed with each reading: the reforms \
    expected to move the same series, and the recessions and the pandemic, which move all."]
  formulas := #[
    "trend(t) = a + b·t, fitted by least squares to the years before",
    "95% interval(t) = trend(t) ± t₀.₉₇₅(n − 2) · s · √(1 + 1/n + (t − t̄)² / Σ(tᵢ − t̄)²)",
    "level: trend(t) = ȳ, the mean of the years before; 95% interval = ȳ ± t₀.₉₇₅(n − 1) · s · \
    √(1 + 1/n)",
    "gap(t) = observed(t) − trend(t)"]
  parameters := #[("Years on each side", "8")]
  assumptions := #[
    "Without the reform the series would have gone on as in the years before.",
    "The observations scatter independently around the trend; in a series that moves in long \
    swings the interval is too narrow."]
  references := #["Student (1908), The Probable Error of a Mean, Biometrika 6(1)."]
  implementation := "Polity.evaluate"
  source := source% Polity.evaluate

/-- Health outcomes against the logarithm of spending, across countries. -/
def healthRegression : Model where
  id := "health-regression"
  name := "Outcome for the money"
  summary := "A least-squares line of a health outcome against the logarithm of spending per \
    person, across countries: how much better or worse each country does than its spending \
    predicts."
  description := #[
    "Each country is one point: its spending per person in its latest year with both figures, \
    and its outcome in that year. The line is fitted by ordinary least squares to the outcome \
    against the natural logarithm of spending, because each extra euro buys less health than \
    the one before: across countries the outcome flattens out as spending rises.",
    "The slope says how much the outcome changes when spending doubles (slope × ln 2). The \
    residual of a country, its outcome less the line's value at its spending, says how much \
    better or worse it does than countries spending the same. R² says how much of the spread \
    of outcomes spending accounts for; the p-value, how likely a slope this steep would be if \
    spending made no difference.",
    "Spending is measured in purchasing power standards (PPS): euros adjusted for the price \
    level of each country, so that a PPS buys about the same everywhere."]
  formulas := #[
    "outcome = a + b · ln(spending per person) + residual, fitted by least squares",
    "change per doubling of spending = b · ln 2",
    "t = b ÷ se(b), with n − 2 degrees of freedom"]
  assumptions := #[
    "Spending is not the only cause of the outcome: income, smoking, diet, drinking, inequality \
    and age all differ between countries, and the line leaves them in the residual.",
    "Countries are compared in their latest year with both figures, which can differ by a year \
    or two.",
    "Treatable mortality measures deaths that care could have prevented; it says nothing about \
    the quality of life the system brings, or about waiting and access."]
  references := #[
    "OECD/Eurostat (2022), Avoidable mortality: OECD/Eurostat lists of preventable and \
    treatable causes of death.",
    "Preston, S. H. (1975), The changing relation between mortality and level of economic \
    development, Population Studies 29(2)."]
  implementation := "Polity.Health.fit?"
  source := source% Polity.Health.fit?

/-- High performers: cheap and good. -/
def highPerformers : Model where
  id := "high-performers"
  name := "High performers"
  summary := "The countries that spend less per person than the median and have a better outcome \
    than the median."
  description := #[
    "Which countries count as doing well for little money is not chosen by hand but follows from \
    a rule: spending below the median of the countries compared, and an outcome better than \
    their median. The rule is crude on purpose: a reader can check it from the two numbers of \
    each country."]
  formulas := #["high performer ⇔ spending < median(spending) ∧ outcome better than \
    median(outcome)"]
  implementation := "Polity.Health.highPerformers"
  source := source% Polity.Health.highPerformers

/-- Health spending counted in wages rather than in purchasing power. -/
def spendingInWages : Model where
  id := "spending-in-wages"
  name := "Health spending in wages"
  summary := "Health spending per person as a share of the average annual wage: how much care, \
    which is mostly the work of people, a country's money buys."
  description := #[
    "Purchasing power standards correct spending for the general price level: a PPS buys about \
    the same basket of goods and services in every country. Care, though, is mostly labour, and \
    wages differ between countries much more than the prices of goods traded across borders. In \
    a country where wages are low against prices, a PPS spent on health pays for more hours of \
    doctors and nurses than in one where wages are high. Economists call the cause Baumol's \
    cost disease: services whose productivity grows slowly become dearer where wages are high.",
    "Dividing health spending per person by the average annual wage per full-time employee, both \
    in the national currency of the same year, counts spending in units of local labour. The \
    ratio needs no exchange rate and no purchasing power parity.",
    "The two lenses answer different questions. In PPS, spending is what people give up of other \
    things they could buy; in wages, it is roughly how much work it buys. Neither is a measure of \
    the volume of care, for which health-specific purchasing power parities would be needed."]
  formulas := #["spending in wages = health spending per person ÷ average annual wage × 100"]
  assumptions := #[
    "The average wage of the whole economy stands for the pay of health workers. Where doctors \
    or nurses earn much more or much less than the average, relative to other countries, the \
    ratio misjudges how much work the money buys.",
    "Only part of health spending pays wages. Medicines and devices are bought on world markets \
    at prices that do not follow local wages; for that part PPS or exchange rates are the better \
    yardstick.",
    "The wage is wages and salaries per full-time equivalent employee, without the employers' \
    social contributions, which add more to the cost of labour in some countries than in \
    others."]
  references := #[
    "Baumol, W. J. (1967), Macroeconomics of unbalanced growth: the anatomy of urban crisis, \
    American Economic Review 57(3).",
    "OECD (2023), Average annual wages (indicator), definitions and sources.",
    "Eurostat/OECD (2012), Eurostat-OECD Methodological Manual on Purchasing Power Parities."]
  implementation := "Polity.Health.wageShare"
  source := source% Polity.Health.wageShare

/-- The pension calculator's model of the statutory pension, written in the model language. -/
def pensionCalculator : Model where
  id := "pension-calculator"
  name := "The statutory pension of one person"
  summary := "A person's gross and net statutory pension by the age it starts, and what it is \
    worth in expectation: expected sums, the value today and the internal rate of return, from \
    the cohort life tables."
  description := #[
    "The pension a month is the earnings points times the access factor times the Rentenwert. \
    The points come from the years of contributions, each year's earnings capped at that year's \
    ceiling, and from raising children. The access factor is 0.3 % lower for each month drawn \
    before the Regelaltersgrenze of the birth year (unless 45 years entitle to a pension without \
    deductions from an age between 63 and 65) and 0.5 % higher for each month after it; the \
    pension can start at 63 at the earliest, after 35 years.",
    "The net pension is the gross less half the general health contribution and half the fund's \
    additional contribution, the whole care contribution (with the surcharge for the childless), \
    and the income tax, solidarity surcharge and church tax that the pension adds to the \
    household's: the taxable share fixed by the year the pension starts, the tax-free part fixed \
    in euros and eroded by inflation, the tariff of 2026, joint assessment with the spouse while \
    the spouse lives.",
    "Each year's payments are weighted by the probability of being alive, from the cohort life \
    tables of Destatis for the person's birth year and sex, given alive today. A spouse gets 55 % \
    of the pension after the person's death (25 % for two years below 47), less 40 % of the \
    spouse's own net income above the allowance, weighted by the probability that the person \
    has died and the spouse lives, independently of each other.",
    "The internal rate of return is the real discount rate at which the expected pensions are \
    worth as much as the expected contributions: the employee's half, or the whole contribution, \
    which the employer pays as part of the cost of the wage. After tax, the contributions count \
    net of the income tax their deduction saves (and the employer's half net of the tax it would \
    bear as wages), the pensions net of health insurance and tax.",
    "The model is written once in the model language of polity (docs/model-language.md); the \
    analysis evaluates it in Lean, the website runs the TypeScript generated from it."]
  formulas := #[
    "pension a month = earnings points × Rentenzugangsfaktor × Rentenwert",
    "Rentenzugangsfaktor = 1 − 0.003 × months early + 0.005 × months late",
    "S(a) = Π_{k = today}^{a − 1} (1 − q_k), the probability of being alive at age a",
    "expected pensions = Σ_a ½ (S(a) + S(a + 1)) × pension(a)",
    "IRR: Σ_a (expected pensions(a) − expected contributions(a)) ÷ (1 + r)^(a + ½ − today) = 0"]
  assumptions := #[
    "Wages and the Rentenwert rise at the same real rate, before and after the start, and the \
    contribution rate stays at 18.6 % after 2027; the Rentenwert follows wages without the \
    sustainability factor or the hold line of 48 %.",
    "The person earns the same multiple of the average every year of contributions, and the \
    years are contiguous; the past is valued with the same real growth, at each year's \
    contribution rate and ceiling.",
    "The law of 2026 holds for life, including the tax tariff, which is assumed to rise with \
    prices; the full credit for children born before 1992 (law of December 2025) applies.",
    "The cohort life tables (medium variant) describe the person and the spouse, who die \
    independently of each other; they are averages of a whole cohort, not of the person's health, \
    education or income, with which life expectancy rises.",
    "Survivors' pensions are counted only for deaths after the start of the pension; orphans' \
    pensions, pensions for reduced earning capacity, the Grundrente and remarriage are left out.",
    "Income other than pensions is left out of taxes and of the voluntary health insurance."]
  parameters := (PensionCalc.grv.module.entries.foldl (fun acc f => (Lang.closureOf #[f]).foldl
      (fun acc g => g.body.reads acc) acc) (#[], #[])).1.map fun p =>
    (p.description, s!"{Lang.shortest p.value}{p.unit}")
  references := #[
    "SGB VI §§ 35–38, 46, 56, 63–77, 97, 235–236b, 249; EStG §§ 9a, 10, 22, 32a; SolZG; \
    SGB V §§ 241, 247, 249a; SGB XI §§ 55, 59 (gesetze-im-internet.de, 26 December 2026)",
    "Destatis, Kohortensterbetafeln für Deutschland 1926–2026 (2026)",
    "Ohsmann, S. and Stolz, U. (2004): Entwicklung der Rendite in der gesetzlichen \
    Rentenversicherung. Die Angestelltenversicherung 51(2), 56–62"]
  implementation := "Polity.PensionCalc.Grv"
  source := source% Polity.PensionCalc.Grv.grossMonthly

/-- Every model, in the order of the list of models. -/
def all : Array Model := #[pensionCalculator, costPerOldPerson, costFrontier, lifeCycle, wageBillReturn, median,
  crisisRules, crisesAtRandom, economicCrisis, realPrices, indexNumbers, trendEvaluation, healthRegression,
  highPerformers, spendingInWages, aiLabourMarket, aiLabourCalibration, aiValueChain]

/-- A series after transforms, as `real` or `index:2005,real`; `none` if it is not stored. Reads
the consumer price index or the population if a transform needs them, and records each
transform as a step. -/
def transformed (country id : String) (chain : String) :
    Calc (Option (Series × Transformed)) := do
  let some s ← Calc.series? country id | return none
  let some ind := Catalog.indicator? id | throw s!"no indicator {id}"
  let ts ← match Transform.parseChain? chain with
    | .ok ts => pure ts
    | .error e => throw e
  let mut env : Transform.Env := {}
  for t in ts do
    match t with
    | .real base =>
      env := { env with deflator := ← Calc.series? country Catalog.deflatorId }
      Calc.uses realPrices s!"Converted {ind.name} to the prices of \
        {(base.map toString).getD "the latest year"}."
        (some "real value(t) = value(t) × CPI(base) ÷ CPI(t)")
    | .index base =>
      Calc.uses indexNumbers s!"Rebased {ind.name} to {base} = 100."
        (some s!"index(t) = value(t) ÷ mean of {base} × 100")
    | .perCapita =>
      env := { env with population := ← Calc.series? country Catalog.populationId }
      Calc.step s!"Divided {ind.name} by the population."
    | .pctChange => Calc.step s!"Took the change of {ind.name} on a year before, in percent."
    | .change => Calc.step s!"Took the change of {ind.name} on a year before."
  match applyTransforms env ind s ts with
  | .ok t => return some (s, t)
  | .error e => throw s!"{country} {id}: {e}"

/-- The line of a series after transforms. -/
def transformedLine (country id name chain : String) (color : Option String := none)
    (since : Nat := 0) (kind : LineKind := .data) : Calc (Option Line) := do
  let some (s, t) ← transformed country id chain | return none
  return some { id := s.indicator, name, color, kind,
                points := (t.observations.filter (·.period.year ≥ since)).map fun o =>
                  { t := o.period.midpoint, v := o.value, period := toString o.period } }

end Polity.Models
