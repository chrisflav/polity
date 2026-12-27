import Polity.Doc.Genre
import Polity.Models.Catalog

/-!
# State and society

The figures of the analysis, then its text.
-/

namespace Polity.Analyses.Society

open Polity

def focus : String := "DE"

/-- The first year of the figure of the business and consumer surveys. -/
def confidenceSince : Nat := 2005

/-- The first year of the figure of democracy scores. -/
def democracySince : Nat := 1900

/-- The year of German unification: until then, V-Dem scores West Germany. -/
def unification : Nat := 1990

def chart (title : LText) (series : Array (String × LText)) (decimals : Nat := 1)
    (since : Nat := 0) (unit := "") (latest := true) (yUnit : Option String := none)
    (gaps := false) : Calc Figure := do
  let l ← Calc.locale
  let f ← Calc.seriesFigure (← Calc.text title) focus (series.map fun (id, n) => (id, n.get l))
    decimals since yUnit gaps
  return if latest then f.withLatest unit else f

/-- A year as a quantity in the text. -/
def yearQuantity (y : Nat) : Quantity := { value := y.toFloat, text := toString y }

/-- An indicator's name in the language. -/
def indicatorNameIn (l : Locale) (id : String) : String :=
  ((Catalog.indicator? id).map fun i => (Catalog.localize l i).1.name).getD id

/-- A period in a German sentence: `2015`, or a month as `01/2017`. -/
def periodDe : Period → String := periodTextIn .de

/-- The runs of missing years between the observations of an annual series, from `since`. -/
def missingRuns (s : Series) (since : Nat := 0) : Array (Nat × Nat) :=
  let years := (s.observations.filter (·.period.year ≥ since)).map (·.period.year)
  (years.zip (years.extract 1 years.size)).filterMap fun (a, b) =>
    if b > a + 1 then some (a + 1, b - 1) else none

def runText : Nat × Nat → String
  | (a, b) => if a == b then toString a else s!"{a}–{b}"

/-- The text of a value with the unit written after it. -/
def withUnit (v : Float) (decimals : Nat) (unit : String) : String :=
  formatNumber v decimals ++ unit

/-- How a series moved between two observations, in words: `rose from 17.2% in 2015 to 34.4% in
2025`. The direction is computed, so that it follows the data. -/
def moveText (a b : Observation) (decimals : Nat) (unit : String) : String :=
  let x := withUnit a.value decimals unit
  let y := withUnit b.value decimals unit
  if x == y then s!"was {y} both in {a.period} and in {b.period}"
  else s!"{if b.value > a.value then "rose" else "fell"} from {x} in {a.period} to {y} in \
    {b.period}"

/-- The same in German: `stieg von 17,2 % im Jahr 2015 auf 34,4 % im Jahr 2025`, a month as
`(10/2016)`: a German month name would drop the number of the month. The points of PISA take the dative after "von" and "bei". -/
def moveTextDe (a b : Observation) (decimals : Nat) (unit : String) : String :=
  let num (v : Float) := formatNumberIn .de v decimals
  let (dative, accusative) := match unit with
    | " points" => (" Punkten", " Punkte")
    | u => (unitIn .de u, unitIn .de u)
  let inPeriod (p : Period) := match p with
    | .annual y => s!"im Jahr {y}"
    | p => s!"({periodDe p})"
  if num a.value == num b.value then
    s!"lag {inPeriod a.period} wie {inPeriod b.period} bei {num b.value}{dative}"
  else s!"{if b.value > a.value then "stieg" else "sank"} von {num a.value}{dative} \
    {inPeriod a.period} auf {num b.value}{accusative} {inPeriod b.period}"

/-- How a series moved, in the language. -/
def moveTextIn (l : Locale) (a b : Observation) (decimals : Nat) (unit : String) : String :=
  match l with
  | .en => moveText a b decimals unit
  | .de => moveTextDe a b decimals unit

/-- A unit of a number of the text, in the language. -/
def unitText (l : Locale) (unit : String) : String :=
  match l, unit with
  | .de, " points" => " Punkte"
  | _, u => u

/-- How a series moved over the ten years to its latest observation, from the same period ten
years before. A break the provider marks in between is noted. -/
def move (id : String) (unit := "") (decimals : Option Nat := none) : Calc Quantity := do
  let l ← Calc.locale
  let s ← Calc.series focus id
  let last ← Calc.need s!"observation of {id}" s.observations.back?
  let start := last.period.yearsBefore 10
  let first ← Calc.need s!"observation of {id} in {start}" (s.find? start)
  let ind := Catalog.indicator? id
  let name := (ind.map (·.name)).getD id
  let nameDe := indicatorNameIn .de id
  let d := decimals.getD ((ind.map (·.decimals)).getD 1)
  Calc.step (tr s!"Compared the latest value of {name} with the value of the same period ten years \
    before." s!"Den letzten Wert der Reihe „{nameDe}“ mit dem Wert desselben Zeitraums zehn \
    Jahre zuvor verglichen.")
    (some (if l == Locale.de then "Veränderung = letzter Wert − Wert zehn Jahre zuvor"
      else "change = latest − value ten years before"))
  let breaks := s.breaksBetween start last.period
  unless breaks.isEmpty do
    Calc.note (tr s!"{name}: the provider marks a break in the series in {yearList breaks}."
      s!"{nameDe}: Der Anbieter kennzeichnet einen Bruch der Reihe {breakYearsIn .de breaks}.")
  return { value := last.value - first.value, decimals := d, unit := unitText l unit,
           text := moveTextIn l first last d unit }

/-- How a series moved from its first observation to its latest. -/
def moveSinceStart (id : String) (unit := "") (decimals : Option Nat := none) :
    Calc Quantity := do
  let l ← Calc.locale
  let s ← Calc.series focus id
  let first ← Calc.need s!"observation of {id}" s.observations[0]?
  let last ← Calc.need s!"observation of {id}" s.observations.back?
  let ind := Catalog.indicator? id
  let d := decimals.getD ((ind.map (·.decimals)).getD 1)
  Calc.step (tr s!"Compared the latest value of {(ind.map (·.name)).getD id} with the first."
      s!"Den letzten Wert der Reihe „{indicatorNameIn .de id}“ mit dem ersten verglichen.")
    (some (if l == Locale.de then "Veränderung = letzter Wert − erster Wert"
      else "change = latest − first"))
  return { value := last.value - first.value, decimals := d, unit := unitText l unit,
           text := moveTextIn l first last d unit }

/-- The years in which the provider marks a break in any of the series, in the ten years to each
one's latest observation. -/
def tenYearBreaks (ids : Array String) : Calc Quantity := do
  let found ← ids.filterMapM (Calc.series? focus)
  Calc.step (tr "Listed the years flagged as a break in series (flag b) in the ten years to each \
    series' latest observation."
    "Die Jahre aufgelistet, die in den zehn Jahren bis zur letzten Beobachtung jeder Reihe als \
    Bruch der Reihe gekennzeichnet sind (Kennzeichen b).")
  let years := found.foldl (init := #[]) fun acc s =>
    match s.observations.back? with
    | some o => (s.breaksBetween (o.period.yearsBefore 10) o.period).foldl
        (fun acc y => if acc.contains y then acc else acc.push y) acc
    | none => acc
  if years.isEmpty then throw s!"no breaks in {ids}"
  let years := years.qsort (· < ·)
  return { value := years.size.toFloat, text := breakYearsIn (← Calc.locale) years }

/-! ## Business -/

def businesses : Calc Figure := do
  let f ← chart (tr "New businesses and how long they last"
      "Neugründungen und wie lange sie bestehen")
    #[("business-birth-rate", tr "New businesses, % of active businesses"
        "Neugründungen, % der aktiven Unternehmen"),
      ("business-survival-3y", tr "Still active after three years, % of those started"
        "Nach drei Jahren noch aktiv, % der Gründungen"),
      ("business-survival-5y", tr "Still active after five years, % of those started"
        "Nach fünf Jahren noch aktiv, % der Gründungen")]
    (unit := "%") (yUnit := some "%") (gaps := true)
  return f

/-- The years in which Eurostat marks a break in the series of new businesses. -/
def businessBreaks : Calc Quantity := do
  let ids := #["business-birth-rate", "business-survival-3y", "business-births"]
  let found ← ids.filterMapM (Calc.series? focus)
  Calc.step (tr "Listed the years Eurostat flags as a break in series (flag b)."
    "Die Jahre aufgelistet, die Eurostat als Bruch der Reihe kennzeichnet (Kennzeichen b).")
  let years := (found.flatMap fun s => (s.observations.filter (·.flag.any (·.contains 'b'))).map
    (·.period.year)).foldl (fun acc y => if acc.contains y then acc else acc.push y) #[]
  let years := years.qsort (· < ·)
  if years.isEmpty then throw "no breaks in the series of new businesses"
  return { value := years.size.toFloat, text := breakYearsIn (← Calc.locale) years }

/-- The years missing from the three-year survival rate. -/
def survivalGap : Calc Quantity := do
  let s ← Calc.series focus "business-survival-3y"
  Calc.step (tr "Listed the years without an observation between the first and the latest."
    "Die Jahre ohne Beobachtung zwischen der ersten und der letzten aufgelistet.")
  let runs := missingRuns s
  if runs.isEmpty then throw "no gap in the three-year survival rate"
  return { value := runs.size.toFloat, text := wordListIn (← Calc.locale) (runs.map runText) }

def survival5Last : Calc Quantity := do
  let s ← Calc.series focus "business-survival-5y"
  let o ← Calc.need "five-year survival rate" s.observations.back?
  Calc.step (tr "Took the year of the latest observation." "Das Jahr der letzten Beobachtung genommen.")
  return yearQuantity o.period.year

def birthMove : Calc Quantity := move "business-birth-rate" "%"
def birthBreaks : Calc Quantity := tenYearBreaks #["business-birth-rate", "business-survival-3y"]
def survival3Move : Calc Quantity := move "business-survival-3y" "%"
def sentimentMove : Calc Quantity := move "economic-sentiment"

/-- Whether economic sentiment is above or below its long-run average of 100: in German before
the dative (`unter seinem langjährigen Durchschnitt`). -/
def sentimentSide : Calc Quantity := do
  let s ← Calc.series focus "economic-sentiment"
  let o ← Calc.need "economic sentiment" s.observations.back?
  Calc.step (tr "Compared the latest value with 100, the long-run average by construction."
    "Den letzten Wert mit 100 verglichen, dem langjährigen Durchschnitt, wie der Indikator \
    gebildet ist.")
  return { value := o.value - 100, text := (if o.value < 100 then tr "below" "unter"
    else tr "above" "über").get (← Calc.locale) }

def businessTable : Calc Figure :=
  Calc.latestTable (tr "Business, at a glance" "Unternehmen im Überblick") focus
    #["business-births", "economic-sentiment"]

def confidence : Calc Figure :=
  chart (tr "How firms and households see the economy"
      "Wie Unternehmen und Haushalte die Wirtschaft sehen")
    #[("industry-confidence", tr "Industry" "Industrie"),
      ("services-confidence", tr "Services" "Dienstleistungen"),
      ("consumer-confidence", tr "Consumers" "Verbraucher")]
    (since := confidenceSince)

def confidenceFrom : Calc Quantity := return yearQuantity confidenceSince
def democracyFrom : Calc Quantity := return yearQuantity democracySince

/-! ## Education -/

def pisa : Calc Figure :=
  chart (tr "What 15-year-olds can do: PISA" "Was 15-Jährige können: PISA")
    #[("pisa-maths", tr "Mathematics" "Mathematik"), ("pisa-reading", tr "Reading" "Lesen"),
      ("pisa-science", tr "Science" "Naturwissenschaften")] 0

/-- How often PISA was held, from the rounds in the series of mean scores in mathematics. The
German text follows "Die Runden finden". -/
def pisaRounds : Calc Quantity := do
  let s ← Calc.series focus "pisa-maths"
  Calc.step (tr "Took the years between rounds, the most common of them and the longest."
    "Die Jahre zwischen den Runden genommen, den häufigsten Abstand und den längsten.")
  let years := s.observations.map (·.period.year)
  let steps := (years.zip (years.extract 1 years.size)).map fun (a, b) => (b - a, a, b)
  let count (k : Nat) := (steps.filter (·.1 == k)).size
  let some first := steps[0]? | throw "fewer than two PISA rounds"
  let usual := steps.foldl (init := first.1) fun m (k, _, _) => if count k > count m then k else m
  let longest := steps.foldl (init := first) fun m x => if x.1 > m.1 then x else m
  let extra := if longest.1 > usual then
      (tr s!"; {longest.2.2} came {longest.1} years after {longest.2.1}"
        s!"; {longest.2.2} kam {longest.1} Jahre nach {longest.2.1}")
    else tr "" ""
  return { value := usual.toFloat,
           text := (tr s!"usually every {usual} years{extra.en}"
             s!"in der Regel alle {usual} Jahre statt{extra.de}").get (← Calc.locale) }

/-- Whether the mean scores reach the latest round of the shares below the basic level. -/
def pisaVintage : Calc Quantity := do
  let means ← Calc.series focus "pisa-maths"
  let low ← Calc.series focus "pisa-low-maths"
  let m ← Calc.need "PISA means" means.observations.back?
  let l ← Calc.need "PISA low achievers" low.observations.back?
  Calc.step (tr "Compared the latest round of the mean scores with that of the shares below the \
    basic level." "Die letzte Runde der Durchschnittspunktzahlen mit der der Anteile unter dem \
    Mindestniveau verglichen.")
  let (a, b) := (m.period.year, l.period.year)
  return { value := a.toFloat,
           text := (if a == b then tr s!"Both the mean scores and the shares below run to {a}."
               s!"Die Durchschnittspunktzahlen und die Anteile unter dem Mindestniveau reichen \
               beide bis {a}."
             else tr s!"The mean scores run to {a}: PISA {b} is not yet in their source, while the \
               shares below the basic level include it."
               s!"Die Durchschnittspunktzahlen reichen bis {a}: PISA {b} ist in ihrer Quelle noch \
               nicht enthalten, die Anteile unter dem Mindestniveau enthalten es bereits.").get
             (← Calc.locale) }

def pisaLow : Calc Figure :=
  chart (tr "Who falls behind" "Wer zurückbleibt")
    #[("pisa-low-maths", tr "Mathematics" "Mathematik"), ("pisa-low-reading", tr "Reading" "Lesen"),
      ("pisa-low-science", tr "Science" "Naturwissenschaften")] (unit := "%")

def lowMathsMove : Calc Quantity := move "pisa-low-maths" "%"
def pisaLowBreaks : Calc Quantity :=
  tenYearBreaks #["pisa-low-maths", "pisa-low-reading", "pisa-low-science"]
def lowReadingMove : Calc Quantity := move "pisa-low-reading" "%"
def lowScienceMove : Calc Quantity := move "pisa-low-science" "%"
def pisaMathsMove : Calc Quantity := move "pisa-maths" " points" (decimals := some 0)
def tertiaryMove : Calc Quantity := move "tertiary-attainment" "%"
def earlyMove : Calc Quantity := move "early-leavers" "%"
def schoolBreaks : Calc Quantity := tenYearBreaks #["tertiary-attainment", "early-leavers"]

def educationTable : Calc Figure :=
  Calc.latestTable (tr "Education, at a glance" "Bildung im Überblick") focus
    #["early-leavers", "neet-rate", "tertiary-attainment"]

/-! ## Democracy -/

/-- The years in which the democracy scores are those of West Germany: from the end of the last
gap before unification to unification. -/
def westGermanyYears : Calc Quantity := do
  let s ← Calc.series focus "electoral-democracy"
  let runs := (missingRuns s democracySince).filter (·.2 < unification)
  let some (_, gapEnd) := runs.back? | throw "no gap in the democracy scores before unification"
  Calc.step (tr "Took the years from the end of the last gap before unification to unification, \
    which Our World in Data gives for West Germany (entity OWID_GFR)."
    "Die Jahre vom Ende der letzten Lücke vor der Wiedervereinigung bis zur Wiedervereinigung \
    genommen, die Our World in Data für Westdeutschland angibt (Einheit OWID_GFR).")
  Calc.note (tr s!"{gapEnd + 1}–{unification}: West Germany."
    s!"{gapEnd + 1}–{unification}: Westdeutschland.")
  return { value := (gapEnd + 1).toFloat,
           text := (tr s!"{gapEnd + 1} to {unification}" s!"{gapEnd + 1} bis {unification}").get
             (← Calc.locale) }

/-- The years with no democracy score, from the start of the figure. -/
def democracyGap : Calc Quantity := do
  let s ← Calc.series focus "electoral-democracy"
  Calc.step (tr "Listed the years without a score between the first and the latest shown."
    "Die Jahre ohne Wert zwischen dem ersten und dem letzten gezeigten aufgelistet.")
  let runs := missingRuns s democracySince
  if runs.isEmpty then throw "no gap in the democracy scores"
  return { value := runs.size.toFloat, text := wordListIn (← Calc.locale) (runs.map runText) }

def democracy : Calc Figure := do
  let f ← chart (tr "Democracy" "Demokratie")
    #[("electoral-democracy", tr "Electoral democracy" "Elektorale Demokratie"),
      ("liberal-democracy", tr "Liberal democracy" "Liberale Demokratie")] 2 democracySince
    (latest := false) (gaps := true)
  let _ ← westGermanyYears
  return f

def electoralMove : Calc Quantity := move "electoral-democracy"
def liberalMove : Calc Quantity := move "liberal-democracy"
def cpiMove : Calc Quantity := move "corruption-perceptions"
def pressMove : Calc Quantity := moveSinceStart "press-freedom"

/-- The first year of RSF's scores under the current method, the first that is stored. -/
def pressFrom : Calc Quantity := do
  let s ← Calc.series focus "press-freedom"
  let o ← Calc.need "press freedom" s.observations[0]?
  Calc.step (tr "Took the year of the first score stored: polity reads RSF's scores from the year \
    its method changed." "Das Jahr des ersten gespeicherten Werts genommen: polity liest die \
    Werte von RSF ab dem Jahr, in dem sich die Methode änderte.")
  return yearQuantity o.period.year

def press : Calc Figure :=
  chart (tr "Press freedom and the safety of journalists"
      "Pressefreiheit und die Sicherheit von Journalisten")
    #[("press-freedom", tr "Press freedom" "Pressefreiheit"),
      ("journalist-safety", tr "Safety of journalists" "Sicherheit von Journalisten")]

def democracyTable : Calc Figure :=
  Calc.latestTable (tr "Democracy, at a glance" "Demokratie im Überblick") focus
    #["corruption-perceptions", "voter-turnout"]

/-! ## Polls -/

def partyColor : String → String
  | "poll-cdu-csu" => "--party-union"
  | "poll-afd" => "--party-afd"
  | "poll-spd" => "--party-spd"
  | "poll-greens" => "--party-greens"
  | "poll-left" => "--party-left"
  | "poll-bsw" => "--party-bsw"
  | "poll-fdp" => "--party-fdp"
  | _ => "--party-others"

/-- The stored series of the polls for the Bundestag, one per party. -/
def pollSeries : Calc (Array Series) := do
  let family ← Calc.need "family of polls" (Catalog.family? "polls-bundestag")
  let found ← family.members.filterMapM fun id => Calc.series? focus id
  if found.isEmpty then throw "no polls"
  return found

/-- The latest month of polls: the latest of any party. -/
def pollMonth (found : Array Series) : Option Period :=
  found.foldl (init := none) fun m s =>
    match m, s.observations.back? with
    | some p, some o => some (if p < o.period then o.period else p)
    | none, some o => some o.period
    | m, none => m

/-- The monthly average of the polls for the Bundestag, by party. -/
def polls : Calc Figure := do
  let l ← Calc.locale
  let found ← pollSeries
  Calc.step (tr "Averaged each party's share over all published polls of a month: each poll counts \
    once, so that institutes that publish more polls weigh more."
    "Den Anteil jeder Partei über alle veröffentlichten Umfragen eines Monats gemittelt: Jede \
    Umfrage zählt einmal, sodass Institute, die mehr Umfragen veröffentlichen, mehr Gewicht \
    haben.")
  let others := (tr "Others" "Sonstige").get l
  let name (id : String) : String :=
    match (Catalog.indicator? id).bind (·.group) with
    | some "others" | none => others
    | some _ =>
      ((Catalog.indicator? id).bind fun i => (Catalog.localize l i).1.group).getD others
  let lines := found.map fun s =>
    Line.ofSeries s (name s.indicator) (color := some (partyColor s.indicator))
  let month := pollMonth found
  let last := (month.map toString).getD ""
  let latest := lines.filterMap fun l =>
    (l.points.find? (·.period == last)).map fun p =>
      ({ label := l.name, value := p.v, decimals := 1, unit := "%" } : Stat)
  let total := latest.foldl (· + ·.value) 0
  if total > 100.05 then
    Calc.note (tr s!"Some institutes do not list every party separately and count it under Others, \
      while others list it: each party's average is over the polls that list it, so the shares \
      of {last} add up to {formatNumber total 1}%."
      s!"Manche Institute führen nicht jede Partei einzeln auf und zählen sie unter Sonstige, \
      während andere sie aufführen: Der Durchschnitt jeder Partei ist der über die Umfragen, die \
      sie aufführen, sodass die Anteile des Monats {(month.map periodDe).getD ""} zusammen \
      {formatNumberIn .de total 1} % ergeben.")
  return { title := (tr "Polls for the Bundestag" "Umfragen zur Bundestagswahl").get l,
           kind := .line, decimals := 1,
           yUnit := (tr "% of the vote" "% der Stimmen").get l,
           lines, stats := latest.qsort (·.value > ·.value) }

/-- The month of the latest average of polls: `2026-10`, in German `10/2026`. -/
def lastPoll : Calc Quantity := do
  let p ← Calc.need "polls" (pollMonth (← pollSeries))
  Calc.step (tr "Took the month of the latest average of polls."
    "Den Monat des letzten Durchschnitts der Umfragen genommen.")
  return { value := p.year.toFloat,
           text := (tr (toString p) (periodDe p)).get (← Calc.locale) }

def afdMove : Calc Quantity := moveSinceStart "poll-afd" "%"
def unionMove : Calc Quantity := moveSinceStart "poll-cdu-csu" "%"

/-! ## Crime -/

def homicide : Calc Figure := do
  let f ← chart (tr "Homicide" "Tötungsdelikte") #[("homicide-rate", tr "Homicide rate" "Tötungsrate")]
    2 (latest := false)
  let l := f.lines[0]!
  let stat (p : LinePoint) : Stat := { label := p.period, value := p.v, decimals := 2 }
  return { f with stats := (#[l.points[0]?, l.points.back?].filterMap id).map stat }

def homicideMove : Calc Quantity := move "homicide-rate" (decimals := some 2)
def burglaryMove : Calc Quantity := move "recorded-burglary"
def theftMove : Calc Quantity := move "recorded-theft" (decimals := some 0)
def assaultMove : Calc Quantity := move "recorded-assault"
def sexualMove : Calc Quantity := move "recorded-sexual-violence"

/-- The law that widened the offences against sexual self-determination ("no means no", § 177 of
the criminal code), in the Federal Law Gazette. -/
def sexualReformLaw : Link :=
  { label := "Fünfzigstes Gesetz zur Änderung des Strafgesetzbuches – Verbesserung des Schutzes \
      der sexuellen Selbstbestimmung, 4 November 2016, BGBl. I 2016 p. 2460",
    url := "https://www.bgbl.de/xaver/bgbl/start.xav?startbk=Bundesanzeiger_BGBl&jumpTo=bgbl116s2460.pdf" }

/-- The label of the law in German. -/
def sexualReformLawDe : String :=
  "Fünfzigstes Gesetz zur Änderung des Strafgesetzbuches – Verbesserung des Schutzes der \
  sexuellen Selbstbestimmung vom 4. November 2016, BGBl. I 2016 S. 2460"

/-- The year the law on sexual offences was widened. -/
def sexualReform : Calc Quantity := do
  Calc.citeText (tr sexualReformLaw.label sexualReformLawDe) sexualReformLaw.url
  Calc.step (tr "Took the year of the law from the Federal Law Gazette."
    "Das Jahr des Gesetzes aus dem Bundesgesetzblatt genommen.")
  return yearQuantity 2016

def crimeTable : Calc Figure :=
  Calc.latestTable (tr "Offences recorded by the police" "Von der Polizei erfasste Straftaten") focus
    #["recorded-assault", "recorded-sexual-violence", "recorded-robbery", "recorded-burglary",
      "recorded-theft", "recorded-fraud", "recorded-cybercrime"]

/-! ## Limits -/

/-- The Eurostat series of the analysis. -/
def eurostatSeries : Array String :=
  #["business-birth-rate", "business-survival-3y", "business-survival-5y", "business-births",
    "economic-sentiment", "industry-confidence", "services-confidence", "consumer-confidence",
    "pisa-low-maths", "pisa-low-reading", "pisa-low-science", "early-leavers", "neet-rate",
    "tertiary-attainment", "recorded-assault", "recorded-sexual-violence", "recorded-robbery",
    "recorded-burglary", "recorded-theft", "recorded-fraud", "recorded-cybercrime"]

/-- How many of the Eurostat series have a break in their last ten years. -/
def breakCount : Calc Quantity := do
  let found ← eurostatSeries.filterMapM (Calc.series? focus)
  Calc.step (tr "Counted the series with an observation flagged as a break (b) in the ten years to \
    their latest observation."
    "Die Reihen gezählt, die in den zehn Jahren bis zu ihrer letzten Beobachtung eine als Bruch \
    gekennzeichnete Beobachtung (b) haben.")
  let broken := found.filter fun s => match s.observations.back? with
    | some o => !(s.breaksBetween (o.period.yearsBefore 10) o.period).isEmpty
    | none => false
  return { value := broken.size.toFloat,
           text := (tr s!"{broken.size} of the {found.size}" s!"{broken.size} der {found.size}").get
             (← Calc.locale) }

/-! ## The answer -/

/-- Whether a change counts as an improvement, by the direction the catalog gives the indicator
(`polarity`): `none` for an indicator with no better direction, or a change that rounds to zero. -/
def improved (p : Polarity) (change : Float) (decimals : Nat) : Option Bool :=
  if (change.abs * (10 : Float) ^ decimals.toFloat).round == 0 then none
  else match p with
    | .neutral => none
    | .higherIsBetter => some (change > 0)
    | .lowerIsBetter => some (change < 0)

def polarityText : Polarity → String
  | .higherIsBetter => "higher is better"
  | .lowerIsBetter => "lower is better"
  | .neutral => "neither direction is better"

def polarityTextDe : Polarity → String
  | .higherIsBetter => "höher ist besser"
  | .lowerIsBetter => "niedriger ist besser"
  | .neutral => "keine Richtung ist besser"

/-- The one-sentence answer, from the trends that got better, those that got worse and those
counted neither way. -/
def answerText (better worse neither : Array String) : String :=
  let main := match better.isEmpty, worse.isEmpty with
    | false, false => s!"The trends do not point the same way: {wordList better} got better, \
        while {wordList worse} got worse."
    | false, true => s!"The trends point the same way: {wordList better} got better."
    | true, false => s!"The trends point the same way: {wordList worse} got worse."
    | true, true => "None of the trends counts as better or worse."
  if neither.isEmpty then main
  else main ++ s!" Not counted either way: {wordList neither}."

/-- The answer in German, with the verb in the number of its subjects. -/
def answerTextDe (better worse neither : Array String) : String :=
  let verb (xs : Array String) (one many : String) := if xs.size == 1 then one else many
  let improved := s!"{wordListIn .de better} {verb better "verbesserte" "verbesserten"} sich"
  let worsened := s!"{wordListIn .de worse} {verb worse "verschlechterte" "verschlechterten"} sich"
  let main := match better.isEmpty, worse.isEmpty with
    | false, false => s!"Die Trends weisen nicht in dieselbe Richtung: {improved.capitalize}; \
        dagegen {verb worse "verschlechterte" "verschlechterten"} sich {wordListIn .de worse}."
    | false, true => s!"Die Trends weisen in dieselbe Richtung: {improved.capitalize}."
    | true, false => s!"Die Trends weisen in dieselbe Richtung: {worsened.capitalize}."
    | true, true => "Keiner der Trends zählt als Verbesserung oder Verschlechterung."
  if neither.isEmpty then main
  else main ++ s!" Weder als Verbesserung noch als Verschlechterung gezählt: \
    {wordListIn .de neither}."

/-- The trends the closing weighs, by indicator, with their names in the answer and how each
moved. The share of new businesses is left out: its change crosses breaks in the series. -/
def closingTrends : Array (String × LText × Calc Quantity) :=
  #[("pisa-low-maths", tr "the share of 15-year-olds below the basic level in mathematics"
        "der Anteil der 15-Jährigen unter dem Mindestniveau in Mathematik", lowMathsMove),
    ("tertiary-attainment", tr "the share of young adults with higher education"
        "der Anteil der jungen Erwachsenen mit tertiärem Abschluss", tertiaryMove),
    ("electoral-democracy", tr "V-Dem's electoral democracy index"
        "der Index der elektoralen Demokratie von V-Dem", electoralMove),
    ("corruption-perceptions", tr "the index of perceived corruption, where higher means cleaner"
        "der Index der wahrgenommenen Korruption, bei dem höher sauberer bedeutet", cpiMove),
    ("recorded-burglary", tr "recorded burglaries" "die polizeilich erfassten Wohnungseinbrüche",
      burglaryMove),
    ("recorded-assault", tr "recorded serious assaults"
        "die polizeilich erfassten gefährlichen und schweren Körperverletzungen", assaultMove),
    ("homicide-rate", tr "the homicide rate" "die Tötungsrate", homicideMove),
    ("poll-afd", tr "the AfD's share in the polls" "der Anteil der AfD in den Umfragen", afdMove)]

/-- The answer to the question, computed from how the trends moved and which direction the
catalog counts as better for each. -/
def trendAnswer : Calc Quantity := do
  let l ← Calc.locale
  let mut better := #[]
  let mut worse := #[]
  let mut neither := #[]
  for (id, name, q) in closingTrends do
    let ind ← Calc.need s!"indicator {id}" (Catalog.indicator? id)
    let named := match l with
      | .en => s!"{name.en} ({polarityText ind.polarity})"
      | .de => s!"{name.de} ({polarityTextDe ind.polarity})"
    let r ← q
    match improved ind.polarity r.value r.decimals with
    | some true => better := better.push named
    | some false => worse := worse.push named
    | none => neither := neither.push named
  Calc.step (tr "Counted each change as better or worse by the direction the catalog gives the \
    indicator, and set aside those without a better direction."
    "Jede Veränderung nach der Richtung, die der Katalog dem Indikator gibt, als Verbesserung \
    oder Verschlechterung gezählt und die ohne bessere Richtung beiseitegelassen.")
  return { value := better.size.toFloat,
           text := match l with
             | .en => answerText better worse neither
             | .de => answerTextDe better worse neither }

/-- The years in which Eurostat marks a break in the share of new businesses, in the ten years to
its latest observation. -/
def birthRateBreaks : Calc Quantity := tenYearBreaks #["business-birth-rate"]

end Polity.Analyses.Society

open Polity Polity.Doc Polity.Analyses.Society

-- The analysis in German: the same values and figures as the English `doc` below, which, written
-- with `#doc`, has to end the file.
#docs (Analysis) Polity.Analyses.Society.docDe "Staat und Gesellschaft" :=
:::::::
%%%
slug := "society"
date := "2026-12-18"
summary := "Wie sich Deutschland in zehn Jahren bei Unternehmensgründungen, Schulbildung, demokratischen Institutionen und polizeilich erfasster Kriminalität verändert hat, wo die Wähler heute stehen und ob die Trends in dieselbe Richtung weisen."
tags := #["Gesellschaft", "Unternehmen", "Bildung", "Demokratie", "Umfragen", "Kriminalität", "Deutschland"]
%%%

Wie hat sich Deutschland in den letzten zehn Jahren verändert: wie viele Unternehmen gegründet werden, was seine Schüler können, wie frei seine Wahlen und seine Presse sind und welche Straftaten die Polizei erfasst? Und weisen diese Trends in dieselbe Richtung? Daneben zeigen die Umfragen, wo die Wähler heute stehen.

Nur Deutschland, ohne Vergleich mit anderen Ländern. Jede Abbildung beginnt mit dem ersten Jahr ihrer Reihe, die Unternehmens- und Verbraucherumfragen mit {value confidenceFrom}[] und die Demokratiewerte mit {value democracyFrom}[]. Jeder Vergleich über zehn Jahre bezieht sich auf dasselbe Jahr oder denselben Monat zehn Jahre vor der letzten Beobachtung.

# Werden so viele Unternehmen gegründet wie vor zehn Jahren?
%%%
anchor := "do-as-many-businesses-start-as-ten-years-ago"
%%%

Der Anteil neuer Unternehmen an allen aktiven {value birthMove}[], und der Anteil der Unternehmen, die drei Jahre nach ihrer Gründung noch aktiv sind, {value survival3Move}[]. Eurostat kennzeichnet in diesen beiden Reihen Brüche {value birthBreaks}[], sodass keine der beiden Veränderungen für bare Münze genommen werden kann. Der Indikator der wirtschaftlichen Einschätzung der Europäischen Kommission {value sentimentMove}[] und liegt damit {value sentimentSide}[] seinem langjährigen Durchschnitt von 100.

:::figure businesses
Im Jahr gegründete Unternehmen als Anteil an allen aktiven und der Anteil der drei und der fünf Jahre zuvor gegründeten, die noch aktiv sind. Eurostat kennzeichnet Brüche {value businessBreaks}[]. Die Dreijahres-Überlebensrate fehlt für {value survivalGap}[], und ihr Wert nach der Lücke ist mit früheren Jahren nicht vergleichbar; die Fünfjahresrate stammt aus der älteren Tabelle der Unternehmensdemografie von Eurostat und endet {value survival5Last}[].
:::

:::figure businessTable
Die Zahl der Unternehmensgründungen und der Indikator der wirtschaftlichen Einschätzung der Europäischen Kommission, verglichen mit demselben Jahr oder, beim Monatsindikator, demselben Monat zehn Jahre zuvor. Eurostat kennzeichnet in der Zahl der Gründungen Brüche zwischen den beiden verglichenen Jahren: siehe die Anmerkungen.
:::

:::figure confidence
Positive minus negative Antworten in den monatlichen Umfragen der Europäischen Kommission, saisonbereinigt: Über null sind mehr Antworten positiv als negativ. Jeder Saldo hat seinen eigenen langjährigen Durchschnitt, der nicht null sein muss; der Indikator der wirtschaftlichen Einschätzung in der Tabelle ist so skaliert, dass 100 dieser Durchschnitt ist. In Deutschland führt das ifo Institut die Unternehmensumfragen durch.
:::

# Lernen die Schüler weniger?
%%%
anchor := "do-pupils-learn-less"
%%%

Der Anteil der 15-Jährigen unter dem Mindestniveau bei PISA {value lowMathsMove}[] in Mathematik, {value lowReadingMove}[] im Lesen und {value lowScienceMove}[] in den Naturwissenschaften. Die Durchschnittspunktzahl in Mathematik {value pisaMathsMove}[]. Der Anteil der jungen Erwachsenen mit tertiärem Abschluss {value tertiaryMove}[], und der Anteil der frühen Schul- und Ausbildungsabgänger {value earlyMove}[]. Beide stammen aus der Arbeitskräfteerhebung, in der Eurostat Brüche {value schoolBreaks}[] kennzeichnet.

:::figure pisa
Durchschnittliche Punktzahlen der 15-Jährigen in den PISA-Tests der OECD (Programme for International Student Assessment). Die Runden finden {value pisaRounds}[]. {value pisaVintage}[]
:::

:::figure pisaLow
Anteil der 15-Jährigen unter dem Mindestniveau bei PISA: Sie können das Gelernte in einfachen Alltagsaufgaben nicht anwenden. In den zehn Jahren bis zur letzten Runde kennzeichnet Eurostat in mindestens einem Fach einen Bruch {value pisaLowBreaks}[].
:::

:::figure educationTable
Junge Menschen, die die Schule früh verlassen haben, junge Menschen weder in Beschäftigung noch in Bildung oder Ausbildung, und der Anteil der 25- bis 34-Jährigen mit tertiärem Abschluss, einschließlich Meister- und Technikerabschlüssen. Eurostat kennzeichnet in diesen Reihen Brüche zwischen den beiden verglichenen Jahren, wie die Anmerkungen aufführen.
:::

# Sind Wahlen und Presse so frei wie zuvor?
%%%
anchor := "are-elections-and-the-press-as-free-as-before"
%%%

V-Dem (Varieties of Democracy, ein Projekt der Universität Göteborg) lässt jedes Land von Fachleuten bewerten. Sein Index der elektoralen Demokratie {value electoralMove}[], und sein Index der liberalen Demokratie {value liberalMove}[]. Der Korruptionswahrnehmungsindex von Transparency International, bei dem höher sauberer bedeutet, {value cpiMove}[]. Der Wert der Pressefreiheit von Reporter ohne Grenzen, vergleichbar erst seit der Änderung der Methode {value pressFrom}[], {value pressMove}[].

:::figure democracy
Die Werte von V-Dem von 0 bis 1, aus den Urteilen von Fachleuten für jedes Land. Elektorale Demokratie heißt freie und faire Wahlen, mit der Freiheit, sich zu organisieren und sich zu äußern; die liberale Demokratie fügt bürgerliche Freiheiten, Rechtsstaatlichkeit und Grenzen der Regierungsmacht hinzu. Von {value westGermanyYears}[] sind die Werte die Westdeutschlands, das V-Dem getrennt von Deutschland als Ganzem bewertet. Für {value democracyGap}[] gibt es keine Werte, und die Linien sind dort unterbrochen.
:::

:::figure press
Der Wert von Reporter ohne Grenzen von 0 bis 100 (ein höherer Wert bedeutet mehr Freiheit), und sein Wert für die Sicherheit von Journalisten: Angriffe, Drohungen, Festnahmen und wie gut der Staat sie schützt. Vergleichbar ab {value pressFrom}[], als sich die Methode änderte.
:::

:::figure democracyTable
Der Korruptionswahrnehmungsindex von Transparency International und die Beteiligung an Wahlen zum nationalen Parlament.
:::

# Wie wollen die Menschen wählen?
%%%
anchor := "how-do-people-mean-to-vote"
%%%

Umfragen zeigen, wie die Menschen zum jeweiligen Zeitpunkt wählen wollen, nicht, wie sie wählen werden. Die Umfrageinstitute unterscheiden sich in ihrer Methode. Die Abbildung zeigt den Monatsdurchschnitt aller veröffentlichten Umfragen, in dem Institute, die mehr Umfragen veröffentlichen, mehr Gewicht haben. Die Werte unter dem Titel sind der Durchschnitt der Umfragen des Monats {value lastPoll}[]. Der Anteil der AfD {value afdMove}[] und der der CDU/CSU {value unionMove}[], jeweils vom ersten gezeigten Monat an.

:::figure polls
Der Anteil jeder Partei in veröffentlichten Umfragen zur nächsten Bundestagswahl, gemittelt über alle Umfragen eines Monats. Manche Institute zählen eine Partei unter „Sonstige“, die andere Institute gesondert aufführen, sodass die Anteile eines Monats nicht 100 % ergeben müssen: siehe die Anmerkungen.
:::

# Gibt es mehr Kriminalität?
%%%
anchor := "is-there-more-crime"
%%%

Die Tötungsrate je 100.000 Einwohner {value homicideMove}[]. Unter den Straftaten, die die Polizei erfasst: Die Zahl der Wohnungseinbrüche je 100.000 Einwohner {value burglaryMove}[], die der Diebstähle {value theftMove}[]. Die Zahl der schweren Körperverletzungen {value assaultMove}[] und die der Fälle sexueller Gewalt {value sexualMove}[]; das Sexualstrafrecht wurde {value sexualReform}[] erweitert, sodass mehr Handlungen zählen.

:::figure homicide
Opfer vorsätzlicher Tötungsdelikte je 100.000 Einwohner, vom Büro der Vereinten Nationen für Drogen- und Verbrechensbekämpfung: das am besten vergleichbare Maß der Gewaltkriminalität, weil eine Tötung selten unerfasst bleibt.
:::

Die erfasste Kriminalität hängt davon ab, was die Menschen anzeigen und wie die Polizei zählt, nicht nur davon, was geschieht: Eine Kampagne oder ein neues Gesetz kann sie erhöhen, ohne dass es mehr Straftaten gibt.

:::figure crimeTable
Von der Polizei erfasste Straftaten je 100.000 Einwohner.
:::

# Was das zeigt und was nicht
%%%
anchor := "what-this-shows-and-what-it-does-not"
%%%

{value trendAnswer}[]

In der Schulbildung: Der Anteil der 15-Jährigen unter dem Mindestniveau in Mathematik {value lowMathsMove}[], der Anteil der jungen Erwachsenen mit tertiärem Abschluss dagegen {value tertiaryMove}[]. Der Index der elektoralen Demokratie von V-Dem {value electoralMove}[], und der Index der wahrgenommenen Korruption {value cpiMove}[]. Bei der erfassten Kriminalität: Die Zahl der Wohnungseinbrüche {value burglaryMove}[], die der schweren Körperverletzungen dagegen {value assaultMove}[]; die Tötungsrate {value homicideMove}[]. In den Umfragen: Der Anteil der AfD {value afdMove}[]. Der Anteil neuer Unternehmen {value birthMove}[], doch Eurostat kennzeichnet in dieser Reihe Brüche {value birthRateBreaks}[], weshalb die Veränderung bei den Trends nicht mitzählt.

Die Abbildungen zeigen, was sich verändert hat, nicht warum, und für sie gelten diese Grenzen. Brüche: Eurostat kennzeichnet in {value breakCount}[] hier verwendeten Eurostat-Reihen einen Bruch in den letzten zehn Jahren, durch neue Erhebungen und neue Quellen, sodass eine Veränderung über sie hinweg das Geschehen mit der Art der Zählung vermischt. Die erfasste Kriminalität folgt dem Gesetz und der Bereitschaft, Anzeige zu erstatten: Die Zahl der erfassten Fälle sexueller Gewalt {value sexualMove}[], und das Gesetz wurde {value sexualReform}[] erweitert, sodass mehr Handlungen zählen als zuvor. Umfragen sind Momentaufnahmen von Absichten, gemittelt über Institute, die kleine Parteien unterschiedlich zählen. Und Deutschland wird allein gezeigt: Ob eine Veränderung eine deutsche Besonderheit ist oder die Nachbarn sie teilen, lässt sich diesen Zahlen nicht entnehmen.
:::::::

def Polity.Analyses.Society.doc : Verso.Doc.VersoDoc Analysis := #doc (Analysis) "State and society" =>
%%%
slug := "society"
date := "2026-12-18"
summary := "How Germany has changed over ten years in business formation, schooling, democratic institutions and recorded crime, where voters stand now, and whether the trends point the same way."
tags := #["society", "business", "education", "democracy", "polls", "crime", "Germany"]
%%%

How has Germany changed over the last ten years in how many businesses start, what its pupils can do, how free its elections and its press are, and what crime the police record, and do these trends point the same way? Beside them, the polls show where voters stand now.

Germany only, with no comparison with other countries. Each figure starts at the first year of its series, the business and consumer surveys at {value confidenceFrom}[] and the democracy scores at {value democracyFrom}[]. Each comparison over ten years is with the same year, or the same month, ten years before the latest observation.

# Do as many businesses start as ten years ago?

The share of new businesses among all active ones {value birthMove}[], and the share of businesses still active three years after their start {value survival3Move}[]. Eurostat marks breaks in these two series in {value birthBreaks}[], so neither change can be taken at face value. The European Commission's economic sentiment indicator {value sentimentMove}[], {value sentimentSide}[] its long-run average of 100.

:::figure businesses
Businesses started each year as a share of all active ones, and the share of those started three and five years before that are still active. Eurostat marks breaks in {value businessBreaks}[]. The three-year survival rate is missing for {value survivalGap}[], and its value after the gap is not comparable with earlier years; the five-year rate comes from Eurostat's older business-demography table and ends in {value survival5Last}[].
:::

:::figure businessTable
The number of businesses started, and the European Commission's economic sentiment indicator, compared with the same year, or for the monthly indicator the same month, ten years before. Eurostat marks breaks between the two years compared in the number of businesses started: see the notes.
:::

:::figure confidence
Positive answers minus negative ones in the European Commission's monthly surveys, adjusted for the time of year: above zero, more answers are positive than negative. Each balance has its own long-run average, which need not be zero; the economic sentiment indicator in the table is scaled so that 100 is that average. In Germany the ifo Institute runs the business surveys.
:::

# Do pupils learn less?

The share of 15-year-olds below the basic level in PISA {value lowMathsMove}[] in mathematics, {value lowReadingMove}[] in reading and {value lowScienceMove}[] in science. The mean score in mathematics {value pisaMathsMove}[]. Among young adults, the share with higher education {value tertiaryMove}[], and the share of early leavers from education {value earlyMove}[]. Both come from the labour force survey, in which Eurostat marks breaks in {value schoolBreaks}[].

:::figure pisa
Average scores of 15-year-olds in the OECD's PISA tests (Programme for International Student Assessment), held {value pisaRounds}[]. {value pisaVintage}[]
:::

:::figure pisaLow
Share of 15-year-olds below the basic level in PISA: they cannot use what they have learnt in simple everyday tasks. Within the ten years to the latest round, Eurostat marks a break in at least one subject in {value pisaLowBreaks}[].
:::

:::figure educationTable
Young people who left school early, young people neither in work nor in education or training, and the share of 25- to 34-year-olds with higher education, including master craftsman's and technician's certificates. Eurostat marks breaks in these series between the two years compared, as the notes list.
:::

# Are elections and the press as free as before?

V-Dem (Varieties of Democracy, a project at the University of Gothenburg) asks experts to score each country. Its electoral democracy index {value electoralMove}[], and its liberal democracy index {value liberalMove}[]. Transparency International's index of perceived corruption, where higher means cleaner, {value cpiMove}[]. Reporters Without Borders' score of press freedom, comparable only since its method changed in {value pressFrom}[], {value pressMove}[].

:::figure democracy
V-Dem's scores from 0 to 1, from the judgements of experts on each country. Electoral democracy means free and fair elections, with freedom to organise and to speak; liberal democracy adds civil liberties, the rule of law and limits on the government. From {value westGermanyYears}[], the scores are those of West Germany, which V-Dem scores apart from Germany as a whole. There are no scores for {value democracyGap}[], and the lines are broken there.
:::

:::figure press
Reporters Without Borders' score from 0 to 100, higher is freer, and its score for the safety of journalists: attacks, threats, arrests and how well the state protects them. Comparable from {value pressFrom}[], when the method changed.
:::

:::figure democracyTable
Transparency International's index of perceived corruption, and the turnout at elections to the national parliament.
:::

# How do people mean to vote?

Polls show how people mean to vote at the time, not how they will vote. Polling firms differ in method. The figure shows the monthly average of all published polls, in which institutes that publish more polls weigh more. The figures under the title are the average of the polls in {value lastPoll}[]. Since the first month shown, the AfD's share {value afdMove}[], and that of the CDU/CSU {value unionMove}[].

:::figure polls
Each party's share in published polls for the next Bundestag election, averaged over all polls in a month. Some institutes count a party under Others that other institutes list, so the shares of a month need not add up to 100%: see the notes.
:::

# Is there more crime?

The homicide rate {value homicideMove}[] per 100,000 people. Of the offences the police record, burglaries per 100,000 people {value burglaryMove}[] and thefts {value theftMove}[]. Serious assaults {value assaultMove}[], and sexual violence {value sexualMove}[]; the law on sexual offences was widened in {value sexualReform}[], so that more acts count.

:::figure homicide
Victims of intentional homicide per 100,000 people, from the UN Office on Drugs and Crime: the best measure of violent crime to compare, because a killing is rarely left unrecorded.
:::

Recorded crime depends on what people report and how the police count it, not only on what happens: a campaign or a new law can raise it with no more crime.

:::figure crimeTable
Offences the police recorded per 100,000 people.
:::

# What this shows, and what it does not

{value trendAnswer}[]

In schooling, the share of 15-year-olds below the basic level in mathematics {value lowMathsMove}[], while the share of young adults with higher education {value tertiaryMove}[]. V-Dem's electoral democracy index {value electoralMove}[] and the index of perceived corruption {value cpiMove}[]. Of recorded crime, burglaries {value burglaryMove}[], while serious assaults {value assaultMove}[]; the homicide rate {value homicideMove}[]. In the polls, the AfD's share {value afdMove}[]. The share of new businesses {value birthMove}[], but Eurostat marks breaks in that series in {value birthRateBreaks}[], so the change is left out of the trends.

The figures show what changed, not why, and these limits weigh on them. Breaks: Eurostat marks a break in the last ten years in {value breakCount}[] Eurostat series used here, from new surveys and new sources, so a change across them mixes what happened with how it was counted. Recorded crime follows the law and the willingness to report: recorded sexual violence {value sexualMove}[], and the law was widened in {value sexualReform}[], so more acts count than before. Polls are snapshots of intentions, averaged over institutes that count small parties differently. And Germany is shown alone: whether a change is German or shared by its neighbours cannot be told from these figures.
