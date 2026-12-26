# pension-contribution-rates.csv

- **Publisher:** `rate`: Bundesamt für Soziale Sicherung (BAS), with Wikipedia and sozialpolitik-aktuell.de (Universität Duisburg-Essen, from Deutsche Rentenversicherung Bund, "Rentenversicherung in Zeitreihen") as cross-checks. `bbg` and `average`: Bundesministerium der Justiz, the text of SGB VI on gesetze-im-internet.de. All retrieved 2026-12-26.
- **Table:** Columns: `year`, `rate`, `bbg`, `average`.
  - `rate`: the contribution rate (Beitragssatz) of the allgemeine Rentenversicherung (Arbeiter- und Angestelltenversicherung, not the knappschaftliche Rentenversicherung), in percent of gross pay. Employee and employer each pay half. It is the calendar-year average weighted by months. The rate changed within five years:
    - 1957: 11.0 % in Jan–Feb, 14.0 % from 1 March (13.5).
    - 1983: 18.0 % in Jan–Aug, 18.5 % from 1 September (18.1667).
    - 1985: 18.7 % in Jan–May, 19.2 % from 1 June (18.9917).
    - 1991: 18.7 % in Jan–Mar, 17.7 % from 1 April (17.95).
    - 1999: 20.3 % in Jan–Mar, 19.5 % from 1 April (19.7).

    The change points come from the BAS table "Beitragssätze zur gesetzlichen Rentenversicherung ab 1957" and the Wikipedia table "Entwicklung der Beitragssätze" (article "Beitragssatz"). They agree on every change point except the 1957 one. BAS lists 14.0 % "gültig ab 1. Juni 1957", but that is the date of the knappschaft reform (KnVNG). For the Arbeiter and Angestellte, Wikipedia gives 11.0 % to 28 Feb 1957 and 14.0 % from 1 March 1957. Anlage 3 SGB VI supports this: the contribution-class tables for Arbeiter and Angestellte end on 28.2.1957. With BAS's date, 1957 would be 12.75. The sozialpolitik-aktuell chart abbVIII43a (rates 1957–2026, year-end values) agrees with every year-end rate, including 18.6 % for 2018–2026.
  - `bbg`: the yearly Beitragsbemessungsgrenze of the allgemeine Rentenversicherung (West), from Anlage 2 SGB VI ("Jährliche Beitragsbemessungsgrenzen in Euro/DM/RM"). Anlage 2 gives DM up to 2001. These values are converted here at 1 € = 1.95583 DM and rounded to cents. From 2002 the values are euros as published. There were no changes within a year after 1952.
  - `average`: the Durchschnittsentgelt from Anlage 1 SGB VI ("Durchschnittsentgelt in Euro/DM/RM"). Anlage 1 also gives DM up to 2001, converted the same way. 2025 (50 493 €) and 2026 (51 944 €) are the provisional values (vorläufiges Durchschnittsentgelt, § 69 Abs. 2 Satz 1 Nr. 2 SGB VI), not final ones.
  - The ratio bbg/average does not depend on the DM conversion. It runs from 1.47 (1974) to 1.91 in 1957–2002, from 2.04 to 2.14 in 2003–2021 (BBG raised specially in 2003), and from 1.91 to 2.01 in 2022–2026.
- **URL:**
  - rate: https://www.bundesamtsozialesicherung.de/fileadmin/redaktion/Rentenversicherung/Beitraege/Beitragssaetze_ab_1957.pdf; https://de.wikipedia.org/wiki/Beitragssatz; https://www.sozialpolitik-aktuell.de/files/sozialpolitik-aktuell/_Politikfelder/Alter-Rente/Datensammlung/PDF-Dateien/abbVIII43a.pdf; for the 1957 date: https://www.gesetze-im-internet.de/sgb_6/anlage_3.html
  - bbg: https://www.gesetze-im-internet.de/sgb_6/anlage_2.html
  - average: https://www.gesetze-im-internet.de/sgb_6/anlage_1.html
- **Coverage:** 1957–2026, one row per year, for the former federal territory (West). The BBG (Ost) of Anlage 2a and the knappschaft rates are not included. `average` for 2025 and 2026 is provisional. `rate` for 2026 (18.6 %) is the rate in force; the rate has been 18.6 % since 1 January 2018.
- **Read by:** the pension calculator's model, `Polity/Models/PensionCalc`.
