import Polity.Site
import Polity.Analyses.Pensions
import Polity.Analyses.Crises
import Polity.Analyses.Society
import Polity.Analyses.LivingStandards
import Polity.Analyses.ThenAndNow
import Polity.Analyses.Reforms
import Polity.Analyses.Health
import Polity.Analyses.AiLabour
import Polity.Analyses.PensionCalculator

/-!
# The analyses

Every analysis the website publishes. A new one is a module under `Polity/Analyses/` whose last
declaration is its document, listed here.
-/

namespace Polity.Analyses

/-- The analyses, each with the file it is written in. -/
def all : Array Site.Entry := #[
  { doc := Pensions.doc.toPart, source := source% Pensions.doc },
  { doc := Crises.doc.toPart, source := source% Crises.doc },
  { doc := Society.doc.toPart, source := source% Society.doc },
  { doc := LivingStandards.doc.toPart, source := source% LivingStandards.doc },
  { doc := ThenAndNow.doc.toPart, source := source% ThenAndNow.doc },
  { doc := Reforms.doc.toPart, source := source% Reforms.doc },
  { doc := Health.doc.toPart, source := source% Health.doc },
  { doc := AiLabour.doc.toPart, source := source% AiLabour.doc },
  { doc := PensionCalculator.doc.toPart, source := source% PensionCalculator.doc }] ++ Reforms.pages

end Polity.Analyses
