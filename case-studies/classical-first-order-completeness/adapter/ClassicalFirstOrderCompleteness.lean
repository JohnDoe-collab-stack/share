import ClassicalFirstOrderCompleteness.Soundness
import ClassicalFirstOrderCompleteness.FoundationCompleteness
import ClassicalFirstOrderCompleteness.GodelContrast
import ClassicalFirstOrderCompleteness.HeytingArithmeticContrast
import ClassicalFirstOrderCompleteness.Regression

/-!
# External classical first-order completeness

Public terminal aggregator for the isolated classical boundary.  The imports
follow the constitutive order: autonomous soundness, pinned exact
correspondence, terminal Gödel contrast, then regression checks.
-/

/- AXIOM_AUDIT_BEGIN -/
-- This aggregator owns no declaration; every imported declaration is audited
-- by the module returned by `Environment.getModuleIdxFor?`.
/- AXIOM_AUDIT_END -/
