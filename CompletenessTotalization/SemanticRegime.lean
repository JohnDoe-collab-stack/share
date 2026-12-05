/-!
# Explicit semantic regimes

A semantic regime names the proposition used as semantic truth for each
judgment.  Derivability remains a separate parameter so that different
semantic regimes cannot be conflated by notation.
-/

set_option autoImplicit false

namespace CompletenessTotalization

universe uJudgment

/-- A named semantic interpretation of judgments. -/
structure SemanticRegime (Judgment : Type uJudgment) where
  Holds : Judgment → Prop

end CompletenessTotalization

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalization.SemanticRegime
/- AXIOM_AUDIT_END -/
