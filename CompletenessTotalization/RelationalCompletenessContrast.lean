import CompletenessTotalization.RelationalTotalization

/-!
# Typed comparison of a complete and an obstructed regime

The two instances remain independently indexed.  The positive field is filled
from an already constructed totalization; `Nonempty` is not used to select or
manufacture one.
-/

set_option autoImplicit false

namespace CompletenessTotalization

universe uComplete uObstructed

/-- One complete instance and one obstructed instance of the same contract. -/
structure RelationalCompletenessContrast
    (CompleteJudgment : Type uComplete)
    (ObstructedJudgment : Type uObstructed)
    (CompleteDerivable : CompleteJudgment → Prop)
    (completeRegime : SemanticRegime CompleteJudgment)
    (ObstructedDerivable : ObstructedJudgment → Prop)
    (obstructedRegime : SemanticRegime ObstructedJudgment) : Type _ where
  completeCase :
    CompleteRelationalTotalization
      CompleteJudgment CompleteDerivable completeRegime
  obstructedCase :
    CompleteRelationalTotalization
      ObstructedJudgment ObstructedDerivable obstructedRegime → False

end CompletenessTotalization

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalization.RelationalCompletenessContrast
/- AXIOM_AUDIT_END -/
