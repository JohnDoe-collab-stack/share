import CompletenessTotalization.ConstitutedRelationalTotalization
import CompletenessTotalization.RelationalCompletenessContrast

/-!
# Provenance-preserving completeness contrast

The complete branch stores the exact correspondence that constitutionally
precedes its computed totalization.  The obstructed branch keeps the original
rejection contract unchanged.
-/

set_option autoImplicit false

namespace CompletenessTotalization

universe uComplete uObstructed

/-- A complete case with retained provenance and an independently obstructed
    case of the same relational contract. -/
structure ConstitutedRelationalCompletenessContrast
    (CompleteJudgment : Type uComplete)
    (ObstructedJudgment : Type uObstructed)
    (CompleteDerivable : CompleteJudgment → Prop)
    (completeRegime : SemanticRegime CompleteJudgment)
    (ObstructedDerivable : ObstructedJudgment → Prop)
    (obstructedRegime : SemanticRegime ObstructedJudgment) : Type _ where
  completeCase :
    ConstitutedRelationalTotalization
      CompleteJudgment CompleteDerivable completeRegime
  obstructedCase :
    CompleteRelationalTotalization
      ObstructedJudgment ObstructedDerivable obstructedRegime → False

namespace ConstitutedRelationalCompletenessContrast

/-- Forget only the provenance layer, leaving the former contrast contract
    unchanged. -/
def eraseProvenance
    {CompleteJudgment : Type uComplete}
    {ObstructedJudgment : Type uObstructed}
    {CompleteDerivable : CompleteJudgment → Prop}
    {completeRegime : SemanticRegime CompleteJudgment}
    {ObstructedDerivable : ObstructedJudgment → Prop}
    {obstructedRegime : SemanticRegime ObstructedJudgment}
    (contrast :
      ConstitutedRelationalCompletenessContrast
        CompleteJudgment ObstructedJudgment
        CompleteDerivable completeRegime
        ObstructedDerivable obstructedRegime) :
    RelationalCompletenessContrast
      CompleteJudgment ObstructedJudgment
      CompleteDerivable completeRegime
      ObstructedDerivable obstructedRegime :=
  { completeCase := contrast.completeCase.asTotalization
    obstructedCase := contrast.obstructedCase }

end ConstitutedRelationalCompletenessContrast
end CompletenessTotalization

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalization.ConstitutedRelationalCompletenessContrast
#print axioms CompletenessTotalization.ConstitutedRelationalCompletenessContrast.eraseProvenance
/- AXIOM_AUDIT_END -/
