import ConstitutiveCircularity.Foundation.PairTotalization
import ConstitutiveCircularity.Segmented.Regime

/-! The segmented boundary generator supplies a positively separated pair. -/

set_option autoImplicit false

namespace AbstractSegmentedTurning

open ConstitutiveSearch.ConstitutiveReconstruction

universe uCarrier uExtension uCode

namespace BoundaryGenerator

def separatedPair
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (generator : BoundaryGenerator Carrier Extension) :
    SeparatedPair Carrier where
  left := generator.boundary
  right := generator.continuation
  distinct same := generator.continuation_ne_boundary same.symm

theorem rejectExactPairTotalization
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (generator : BoundaryGenerator Carrier Extension)
    {Code : Type uCode} :
    ExactPairTotalization generator.boundary generator.continuation Code →
      False :=
  generator.separatedPair.rejectExactPairTotalization

end BoundaryGenerator
end AbstractSegmentedTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms AbstractSegmentedTurning.BoundaryGenerator.separatedPair
#print axioms AbstractSegmentedTurning.BoundaryGenerator.rejectExactPairTotalization
/- AXIOM_AUDIT_END -/
