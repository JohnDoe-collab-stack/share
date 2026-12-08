import ConstitutiveCircularity.Continuation.EffectiveProjectionQuotient
import ConstitutiveCircularity.Latent.CoveredExactMemory

/-!
# Effective fiber presentation of a globally covered realization

`coverMemory` is converted once into the generic split-projection authority.
The effective presentation then consumes that authority without reading the
coverage field again.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Latent

universe u v

variable {Source Input Memory : Type u}
  {Event Observation : Type v}
  {contract : FutureContract Source Input Event Observation}
  {coverage : Coverage contract}
  {realization : ExactRealization contract Memory}

/-- Forget only the coverage proof retained by each covered source. -/
def CoveredExactMemory.splitProjection
    (covered : CoveredExactMemory coverage realization) :
    SplitProjection realization.project where
  representative := fun memory =>
    let representative := covered.coverMemory memory
    ⟨representative.1.1, representative.2⟩

/-- Specialize the generic split-projection presentation without rebuilding
any field or selecting another representative. -/
def CoveredExactMemory.effectiveProjectionQuotient
    (covered : CoveredExactMemory coverage realization) :
    ConstitutiveReconstruction.EffectiveQuotientPresentation
      Source (ProjectionFiberRelation realization.project) Memory :=
  _root_.ConstitutiveSearch.ContinuationSignatures.effectiveProjectionQuotient
    covered.splitProjection

end Latent
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredExactMemory.splitProjection
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredExactMemory.effectiveProjectionQuotient
/- AXIOM_AUDIT_END -/
