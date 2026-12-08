import ConstitutiveCircularity.Continuation.Reconstruction.HistoricalExactnessAdapter
import ConstitutiveCircularity.Continuation.RepresentationSufficiency
import ConstitutiveCircularity.Latent.BehavioralMinimality

/-!
# Foundation adapter for behavioral minimality

The latent behavioral realization is reused through the generic historical
adapter and certified as sufficient for its unchanged projection.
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

/-- The existing behavioral realization, viewed through the reconstructive
contract authority. -/
def BehavioralMinimality.reconstructionRealization
    (minimality : BehavioralMinimality contract Memory) :
    Reconstruction.ExactRealization
      (Reconstruction.contractOfHistorical contract) Memory :=
  Reconstruction.exactRealizationOfHistorical minimality.realization

/-- The behavioral projection has the representation authority already
carried by the exact realization; its projection is unchanged definitionally. -/
def BehavioralMinimality.representationSufficient
    (minimality : BehavioralMinimality contract Memory) :
    Reconstruction.RepresentationSufficient
      (Reconstruction.contractOfHistorical contract)
      minimality.realization.project where
  realization := minimality.reconstructionRealization
  project_exact := fun _source => rfl

end Latent
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.reconstructionRealization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.BehavioralMinimality.representationSufficient
/- AXIOM_AUDIT_END -/
