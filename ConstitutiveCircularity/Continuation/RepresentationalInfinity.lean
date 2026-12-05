import ConstitutiveCircularity.Continuation.FiniteCarrierPresentationBridge
import ConstitutiveCircularity.Continuation.Reconstruction.GeneralContract

/-!
# Contract-relative representational infinity

A memory type is representationally infinite for a contract when no positive
finite presentation of that memory can support an exact realization.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Reconstruction

open ConstitutiveReconstruction

universe uSource uInput uMemory uEvent uObservation uAllow

variable {Source : Type uSource} {Input : Type uInput}
  {Memory : Type uMemory} {Event : Type uEvent}
  {Observation : Type uObservation}
  {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
    Source Input Event Observation}

def RepresentationallyInfiniteAt
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (Memory : Type uMemory) : Prop :=
  ExactFiniteCarrierPresentation Memory →
    ExactRealization contract Memory → False

namespace RepresentationallyInfiniteAt

theorem ofCountableFutureSeparation
    (separation : CountableFutureSeparation contract)
    (Memory : Type uMemory) :
    RepresentationallyInfiniteAt contract Memory := by
  intro finite realization
  exact separation.noFiniteExactMemory
    (finiteMemoryOfCarrier finite) realization

theorem rejectFiniteMemoryPresentation
    (separation : CountableFutureSeparation contract)
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization contract Memory → False :=
  separation.noFiniteExactMemory finite

theorem rejectExactFiniteCarrierPresentation
    (separation : CountableFutureSeparation contract)
    (finite : ExactFiniteCarrierPresentation Memory) :
    ExactRealization contract Memory → False :=
  separation.noFiniteExactMemory (finiteMemoryOfCarrier finite)

end RepresentationallyInfiniteAt
end Reconstruction
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationallyInfiniteAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationallyInfiniteAt.ofCountableFutureSeparation
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationallyInfiniteAt.rejectFiniteMemoryPresentation
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.RepresentationallyInfiniteAt.rejectExactFiniteCarrierPresentation
/- AXIOM_AUDIT_END -/
