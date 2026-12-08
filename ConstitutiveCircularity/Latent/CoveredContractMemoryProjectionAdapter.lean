import ConstitutiveCircularity.Latent.ProjectedContractAbstraction
import ConstitutiveCircularity.Latent.CoveredContractMemory

/-! Explicit conservative adapter from the former covered target bundle. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input FineMemory ContractMemory : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {fineRealization : ExactRealization contract FineMemory}

/-- A caller that already owns the stronger covered target bundle can use the
general projection by explicitly forgetting only the unused target coverage. -/
def ContractMemoryProjection.fromCoveredTarget
    (fine : CoveredExactMemory coverage fineRealization)
    (target : CoveredContractMemory coverage ContractMemory) :
    ContractMemoryProjection fine target.minimality :=
  ContractMemoryProjection.construct fine target.minimality

/-- The former covered target bundle remains an explicit construction path for
the projected common abstraction, without becoming a dependency of its core. -/
def ProjectedContractAbstraction.fromCoveredTarget
    {LeftMemory RightMemory : Type u}
    (leftRealization : ExactRealization contract LeftMemory)
    (rightRealization : ExactRealization contract RightMemory)
    (leftCovered : CoveredExactMemory coverage leftRealization)
    (rightCovered : CoveredExactMemory coverage rightRealization)
    (target : CoveredContractMemory coverage ContractMemory) :
    ProjectedContractAbstraction coverage where
  LeftMemory := LeftMemory
  RightMemory := RightMemory
  ContractMemory := ContractMemory
  leftRealization := leftRealization
  rightRealization := rightRealization
  leftCovered := leftCovered
  rightCovered := rightCovered
  target := target.minimality

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractMemoryProjection.fromCoveredTarget
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ProjectedContractAbstraction.fromCoveredTarget
/- AXIOM_AUDIT_END -/
