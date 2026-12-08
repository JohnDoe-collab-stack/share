import ConstitutiveCircularity.Latent.ContractMemoryProjection

/-! The projected branch constructs both forgetful maps into its common target. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure ProjectedContractAbstraction (coverage : Coverage contract) where
  LeftMemory : Type u
  RightMemory : Type u
  ContractMemory : Type u
  leftRealization : ExactRealization contract LeftMemory
  rightRealization : ExactRealization contract RightMemory
  leftCovered : CoveredExactMemory coverage leftRealization
  rightCovered : CoveredExactMemory coverage rightRealization
  target : BehavioralMinimality contract ContractMemory

def ProjectedContractAbstraction.leftProjection {coverage : Coverage contract}
    (abstraction : ProjectedContractAbstraction coverage) :
    ContractMemoryProjection abstraction.leftCovered abstraction.target :=
  ContractMemoryProjection.construct abstraction.leftCovered abstraction.target

def ProjectedContractAbstraction.rightProjection {coverage : Coverage contract}
    (abstraction : ProjectedContractAbstraction coverage) :
    ContractMemoryProjection abstraction.rightCovered abstraction.target :=
  ContractMemoryProjection.construct abstraction.rightCovered abstraction.target

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ProjectedContractAbstraction
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ProjectedContractAbstraction.leftProjection
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ProjectedContractAbstraction.rightProjection
/- AXIOM_AUDIT_END -/
