import ConstitutiveCircularity.Latent.ContractMemoryEquivalence

/-! The equivalence branch constructs its equivalence from covered minimal memories. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure EquivalentContractAbstraction (coverage : Coverage contract) where
  LeftMemory : Type u
  RightMemory : Type u
  left : CoveredContractMemory coverage LeftMemory
  right : CoveredContractMemory coverage RightMemory

def EquivalentContractAbstraction.equivalence {coverage : Coverage contract}
    (abstraction : EquivalentContractAbstraction coverage) :
    ContractMemoryEquivalence abstraction.left abstraction.right :=
  ContractMemoryEquivalence.construct abstraction.left abstraction.right

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.EquivalentContractAbstraction
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.EquivalentContractAbstraction.equivalence
/- AXIOM_AUDIT_END -/
