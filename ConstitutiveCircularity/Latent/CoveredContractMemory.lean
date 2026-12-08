import ConstitutiveCircularity.Latent.BehavioralMinimality
import ConstitutiveCircularity.Latent.CoveredExactMemory

/-! Covered contract memory combines independent minimality and positive coverage. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure CoveredContractMemory
    (coverage : Coverage contract)
    (Memory : Type u) where
  minimality : BehavioralMinimality contract Memory
  covered : CoveredExactMemory coverage minimality.realization

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredContractMemory
/- AXIOM_AUDIT_END -/
