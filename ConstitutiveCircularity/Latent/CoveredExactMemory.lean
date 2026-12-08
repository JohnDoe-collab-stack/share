import ConstitutiveCircularity.Continuation.Minimality
import ConstitutiveCircularity.Latent.Coverage

/-! Every memory value is covered by a positively supplied source. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure CoveredExactMemory
    (coverage : Coverage contract)
    (realization : ExactRealization contract Memory) where
  coverMemory : (memory : Memory) →
    { covered : CoveredSource coverage //
      realization.project covered.1 = memory }

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredExactMemory
/- AXIOM_AUDIT_END -/
