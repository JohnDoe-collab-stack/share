import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Latent.BehavioralPresentation

/-! Admission witnesses are presented exactly over behavioral memory. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure AdmissionPresentation
    (behavior : BehavioralPresentation contract Memory) where
  Allow : Memory → Input → Type u
  decision : (memory : Memory) → (input : Input) →
    PSum (Allow memory input) (Allow memory input → False)
  transport : (source : Source) → (input : Input) →
    ExactTypeTransport
      (contract.Allow source input)
      (Allow (behavior.project source) input)

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.AdmissionPresentation
/- AXIOM_AUDIT_END -/
