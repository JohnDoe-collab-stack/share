import ConstitutiveCircularity.Continuation.Behavior

/-! Positive source coverage is constituted before every neural interface. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}

structure Coverage (contract : FutureContract Source Input Event Observation) where
  Covered : Source → Type u
  nextCovered : (covered : Sigma Covered) → Input → Sigma Covered
  next_exact : (covered : Sigma Covered) → (input : Input) →
    (nextCovered covered input).1 = contract.next covered.1 input

abbrev CoveredSource {contract : FutureContract Source Input Event Observation}
    (coverage : Coverage contract) : Type u :=
  Sigma coverage.Covered

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Coverage
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredSource
/- AXIOM_AUDIT_END -/
