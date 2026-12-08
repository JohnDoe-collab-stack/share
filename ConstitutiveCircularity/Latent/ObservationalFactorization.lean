import ConstitutiveCircularity.Continuation.Minimality

/-! Every exact realization factors finite observations through its reduced memory. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

def observationalSignature
    (basis : FiniteFutureBasis contract)
    (realization : ExactRealization contract Memory)
    (memory : Memory) : List (Outcome Event Observation) :=
  evaluateTests realization.reduced basis.tests memory

theorem observationalSignature_project
    (basis : FiniteFutureBasis contract)
    (realization : ExactRealization contract Memory)
    (source : Source) :
    observationalSignature basis realization (realization.project source) =
      producedSignature basis source := by
  unfold observationalSignature producedSignature evaluateTests
  induction basis.tests with
  | nil => rfl
  | cons requests rest inductionHypothesis =>
      change
        realization.reduced.outcome (realization.project source) requests ::
            rest.map (realization.reduced.outcome (realization.project source)) =
          contract.outcome source requests :: rest.map (contract.outcome source)
      rw [(realization.outcome_exact source requests).symm]
      exact congrArg (List.cons _) inductionHypothesis

theorem observationalSignature_equal_of_memory_equal
    (basis : FiniteFutureBasis contract)
    (realization : ExactRealization contract Memory)
    {left right : Source}
    (same : realization.project left = realization.project right) :
    producedSignature basis left = producedSignature basis right := by
  calc
    producedSignature basis left =
        observationalSignature basis realization (realization.project left) :=
      (observationalSignature_project basis realization left).symm
    _ = observationalSignature basis realization (realization.project right) :=
      congrArg (observationalSignature basis realization) same
    _ = producedSignature basis right :=
      observationalSignature_project basis realization right

/-- Positive coverage makes the observational factorization pointwise unique. -/
theorem observationalSignature_unique
    (basis : FiniteFutureBasis contract)
    (realization : ExactRealization contract Memory)
    (cover : PositiveCoverage realization)
    (candidate : Memory → List (Outcome Event Observation))
    (candidate_project : (source : Source) →
      candidate (realization.project source) = producedSignature basis source)
    (memory : Memory) :
    candidate memory = observationalSignature basis realization memory := by
  let representative := cover.representative memory
  calc
    candidate memory = candidate (realization.project representative.1) :=
      congrArg candidate representative.2.symm
    _ = producedSignature basis representative.1 :=
      candidate_project representative.1
    _ = observationalSignature basis realization
          (realization.project representative.1) :=
      (observationalSignature_project basis realization representative.1).symm
    _ = observationalSignature basis realization memory :=
      congrArg (observationalSignature basis realization) representative.2

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.observationalSignature
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.observationalSignature_project
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.observationalSignature_equal_of_memory_equal
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.observationalSignature_unique
/- AXIOM_AUDIT_END -/
