import ConstitutiveCircularity.Latent.Refinement

/-! Finite rollout exactness is derived by consuming reachability at every step. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {realization : ExactRealization contract Memory}
variable {dynamics : NeuralDynamics coverage ModelInput Latent}

theorem Refinement.run_exact
    (refinement : Refinement coverage realization dynamics)
    (latent : Latent)
    (reachable : ReachableLatent coverage dynamics latent)
    (inputs : List Input) :
    refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
        (refinement.abstract latent) inputs := by
  induction inputs generalizing latent with
  | nil => rfl
  | cons input rest inductionHypothesis =>
      calc
        refinement.abstract
            (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict latent
              (input :: rest)) =
          refinement.abstract
            (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
              (dynamics.predict latent input) rest) := rfl
        _ = ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
              (refinement.abstract (dynamics.predict latent input)) rest :=
          inductionHypothesis (dynamics.predict latent input) (reachable.step input)
        _ = ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
              (realization.reduced.next (refinement.abstract latent) input) rest :=
          congrArg
            (fun memory =>
              ConstitutiveSearch.Grouping.Continuation.run
                realization.reduced.next memory rest)
            (refinement.predict_exact latent reachable input)
        _ = ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
              (refinement.abstract latent) (input :: rest) := rfl

theorem Refinement.run_from_source_exact
    (refinement : Refinement coverage realization dynamics)
    (covered : CoveredSource coverage)
    (inputs : List Input) :
    refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput covered.1)) inputs) =
      realization.project
        (ConstitutiveSearch.Grouping.Continuation.run contract.next covered.1 inputs) := by
  calc
    refinement.abstract
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
          (dynamics.encode (dynamics.modelInput covered.1)) inputs) =
      ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
        (refinement.abstract (dynamics.encode (dynamics.modelInput covered.1))) inputs :=
      refinement.run_exact _ (.seed covered) inputs
    _ = ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
        (realization.project covered.1) inputs :=
      congrArg
        (fun memory =>
          ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next memory inputs)
        (refinement.initial_exact covered)
    _ = realization.project
        (ConstitutiveSearch.Grouping.Continuation.run contract.next covered.1 inputs) :=
      (realization.continuationBridge.run_exact covered.1 inputs).symm

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.run_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.run_from_source_exact
/- AXIOM_AUDIT_END -/
