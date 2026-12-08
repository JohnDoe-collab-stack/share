import ConstitutiveCircularity.Latent.Rollout

/-! A retained direct multi-horizon predictor must equal certified one-step iteration. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {dynamics : NeuralDynamics coverage ModelInput Latent}

structure DirectHorizon
    (dynamics : NeuralDynamics coverage ModelInput Latent) where
  predictMany : Latent → List Input → Latent
  iteration_exact : (latent : Latent) →
    ReachableLatent coverage dynamics latent →
    (inputs : List Input) →
    predictMany latent inputs =
      ConstitutiveSearch.Grouping.Continuation.run dynamics.predict latent inputs

theorem DirectHorizon.abstract_exact
    {Memory : Type u}
    {realization : ExactRealization contract Memory}
    (direct : DirectHorizon dynamics)
    (refinement : Refinement coverage realization dynamics)
    (latent : Latent)
    (reachable : ReachableLatent coverage dynamics latent)
    (inputs : List Input) :
    refinement.abstract (direct.predictMany latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run realization.reduced.next
        (refinement.abstract latent) inputs := by
  rw [direct.iteration_exact latent reachable inputs]
  exact refinement.run_exact latent reachable inputs

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DirectHorizon
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DirectHorizon.abstract_exact
/- AXIOM_AUDIT_END -/
