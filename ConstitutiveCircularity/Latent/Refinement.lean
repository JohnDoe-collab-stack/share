import ConstitutiveCircularity.Continuation.Minimality
import ConstitutiveCircularity.Latent.Reachability

/-! A latent refinement targets any exact realization; minimality remains upstream and optional here. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input Memory ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure Refinement
    (coverage : Coverage contract)
    (realization : ExactRealization contract Memory)
    (dynamics : NeuralDynamics coverage ModelInput Latent) where
  abstract : Latent → Memory
  initial_exact : (covered : CoveredSource coverage) →
    abstract (dynamics.encode (dynamics.modelInput covered.1)) =
      realization.project covered.1
  predict_exact : (latent : Latent) →
    ReachableLatent coverage dynamics latent →
    (input : Input) →
    abstract (dynamics.predict latent input) =
      realization.reduced.next (abstract latent) input

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement
/- AXIOM_AUDIT_END -/
