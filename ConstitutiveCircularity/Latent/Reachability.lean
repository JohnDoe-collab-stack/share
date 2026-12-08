import ConstitutiveCircularity.Latent.Coverage

/-! Neural reachability consumes coverage but never receives its evidence as input. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

structure NeuralDynamics (coverage : Coverage contract)
    (ModelInput Latent : Type u) where
  modelInput : Source → ModelInput
  encode : ModelInput → Latent
  predict : Latent → Input → Latent

inductive ReachableLatent (coverage : Coverage contract)
    {ModelInput Latent : Type u}
    (dynamics : NeuralDynamics coverage ModelInput Latent) : Latent → Type u where
  | seed (covered : CoveredSource coverage) :
      ReachableLatent coverage dynamics
        (dynamics.encode (dynamics.modelInput covered.1))
  | step {latent : Latent} :
      ReachableLatent coverage dynamics latent →
      (input : Input) →
      ReachableLatent coverage dynamics (dynamics.predict latent input)

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.NeuralDynamics
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachableLatent
/- AXIOM_AUDIT_END -/
