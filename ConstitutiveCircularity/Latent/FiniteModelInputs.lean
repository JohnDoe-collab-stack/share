import ConstitutiveCircularity.Latent.Reachability

/-! Finite model inputs carry positive source-indexed provenance, not only membership. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

structure ModelInputReceipt
    (dynamics : NeuralDynamics coverage ModelInput Latent)
    (covered : CoveredSource coverage)
    (input : ModelInput) : Type u where
  exact : dynamics.modelInput covered.1 = input

structure FiniteModelInputs
    (dynamics : NeuralDynamics coverage ModelInput Latent) where
  values : List ModelInput
  decEq : DecidableEq ModelInput
  complete : (covered : CoveredSource coverage) →
    dynamics.modelInput covered.1 ∈ values
  sound : (input : ModelInput) → input ∈ values →
    Sigma fun covered : CoveredSource coverage =>
      ModelInputReceipt dynamics covered input
  nodup : values.Nodup

def FiniteModelInputs.seed
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (_inputs : FiniteModelInputs dynamics)
    (input : ModelInput) : Latent :=
  dynamics.encode input

def FiniteModelInputs.seedReachable
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (inputs : FiniteModelInputs dynamics)
    (input : ModelInput)
    (member : input ∈ inputs.values) :
    ReachableLatent coverage dynamics (inputs.seed input) :=
  let ⟨covered, receipt⟩ := inputs.sound input member
  receipt.exact ▸ ReachableLatent.seed covered

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ModelInputReceipt
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteModelInputs
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteModelInputs.seed
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteModelInputs.seedReachable
/- AXIOM_AUDIT_END -/
