import ConstitutiveCircularity.Latent.BehavioralMinimality
import ConstitutiveCircularity.Latent.Refinement

/-! Model-input sufficiency is a contract condition on covered sources. -/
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

structure ModelInputSufficiency
    (realization : ExactRealization contract Memory)
    (dynamics : NeuralDynamics coverage ModelInput Latent) where
  project_exact : (left right : CoveredSource coverage) →
    dynamics.modelInput left.1 = dynamics.modelInput right.1 →
    realization.project left.1 = realization.project right.1

theorem Refinement.inputSufficiency
    (refinement : Refinement coverage realization dynamics) :
    ModelInputSufficiency realization dynamics where
  project_exact := by
    intro left right sameInput
    calc
      realization.project left.1 =
          refinement.abstract
            (dynamics.encode (dynamics.modelInput left.1)) :=
        (refinement.initial_exact left).symm
      _ = refinement.abstract
            (dynamics.encode (dynamics.modelInput right.1)) :=
        congrArg (fun input => refinement.abstract (dynamics.encode input)) sameInput
      _ = realization.project right.1 :=
        refinement.initial_exact right

theorem ModelInputSufficiency.distinct_inputs
    (sufficiency : ModelInputSufficiency realization dynamics)
    (left right : CoveredSource coverage)
    (different : realization.project left.1 ≠ realization.project right.1) :
    dynamics.modelInput left.1 ≠ dynamics.modelInput right.1 := by
  intro sameInput
  exact different (sufficiency.project_exact left right sameInput)

theorem ModelInputSufficiency.separated_inputs
    (minimality : BehavioralMinimality contract Memory)
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (sufficiency : ModelInputSufficiency minimality.realization dynamics)
    (left right : CoveredSource coverage)
    (separated : ¬ FutureEquivalent contract left.1 right.1) :
    dynamics.modelInput left.1 ≠ dynamics.modelInput right.1 := by
  apply sufficiency.distinct_inputs left right
  intro sameMemory
  exact separated ((minimality.fibers_exact left.1 right.1).1 sameMemory)

theorem no_refinement_of_input_collision
    (minimality : BehavioralMinimality contract Memory)
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (left right : CoveredSource coverage)
    (sameInput : dynamics.modelInput left.1 = dynamics.modelInput right.1)
    (separated : ¬ FutureEquivalent contract left.1 right.1) :
    Refinement coverage minimality.realization dynamics → False := by
  intro refinement
  exact
    (refinement.inputSufficiency.separated_inputs
      minimality left right separated) sameInput

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ModelInputSufficiency
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.inputSufficiency
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ModelInputSufficiency.distinct_inputs
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ModelInputSufficiency.separated_inputs
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.no_refinement_of_input_collision
/- AXIOM_AUDIT_END -/
