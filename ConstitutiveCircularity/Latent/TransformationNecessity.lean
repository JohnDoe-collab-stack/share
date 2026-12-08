import ConstitutiveCircularity.Latent.Rollout
import ConstitutiveCircularity.Latent.Transformation

/-! Source-produced contract distinctions survive every faithful latent transformation. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

def ReachableLatent.run
    {ModelInput Latent : Type u}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    {latent : Latent}
    (reachable : ReachableLatent coverage dynamics latent) :
    (inputs : List Input) →
      ReachableLatent coverage dynamics
        (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict latent inputs)
  | [] => reachable
  | input :: rest => (reachable.step input).run rest

theorem Refinement.run_contract_exact
    {abstraction : ContractAbstraction coverage}
    {ModelInput Latent : Type u}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (refinement :
      Refinement coverage abstraction.leftRealization dynamics)
    (covered : CoveredSource coverage)
    (inputs : List Input) :
    abstraction.toContractLeft
        (refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput covered.1)) inputs)) =
      abstraction.contractMinimality.realization.project
        (ConstitutiveSearch.Grouping.Continuation.run contract.next covered.1 inputs) := by
  calc
    abstraction.toContractLeft
        (refinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
            (dynamics.encode (dynamics.modelInput covered.1)) inputs)) =
      abstraction.toContractLeft
        (abstraction.leftRealization.project
          (ConstitutiveSearch.Grouping.Continuation.run contract.next covered.1 inputs)) :=
      congrArg abstraction.toContractLeft
        (refinement.run_from_source_exact covered inputs)
    _ = abstraction.contractMinimality.realization.project
          (ConstitutiveSearch.Grouping.Continuation.run contract.next covered.1 inputs) :=
      abstraction.left_project_exact _

theorem Transformation.source_distinctions_necessary
    {abstraction : ContractAbstraction coverage}
    {LeftModelInput LeftLatent RightModelInput RightLatent : Type u}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftRefinement :
      Refinement coverage abstraction.leftRealization leftDynamics}
    {rightRefinement :
      Refinement coverage abstraction.rightRealization rightDynamics}
    (transformation : Transformation abstraction leftDynamics rightDynamics
      leftRefinement rightRefinement)
    (leftCovered rightCovered : CoveredSource coverage)
    (leftInputs rightInputs : List Input)
    (different :
      abstraction.contractMinimality.realization.project
          (ConstitutiveSearch.Grouping.Continuation.run contract.next
            leftCovered.1 leftInputs) ≠
        abstraction.contractMinimality.realization.project
          (ConstitutiveSearch.Grouping.Continuation.run contract.next
            rightCovered.1 rightInputs)) :
    transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput leftCovered.1)) leftInputs) ≠
      transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput rightCovered.1)) rightInputs) := by
  apply transformation.distinctions_necessary
    ((ReachableLatent.seed leftCovered).run leftInputs)
    ((ReachableLatent.seed rightCovered).run rightInputs)
  intro same
  apply different
  calc
    abstraction.contractMinimality.realization.project
        (ConstitutiveSearch.Grouping.Continuation.run contract.next
          leftCovered.1 leftInputs) =
      abstraction.toContractLeft
        (leftRefinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput leftCovered.1)) leftInputs)) :=
      (leftRefinement.run_contract_exact leftCovered leftInputs).symm
    _ = abstraction.toContractLeft
        (leftRefinement.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput rightCovered.1)) rightInputs)) := same
    _ = abstraction.contractMinimality.realization.project
        (ConstitutiveSearch.Grouping.Continuation.run contract.next
          rightCovered.1 rightInputs) :=
      leftRefinement.run_contract_exact rightCovered rightInputs

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachableLatent.run
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.run_contract_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation.source_distinctions_necessary
/- AXIOM_AUDIT_END -/
