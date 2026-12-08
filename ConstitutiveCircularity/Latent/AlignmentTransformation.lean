import ConstitutiveCircularity.Latent.ContractAlignment
import ConstitutiveCircularity.Latent.TransformationNecessity
import ConstitutiveCircularity.Latent.DynamicTransformation

/-!
# Preservation of exact alignment by latent transformations

Faithful transformations preserve every distinction forced by a produced
future or by incompatible admission witnesses.  Dynamic transformations add
commutation with model inputs, seeds, predictions, and finite rollouts.  The
results below keep those two obligations separate and also state them for
positively executed source runs.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

theorem Transformation.sourceFutureSeparatorNecessary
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
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : FutureSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) ≠
      transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) :=
  transformation.source_distinctions_necessary
    left right leftHistory rightHistory
    (abstraction.contractMinimality.realization.distinct_memory_of_separator
      separator)

theorem Transformation.sourceAdmissionSeparatorNecessary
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
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : AdmissionWitnessSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) ≠
      transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) :=
  transformation.source_distinctions_necessary
    left right leftHistory rightHistory
    (separator.exactRepresentationNecessity
      abstraction.ContractMemory abstraction.contractMinimality.realization)

theorem Transformation.executedRunsDistinctOfFutureSeparator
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
    (left right : CoveredSource coverage)
    {leftTerminal rightTerminal : Source}
    {leftHistory rightHistory : List Input}
    {leftEvents rightEvents : List Event}
    (leftExecution : ExecutedRun contract left.1 leftHistory
      leftTerminal leftEvents)
    (rightExecution : ExecutedRun contract right.1 rightHistory
      rightTerminal rightEvents)
    (separator : FutureSeparator contract leftTerminal rightTerminal) :
    transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) ≠
      transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) := by
  have normalized : FutureSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory) := by
    rw [← leftExecution.terminal_eq_run, ← rightExecution.terminal_eq_run]
    exact separator
  exact transformation.sourceFutureSeparatorNecessary
    left right leftHistory rightHistory normalized

theorem Transformation.executedRunsDistinctOfAdmissionSeparator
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
    (left right : CoveredSource coverage)
    {leftTerminal rightTerminal : Source}
    {leftHistory rightHistory : List Input}
    {leftEvents rightEvents : List Event}
    (leftExecution : ExecutedRun contract left.1 leftHistory
      leftTerminal leftEvents)
    (rightExecution : ExecutedRun contract right.1 rightHistory
      rightTerminal rightEvents)
    (separator : AdmissionWitnessSeparator contract leftTerminal rightTerminal) :
    transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) ≠
      transformation.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) := by
  have normalized : AdmissionWitnessSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory) := by
    rw [← leftExecution.terminal_eq_run, ← rightExecution.terminal_eq_run]
    exact separator
  exact transformation.sourceAdmissionSeparatorNecessary
    left right leftHistory rightHistory normalized

theorem DynamicTransformation.targetRunsDistinctOfFutureSeparator
    {abstraction : ContractAbstraction coverage}
    {LeftModelInput LeftLatent RightModelInput RightLatent : Type u}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftRefinement :
      Refinement coverage abstraction.leftRealization leftDynamics}
    {rightRefinement :
      Refinement coverage abstraction.rightRealization rightDynamics}
    (transformation : DynamicTransformation
      (ReachableContractView.ofLeftRefinement abstraction leftRefinement)
      (ReachableContractView.ofRightRefinement abstraction rightRefinement))
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : FutureSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput right.1)) rightHistory := by
  let leftView :=
    ReachableContractView.ofLeftRefinement abstraction leftRefinement
  have differentAbstract :
      leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) ≠
        leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) := by
    intro same
    apply abstraction.contractMinimality.realization.distinct_memory_of_separator
      separator
    calc
      abstraction.contractMinimality.realization.project
          (ConstitutiveSearch.Grouping.Continuation.run
            contract.next left.1 leftHistory) =
        leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) :=
        (leftRefinement.run_contract_exact left leftHistory).symm
      _ = leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) :=
        same
      _ = abstraction.contractMinimality.realization.project
          (ConstitutiveSearch.Grouping.Continuation.run
            contract.next right.1 rightHistory) :=
        leftRefinement.run_contract_exact right rightHistory
  have transformedDifferent :=
    transformation.faithful.distinctions_necessary
      ((ReachableLatent.seed left).run leftHistory)
      ((ReachableLatent.seed right).run rightHistory)
      differentAbstract
  intro sameTarget
  apply transformedDifferent
  calc
    transformation.faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput left.1)) leftHistory :=
      transformation.run_from_source_exact left leftHistory
    _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput right.1)) rightHistory :=
      sameTarget
    _ = transformation.faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) :=
      (transformation.run_from_source_exact right rightHistory).symm

theorem DynamicTransformation.targetRunsDistinctOfAdmissionSeparator
    {abstraction : ContractAbstraction coverage}
    {LeftModelInput LeftLatent RightModelInput RightLatent : Type u}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftRefinement :
      Refinement coverage abstraction.leftRealization leftDynamics}
    {rightRefinement :
      Refinement coverage abstraction.rightRealization rightDynamics}
    (transformation : DynamicTransformation
      (ReachableContractView.ofLeftRefinement abstraction leftRefinement)
      (ReachableContractView.ofRightRefinement abstraction rightRefinement))
    (left right : CoveredSource coverage)
    (leftHistory rightHistory : List Input)
    (separator : AdmissionWitnessSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory)) :
    ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput right.1)) rightHistory := by
  let leftView :=
    ReachableContractView.ofLeftRefinement abstraction leftRefinement
  have differentAbstract :
      leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) ≠
        leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) := by
    intro same
    apply separator.exactRepresentationNecessity
      abstraction.ContractMemory abstraction.contractMinimality.realization
    calc
      abstraction.contractMinimality.realization.project
          (ConstitutiveSearch.Grouping.Continuation.run
            contract.next left.1 leftHistory) =
        leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) :=
        (leftRefinement.run_contract_exact left leftHistory).symm
      _ = leftView.abstract
          (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
            (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) :=
        same
      _ = abstraction.contractMinimality.realization.project
          (ConstitutiveSearch.Grouping.Continuation.run
            contract.next right.1 rightHistory) :=
        leftRefinement.run_contract_exact right rightHistory
  have transformedDifferent :=
    transformation.faithful.distinctions_necessary
      ((ReachableLatent.seed left).run leftHistory)
      ((ReachableLatent.seed right).run rightHistory)
      differentAbstract
  intro sameTarget
  apply transformedDifferent
  calc
    transformation.faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput left.1)) leftHistory) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput left.1)) leftHistory :=
      transformation.run_from_source_exact left leftHistory
    _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput right.1)) rightHistory :=
      sameTarget
    _ = transformation.faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput right.1)) rightHistory) :=
      (transformation.run_from_source_exact right rightHistory).symm

theorem DynamicTransformation.executedRunsDistinctOfFutureSeparator
    {abstraction : ContractAbstraction coverage}
    {LeftModelInput LeftLatent RightModelInput RightLatent : Type u}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftRefinement :
      Refinement coverage abstraction.leftRealization leftDynamics}
    {rightRefinement :
      Refinement coverage abstraction.rightRealization rightDynamics}
    (transformation : DynamicTransformation
      (ReachableContractView.ofLeftRefinement abstraction leftRefinement)
      (ReachableContractView.ofRightRefinement abstraction rightRefinement))
    (left right : CoveredSource coverage)
    {leftTerminal rightTerminal : Source}
    {leftHistory rightHistory : List Input}
    {leftEvents rightEvents : List Event}
    (leftExecution : ExecutedRun contract left.1 leftHistory
      leftTerminal leftEvents)
    (rightExecution : ExecutedRun contract right.1 rightHistory
      rightTerminal rightEvents)
    (separator : FutureSeparator contract leftTerminal rightTerminal) :
    ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput right.1)) rightHistory := by
  have normalized : FutureSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory) := by
    rw [← leftExecution.terminal_eq_run, ← rightExecution.terminal_eq_run]
    exact separator
  exact transformation.targetRunsDistinctOfFutureSeparator
    left right leftHistory rightHistory normalized

theorem DynamicTransformation.executedRunsDistinctOfAdmissionSeparator
    {abstraction : ContractAbstraction coverage}
    {LeftModelInput LeftLatent RightModelInput RightLatent : Type u}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftRefinement :
      Refinement coverage abstraction.leftRealization leftDynamics}
    {rightRefinement :
      Refinement coverage abstraction.rightRealization rightDynamics}
    (transformation : DynamicTransformation
      (ReachableContractView.ofLeftRefinement abstraction leftRefinement)
      (ReachableContractView.ofRightRefinement abstraction rightRefinement))
    (left right : CoveredSource coverage)
    {leftTerminal rightTerminal : Source}
    {leftHistory rightHistory : List Input}
    {leftEvents rightEvents : List Event}
    (leftExecution : ExecutedRun contract left.1 leftHistory
      leftTerminal leftEvents)
    (rightExecution : ExecutedRun contract right.1 rightHistory
      rightTerminal rightEvents)
    (separator : AdmissionWitnessSeparator contract leftTerminal rightTerminal) :
    ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput left.1)) leftHistory ≠
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput right.1)) rightHistory := by
  have normalized : AdmissionWitnessSeparator contract
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next left.1 leftHistory)
      (ConstitutiveSearch.Grouping.Continuation.run
        contract.next right.1 rightHistory) := by
    rw [← leftExecution.terminal_eq_run, ← rightExecution.terminal_eq_run]
    exact separator
  exact transformation.targetRunsDistinctOfAdmissionSeparator
    left right leftHistory rightHistory normalized

theorem AdmissionWitnessSeparator.noContractAbstraction
    {left right : Source}
    (separator : AdmissionWitnessSeparator contract left right)
    (same : FutureEquivalent contract left right)
    (coverage : Coverage contract) :
    ContractAbstraction coverage → False := by
  intro abstraction
  exact AdmissionWitnessSeparator.noBehavioralMinimality
    separator same abstraction.contractMinimality

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation.sourceFutureSeparatorNecessary
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation.sourceAdmissionSeparatorNecessary
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation.executedRunsDistinctOfFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation.executedRunsDistinctOfAdmissionSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.targetRunsDistinctOfFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.targetRunsDistinctOfAdmissionSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.executedRunsDistinctOfFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.executedRunsDistinctOfAdmissionSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.AdmissionWitnessSeparator.noContractAbstraction
/- AXIOM_AUDIT_END -/
