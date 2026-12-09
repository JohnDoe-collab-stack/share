import ConstitutiveCircularity.Latent.ConstitutivePersistence
import ConstitutiveCircularity.Latent.AlignmentTransformation

/-!
# Alignment boundaries for constitutive latent persistence

The source and target nodes below are the exact views already used by the
alignment theorems.  The resulting boundaries construct the two persistent
rollouts, consume their stored target equations, and then apply the existing
future or admission separator at the dynamically produced target.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

open StrongPerimetralTurning

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

/-- Package the exact left refinement view as a constitutive latent node. -/
def ConstitutiveLatentNode.ofLeftRefinement
    (abstraction : ContractAbstraction coverage)
    {ModelInput Latent : Type u}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (refinement : Refinement coverage abstraction.leftRealization dynamics) :
    ConstitutiveLatentNode coverage abstraction.contractMinimality where
  ModelInput := ModelInput
  Latent := Latent
  dynamics := dynamics
  view := ReachableContractView.ofLeftRefinement abstraction refinement

/-- Package the exact right refinement view as a constitutive latent node. -/
def ConstitutiveLatentNode.ofRightRefinement
    (abstraction : ContractAbstraction coverage)
    {ModelInput Latent : Type u}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (refinement : Refinement coverage abstraction.rightRealization dynamics) :
    ConstitutiveLatentNode coverage abstraction.contractMinimality where
  ModelInput := ModelInput
  Latent := Latent
  dynamics := dynamics
  view := ReachableContractView.ofRightRefinement abstraction refinement

/--
The targets calculated by two persistent rollouts remain distinct when their
source terminals are separated by a finite future.
-/
theorem DynamicTransformation.persistentTargetRunsDistinctOfFutureSeparator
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
        contract.next right.1 rightHistory))
    (leftPersistent : PersistentLatentRunTarget
      (source := ConstitutiveLatentNode.ofLeftRefinement
        abstraction leftRefinement)
      (target := ConstitutiveLatentNode.ofRightRefinement
        abstraction rightRefinement)
      transformation left leftHistory)
    (rightPersistent : PersistentLatentRunTarget
      (source := ConstitutiveLatentNode.ofLeftRefinement
        abstraction leftRefinement)
      (target := ConstitutiveLatentNode.ofRightRefinement
        abstraction rightRefinement)
      transformation right rightHistory) :
    leftPersistent.targetRealization.latent ≠
      rightPersistent.targetRealization.latent := by
  have targetDifferent :=
    transformation.targetRunsDistinctOfFutureSeparator
      left right leftHistory rightHistory separator
  intro sameTarget
  apply targetDifferent
  exact leftPersistent.target_run_exact.symm.trans
    (sameTarget.trans rightPersistent.target_run_exact)

/--
The targets calculated by two persistent rollouts remain distinct when their
source terminals carry incompatible proof-relevant admission witnesses.
-/
theorem DynamicTransformation.persistentTargetRunsDistinctOfAdmissionSeparator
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
        contract.next right.1 rightHistory))
    (leftPersistent : PersistentLatentRunTarget
      (source := ConstitutiveLatentNode.ofLeftRefinement
        abstraction leftRefinement)
      (target := ConstitutiveLatentNode.ofRightRefinement
        abstraction rightRefinement)
      transformation left leftHistory)
    (rightPersistent : PersistentLatentRunTarget
      (source := ConstitutiveLatentNode.ofLeftRefinement
        abstraction leftRefinement)
      (target := ConstitutiveLatentNode.ofRightRefinement
        abstraction rightRefinement)
      transformation right rightHistory) :
    leftPersistent.targetRealization.latent ≠
      rightPersistent.targetRealization.latent := by
  have targetDifferent :=
    transformation.targetRunsDistinctOfAdmissionSeparator
      left right leftHistory rightHistory separator
  intro sameTarget
  apply targetDifferent
  exact leftPersistent.target_run_exact.symm.trans
    (sameTarget.trans rightPersistent.target_run_exact)

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ConstitutiveLatentNode.ofLeftRefinement
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ConstitutiveLatentNode.ofRightRefinement
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.persistentTargetRunsDistinctOfFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.persistentTargetRunsDistinctOfAdmissionSeparator
/- AXIOM_AUDIT_END -/
