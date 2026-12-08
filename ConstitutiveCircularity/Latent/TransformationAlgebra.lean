import ConstitutiveCircularity.Latent.MemoryImage
import ConstitutiveCircularity.Latent.Transformation

/-! Identity and composition for transformations between certified contract views. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

def Refinement.imageWitness
    {Memory ModelInput Latent : Type u}
    {realization : ExactRealization contract Memory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (refinement : Refinement coverage realization dynamics) :
    (latent : Latent) →
    (reachable : ReachableLatent coverage dynamics latent) →
    MemoryImageWitness coverage realization (refinement.abstract latent)
  | _, .seed covered =>
      { covered := covered
        project_exact := (refinement.initial_exact covered).symm }
  | _, .step prior input =>
      let priorWitness := Refinement.imageWitness refinement _ prior
      let nextWitness := priorWitness.next input
      { covered := nextWitness.covered
        project_exact := nextWitness.project_exact.trans
          (refinement.predict_exact _ prior input).symm }

structure ReachableContractView
    {ModelInput Latent ContractMemory : Type u}
    (minimality : BehavioralMinimality contract ContractMemory)
    (dynamics : NeuralDynamics coverage ModelInput Latent) where
  abstract : Latent → ContractMemory
  image : (latent : Latent) →
    ReachableLatent coverage dynamics latent →
    MemoryImageWitness coverage minimality.realization (abstract latent)

def ReachableContractView.ofLeftRefinement
    (abstraction : ContractAbstraction coverage)
    {ModelInput Latent : Type u}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (refinement : Refinement coverage abstraction.leftRealization dynamics) :
    ReachableContractView abstraction.contractMinimality dynamics where
  abstract := fun latent =>
    abstraction.toContractLeft (refinement.abstract latent)
  image := by
    intro latent reachable
    let memoryWitness := refinement.imageWitness latent reachable
    exact
      { covered := memoryWitness.covered
        project_exact := by
          calc
            abstraction.contractMinimality.realization.project
                memoryWitness.covered.1 =
                abstraction.toContractLeft
                  (abstraction.leftRealization.project memoryWitness.covered.1) :=
              (abstraction.left_project_exact memoryWitness.covered.1).symm
            _ = abstraction.toContractLeft (refinement.abstract latent) :=
              congrArg abstraction.toContractLeft memoryWitness.project_exact }

def ReachableContractView.ofRightRefinement
    (abstraction : ContractAbstraction coverage)
    {ModelInput Latent : Type u}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (refinement : Refinement coverage abstraction.rightRealization dynamics) :
    ReachableContractView abstraction.contractMinimality dynamics where
  abstract := fun latent =>
    abstraction.toContractRight (refinement.abstract latent)
  image := by
    intro latent reachable
    let memoryWitness := refinement.imageWitness latent reachable
    exact
      { covered := memoryWitness.covered
        project_exact := by
          calc
            abstraction.contractMinimality.realization.project
                memoryWitness.covered.1 =
                abstraction.toContractRight
                  (abstraction.rightRealization.project memoryWitness.covered.1) :=
              (abstraction.right_project_exact memoryWitness.covered.1).symm
            _ = abstraction.toContractRight (refinement.abstract latent) :=
              congrArg abstraction.toContractRight memoryWitness.project_exact }

structure FaithfulTransformation
    {LeftModelInput LeftLatent RightModelInput RightLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    (left : ReachableContractView minimality leftDynamics)
    (right : ReachableContractView minimality rightDynamics) where
  transform : LeftLatent → RightLatent
  reachable : (latent : LeftLatent) →
    ReachableLatent coverage leftDynamics latent →
    ReachableLatent coverage rightDynamics (transform latent)
  contract_exact : (latent : LeftLatent) →
    ReachableLatent coverage leftDynamics latent →
    right.abstract (transform latent) = left.abstract latent

structure CoveredBehaviorAgreement
    {ContractMemory : Type u}
    (minimality : BehavioralMinimality contract ContractMemory)
    (leftMemory rightMemory : ContractMemory) : Type u where
  leftWitness :
    MemoryImageWitness coverage minimality.realization leftMemory
  rightWitness :
    MemoryImageWitness coverage minimality.realization rightMemory
  futureEquivalent : FutureEquivalent contract
    leftWitness.covered.1 rightWitness.covered.1

def FaithfulTransformation.identity
    {ModelInput Latent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (view : ReachableContractView minimality dynamics) :
    FaithfulTransformation view view where
  transform := id
  reachable := fun _ reachable => reachable
  contract_exact := fun _ _ => rfl

def FaithfulTransformation.compose
    {FirstModelInput FirstLatent MiddleModelInput MiddleLatent
      LastModelInput LastLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {middleDynamics : NeuralDynamics coverage MiddleModelInput MiddleLatent}
    {lastDynamics : NeuralDynamics coverage LastModelInput LastLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {middleView : ReachableContractView minimality middleDynamics}
    {lastView : ReachableContractView minimality lastDynamics}
    (first : FaithfulTransformation firstView middleView)
    (second : FaithfulTransformation middleView lastView) :
    FaithfulTransformation firstView lastView where
  transform := fun latent => second.transform (first.transform latent)
  reachable := fun latent reachable =>
    second.reachable (first.transform latent) (first.reachable latent reachable)
  contract_exact := by
    intro latent reachable
    calc
      lastView.abstract (second.transform (first.transform latent)) =
          middleView.abstract (first.transform latent) :=
        second.contract_exact _ (first.reachable latent reachable)
      _ = firstView.abstract latent := first.contract_exact latent reachable

def Transformation.toFaithful
    {abstraction : ContractAbstraction coverage}
    {LeftModelInput LeftLatent RightModelInput RightLatent : Type u}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftRefinement :
      Refinement coverage abstraction.leftRealization leftDynamics}
    {rightRefinement :
      Refinement coverage abstraction.rightRealization rightDynamics}
    (transformation : Transformation abstraction leftDynamics rightDynamics
      leftRefinement rightRefinement) :
    FaithfulTransformation
      (ReachableContractView.ofLeftRefinement abstraction leftRefinement)
      (ReachableContractView.ofRightRefinement abstraction rightRefinement) where
  transform := transformation.transform
  reachable := transformation.reachable
  contract_exact := transformation.contract_exact

def FaithfulTransformation.coveredBehaviorAgreement
    {LeftModelInput LeftLatent RightModelInput RightLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : FaithfulTransformation leftView rightView)
    (latent : LeftLatent)
    (reachable : ReachableLatent coverage leftDynamics latent) :
    CoveredBehaviorAgreement (coverage := coverage) minimality
      (leftView.abstract latent)
      (rightView.abstract (transformation.transform latent)) := by
  let leftWitness := leftView.image latent reachable
  let transformedReachable := transformation.reachable latent reachable
  let rightWitness :=
    rightView.image (transformation.transform latent) transformedReachable
  have projectsExact :
      minimality.realization.project leftWitness.covered.1 =
        minimality.realization.project rightWitness.covered.1 := by
    calc
      minimality.realization.project leftWitness.covered.1 =
          leftView.abstract latent := leftWitness.project_exact
      _ = rightView.abstract (transformation.transform latent) :=
        (transformation.contract_exact latent reachable).symm
      _ = minimality.realization.project rightWitness.covered.1 :=
        rightWitness.project_exact.symm
  exact
    { leftWitness := leftWitness
      rightWitness := rightWitness
      futureEquivalent :=
        (minimality.fibers_exact _ _).1 projectsExact }

theorem FaithfulTransformation.distinctions_necessary
    {LeftModelInput LeftLatent RightModelInput RightLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : FaithfulTransformation leftView rightView)
    {left right : LeftLatent}
    (leftReachable : ReachableLatent coverage leftDynamics left)
    (rightReachable : ReachableLatent coverage leftDynamics right)
    (different : leftView.abstract left ≠ leftView.abstract right) :
    transformation.transform left ≠ transformation.transform right := by
  intro same
  apply different
  calc
    leftView.abstract left =
        rightView.abstract (transformation.transform left) :=
      (transformation.contract_exact left leftReachable).symm
    _ = rightView.abstract (transformation.transform right) :=
      congrArg rightView.abstract same
    _ = leftView.abstract right :=
      transformation.contract_exact right rightReachable

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Refinement.imageWitness
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachableContractView
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachableContractView.ofLeftRefinement
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachableContractView.ofRightRefinement
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FaithfulTransformation
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.CoveredBehaviorAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FaithfulTransformation.identity
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FaithfulTransformation.compose
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation.toFaithful
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FaithfulTransformation.coveredBehaviorAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FaithfulTransformation.distinctions_necessary
/- AXIOM_AUDIT_END -/
