import ConstitutiveCircularity.Latent.ContractAbstraction
import ConstitutiveCircularity.Latent.Refinement

/-! A faithful transformation preserves the common contract abstraction on reachable latents. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

structure Transformation
    (abstraction : ContractAbstraction coverage)
    {LeftModelInput LeftLatent RightModelInput RightLatent : Type u}
    (leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent)
    (rightDynamics : NeuralDynamics coverage RightModelInput RightLatent)
    (leftRefinement :
      Refinement coverage abstraction.leftRealization leftDynamics)
    (rightRefinement :
      Refinement coverage abstraction.rightRealization rightDynamics) where
  transform : LeftLatent → RightLatent
  reachable : (latent : LeftLatent) →
    ReachableLatent coverage leftDynamics latent →
    ReachableLatent coverage rightDynamics (transform latent)
  contract_exact : (latent : LeftLatent) →
    ReachableLatent coverage leftDynamics latent →
    abstraction.toContractRight (rightRefinement.abstract (transform latent)) =
      abstraction.toContractLeft (leftRefinement.abstract latent)

theorem Transformation.distinctions_necessary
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
    {left right : LeftLatent}
    (leftReachable : ReachableLatent coverage leftDynamics left)
    (rightReachable : ReachableLatent coverage leftDynamics right)
    (different :
      abstraction.toContractLeft (leftRefinement.abstract left) ≠
        abstraction.toContractLeft (leftRefinement.abstract right)) :
    transformation.transform left ≠ transformation.transform right := by
  intro same
  apply different
  calc
    abstraction.toContractLeft (leftRefinement.abstract left) =
        abstraction.toContractRight
          (rightRefinement.abstract (transformation.transform left)) :=
      (transformation.contract_exact left leftReachable).symm
    _ = abstraction.toContractRight
          (rightRefinement.abstract (transformation.transform right)) :=
      congrArg
        (fun latent => abstraction.toContractRight (rightRefinement.abstract latent))
        same
    _ = abstraction.toContractLeft (leftRefinement.abstract right) :=
      transformation.contract_exact right rightReachable

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.Transformation.distinctions_necessary
/- AXIOM_AUDIT_END -/
