import ConstitutiveCircularity.Latent.Rollout
import ConstitutiveCircularity.Latent.DynamicTransformation
import ConstitutiveCircularity.Examples.Latent.FiniteContract

/-!
# Finite constitutive latent example: refinements and transformations

The reduced latent stores only contract memory.  The enriched latent stores an
additional phase that evolves at every prediction.  Forgetting phase is a
dynamic transformation; adding a fixed phase is faithful but cannot commute
with the enriched dynamics.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Examples.Latent

open ConstitutiveSearch
open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveSearch.ContinuationSignatures.Latent

abbrev FiniteReducedLatent := Bool
abbrev FiniteEnrichedLatent := Bool × Bool

def finiteReducedDynamics :
    NeuralDynamics finiteCoverage Bool FiniteReducedLatent where
  modelInput := Prod.fst
  encode := id
  predict := finiteXor

def finiteEnrichedDynamics :
    NeuralDynamics finiteCoverage Bool FiniteEnrichedLatent where
  modelInput := Prod.fst
  encode := fun memory => (memory, false)
  predict := fun latent input => (finiteXor latent.1 input, !latent.2)

def finiteReducedRefinement :
    Refinement finiteCoverage finiteBehavioralMinimality.realization
      finiteReducedDynamics where
  abstract := id
  initial_exact := fun _covered => rfl
  predict_exact := fun _latent _reachable _input => rfl

def finiteEnrichedRefinement :
    Refinement finiteCoverage finiteBehavioralMinimality.realization
      finiteEnrichedDynamics where
  abstract := Prod.fst
  initial_exact := fun _covered => rfl
  predict_exact := fun _latent _reachable _input => rfl

def finiteReducedReachable (memory : Bool) :
    ReachableLatent finiteCoverage finiteReducedDynamics memory :=
  .seed (finiteCoveredSource (memory, false))

def finiteEnrichedReachableFalse (memory : Bool) :
    ReachableLatent finiteCoverage finiteEnrichedDynamics (memory, false) :=
  .seed (finiteCoveredSource (memory, false))

def finiteEnrichedReachableTrue (memory : Bool) :
    ReachableLatent finiteCoverage finiteEnrichedDynamics (memory, true) :=
  .step (finiteEnrichedReachableFalse memory) false

def finiteEnrichedHistoryLength :
    {latent : FiniteEnrichedLatent} →
      ReachableLatent finiteCoverage finiteEnrichedDynamics latent → Nat
  | _, .seed _covered => 0
  | _, .step prior _input => finiteEnrichedHistoryLength prior + 1

theorem finiteEnrichedReachableFalse_historyLength (memory : Bool) :
    finiteEnrichedHistoryLength (finiteEnrichedReachableFalse memory) = 0 :=
  rfl

theorem finiteEnrichedReachableTrue_historyLength (memory : Bool) :
    finiteEnrichedHistoryLength (finiteEnrichedReachableTrue memory) = 1 :=
  rfl

theorem finiteEnrichedReachableHistories_differentParity (memory : Bool) :
    finiteEnrichedHistoryLength (finiteEnrichedReachableFalse memory) % 2 ≠
      finiteEnrichedHistoryLength (finiteEnrichedReachableTrue memory) % 2 := by
  change 0 ≠ 1
  intro same
  cases same

theorem finiteEnrichedPhases_distinct (memory : Bool) :
    (memory, false) ≠ (memory, true) :=
  finiteHiddenSourcesDistinct memory

theorem finiteEnrichedPhases_same_abstraction (memory : Bool) :
    finiteEnrichedRefinement.abstract (memory, false) =
      finiteEnrichedRefinement.abstract (memory, true) :=
  rfl

theorem finiteReducedRolloutExact
    (latent : FiniteReducedLatent)
    (reachable : ReachableLatent finiteCoverage finiteReducedDynamics latent)
    (inputs : List Bool) :
    finiteReducedRefinement.abstract
        (Grouping.Continuation.run finiteReducedDynamics.predict latent inputs) =
      Grouping.Continuation.run
        finiteBehavioralMinimality.realization.reduced.next
        (finiteReducedRefinement.abstract latent) inputs :=
  finiteReducedRefinement.run_exact latent reachable inputs

theorem finiteEnrichedRolloutExact
    (latent : FiniteEnrichedLatent)
    (reachable : ReachableLatent finiteCoverage finiteEnrichedDynamics latent)
    (inputs : List Bool) :
    finiteEnrichedRefinement.abstract
        (Grouping.Continuation.run finiteEnrichedDynamics.predict latent inputs) =
      Grouping.Continuation.run
        finiteBehavioralMinimality.realization.reduced.next
        (finiteEnrichedRefinement.abstract latent) inputs :=
  finiteEnrichedRefinement.run_exact latent reachable inputs

def finiteReducedView :
    ReachableContractView finiteBehavioralMinimality finiteReducedDynamics where
  abstract := finiteReducedRefinement.abstract
  image := fun latent reachable =>
    finiteReducedRefinement.imageWitness latent reachable

def finiteEnrichedView :
    ReachableContractView finiteBehavioralMinimality finiteEnrichedDynamics where
  abstract := finiteEnrichedRefinement.abstract
  image := fun latent reachable =>
    finiteEnrichedRefinement.imageWitness latent reachable

def finiteForgetfulTransformation :
    FaithfulTransformation finiteEnrichedView finiteReducedView where
  transform := Prod.fst
  reachable := fun latent _reachable => finiteReducedReachable latent.1
  contract_exact := fun _latent _reachable => rfl

def finiteEmbeddingTransformation :
    FaithfulTransformation finiteReducedView finiteEnrichedView where
  transform := fun memory => (memory, false)
  reachable := fun memory _reachable => finiteEnrichedReachableFalse memory
  contract_exact := fun _memory _reachable => rfl

theorem finiteForgetfulCollapsesPhases (memory : Bool) :
    finiteForgetfulTransformation.transform (memory, false) =
      finiteForgetfulTransformation.transform (memory, true) :=
  rfl

theorem finiteForgetfulTransformation_notInjective :
    Function.Injective finiteForgetfulTransformation.transform → False := by
  intro injective
  exact finiteEnrichedPhases_distinct false (injective rfl)

theorem finiteEmbeddingMissesTruePhase
    (memory reduced : Bool) :
    finiteEmbeddingTransformation.transform reduced ≠ (memory, true) := by
  intro same
  have impossible := congrArg Prod.snd same
  cases impossible

theorem finiteForgetfulAfterEmbedding (memory : Bool) :
    finiteForgetfulTransformation.transform
        (finiteEmbeddingTransformation.transform memory) = memory :=
  rfl

theorem finiteEmbeddingAfterForgetful_ne_onTruePhase (memory : Bool) :
    finiteEmbeddingTransformation.transform
        (finiteForgetfulTransformation.transform (memory, true)) ≠
      (memory, true) :=
  finiteEnrichedPhases_distinct memory

def finiteForgetfulDynamicTransformation :
    DynamicTransformation finiteEnrichedView finiteReducedView where
  faithful := finiteForgetfulTransformation
  inputMap := id
  modelInput_exact := fun _source => rfl
  seed_exact := fun _covered => rfl
  predict_exact := fun _latent _reachable _input => rfl

structure FiniteDynamicEquivalence : Type where
  forward : DynamicTransformation finiteReducedView finiteEnrichedView
  backward : DynamicTransformation finiteEnrichedView finiteReducedView
  left_inverse :
    (memory : FiniteReducedLatent) →
    ReachableLatent finiteCoverage finiteReducedDynamics memory →
    backward.faithful.transform (forward.faithful.transform memory) = memory
  right_inverse :
    (latent : FiniteEnrichedLatent) →
    ReachableLatent finiteCoverage finiteEnrichedDynamics latent →
    forward.faithful.transform (backward.faithful.transform latent) = latent

theorem finiteNoDynamicEmbedding :
    DynamicTransformation finiteReducedView finiteEnrichedView → False := by
  intro transformation
  let covered : CoveredSource finiteCoverage :=
    finiteCoveredSource (false, false)
  have seedExact := transformation.seed_target_exact covered
  change transformation.faithful.transform false = (false, false) at seedExact
  have predictExact := transformation.predict_exact
    false (finiteReducedReachable false) false
  change transformation.faithful.transform false =
    (finiteXor (transformation.faithful.transform false).1 false,
      !(transformation.faithful.transform false).2) at predictExact
  have phasesEqual : (false, false) = (false, true) := by
    calc
      (false, false) = transformation.faithful.transform false := seedExact.symm
      _ = (finiteXor (transformation.faithful.transform false).1 false,
            !(transformation.faithful.transform false).2) := predictExact
      _ = (finiteXor (false, false).1 false, !(false, false).2) :=
        congrArg
          (fun latent : Bool × Bool =>
            (finiteXor latent.1 false, !latent.2)) seedExact
      _ = (false, true) := rfl
  exact finiteEnrichedPhases_distinct false phasesEqual

theorem finiteRefinements_notDynamicallyEquivalent :
    FiniteDynamicEquivalence → False := by
  intro equivalence
  exact finiteNoDynamicEmbedding equivalence.forward

end ConstitutiveCircularity.Examples.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Examples.Latent.FiniteReducedLatent
#print axioms ConstitutiveCircularity.Examples.Latent.FiniteEnrichedLatent
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedDynamics
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedDynamics
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedRefinement
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedRefinement
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedReachable
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedReachableFalse
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedReachableTrue
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedHistoryLength
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedReachableFalse_historyLength
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedReachableTrue_historyLength
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedReachableHistories_differentParity
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedPhases_distinct
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedPhases_same_abstraction
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedRolloutExact
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedRolloutExact
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedView
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedView
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulTransformation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEmbeddingTransformation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulCollapsesPhases
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulTransformation_notInjective
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEmbeddingMissesTruePhase
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulAfterEmbedding
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEmbeddingAfterForgetful_ne_onTruePhase
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulDynamicTransformation
#print axioms ConstitutiveCircularity.Examples.Latent.FiniteDynamicEquivalence
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNoDynamicEmbedding
#print axioms ConstitutiveCircularity.Examples.Latent.finiteRefinements_notDynamicallyEquivalent
/- AXIOM_AUDIT_END -/
