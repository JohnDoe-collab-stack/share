import ConstitutiveCircularity.Examples.Latent.FiniteObstructions
import ConstitutiveCircularity.Latent.FiniteAlignmentCertificate
import ConstitutiveCircularity.Latent.AlignmentTransformation

/-!
# A finite exact-alignment example

The Boolean contract is realized by two genuinely different reachable latent
systems.  Positive executions exhibit a contract distinction, the dynamic
forgetful map preserves it, and an exhaustive finite certificate supplies a
receipt for every reachable reduced transition.  A second branch shows why
proof-relevant `Unit`/`Bool` admissions cannot be collapsed merely because all
finite outcomes agree.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Examples.Latent

open ConstitutiveSearch
open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveSearch.ContinuationSignatures.Latent

def finiteFalseExecution :
    ExecutedRun finitePositiveContract (false, false) [false]
      (false, true) [false] :=
  .cons (perform finitePositiveContract (false, false) false ())
    (.nil (false, true))

def finiteTrueExecution :
    ExecutedRun finitePositiveContract (true, false) [false]
      (true, true) [false] :=
  .cons (perform finitePositiveContract (true, false) false ())
    (.nil (true, true))

def finiteTerminalBehavioralSeparator :
    FutureSeparator finitePositiveContract (false, true) (true, true) where
  requests := []
  different := by
    intro same
    have impossible := congrArg Outcome.read same
    cases impossible

theorem finiteReducedExecutedRunsDistinct :
    Grouping.Continuation.run finiteReducedDynamics.predict false [false] ≠
      Grouping.Continuation.run finiteReducedDynamics.predict true [false] :=
  finiteReducedRefinement.executedRunsDistinctOfFutureSeparator
    (finiteCoveredSource (false, false))
    (finiteCoveredSource (true, false))
    finiteFalseExecution finiteTrueExecution finiteTerminalBehavioralSeparator

theorem finiteEnrichedExecutedRunsDistinct :
    Grouping.Continuation.run finiteEnrichedDynamics.predict
        (false, false) [false] ≠
      Grouping.Continuation.run finiteEnrichedDynamics.predict
        (true, false) [false] :=
  finiteEnrichedRefinement.executedRunsDistinctOfFutureSeparator
    (finiteCoveredSource (false, false))
    (finiteCoveredSource (true, false))
    finiteFalseExecution finiteTrueExecution finiteTerminalBehavioralSeparator

def finiteAlignmentAbstraction : ContractAbstraction finiteCoverage :=
  .equivalent
    { LeftMemory := Bool
      RightMemory := Bool
      left := finiteCoveredContractMemory
      right := finiteCoveredContractMemory }

def finiteAlignmentTransformation :
    Transformation finiteAlignmentAbstraction
      finiteEnrichedDynamics finiteReducedDynamics
      finiteEnrichedRefinement finiteReducedRefinement where
  transform := finiteForgetfulTransformation.transform
  reachable := finiteForgetfulTransformation.reachable
  contract_exact := by
    intro latent _reachable
    exact
      (ContractMemoryEquivalence.forward_identity
        finiteCoveredContractMemory latent.1).symm

def finiteAlignmentDynamicTransformation :
    DynamicTransformation
      (ReachableContractView.ofLeftRefinement
        finiteAlignmentAbstraction finiteEnrichedRefinement)
      (ReachableContractView.ofRightRefinement
        finiteAlignmentAbstraction finiteReducedRefinement) where
  faithful := finiteAlignmentTransformation.toFaithful
  inputMap := finiteForgetfulDynamicTransformation.inputMap
  modelInput_exact := finiteForgetfulDynamicTransformation.modelInput_exact
  seed_exact := finiteForgetfulDynamicTransformation.seed_exact
  predict_exact := finiteForgetfulDynamicTransformation.predict_exact

theorem finiteDynamicTransformationPreservesExecutedDistinction :
    Grouping.Continuation.run finiteReducedDynamics.predict false [false] ≠
      Grouping.Continuation.run finiteReducedDynamics.predict true [false] :=
  finiteAlignmentDynamicTransformation.executedRunsDistinctOfFutureSeparator
    (finiteCoveredSource (false, false))
    (finiteCoveredSource (true, false))
    finiteFalseExecution finiteTrueExecution finiteTerminalBehavioralSeparator

def finiteBoolCode : FiniteLatentCode Bool where
  capacity := 2
  encodeCode := fun value =>
    match value with
    | false => ⟨0, by decide⟩
    | true => ⟨1, by decide⟩
  injective := by
    intro left right same
    cases left <;> cases right
    · rfl
    · have impossible := congrArg Fin.val same
      cases impossible
    · have impossible := congrArg Fin.val same
      cases impossible
    · rfl
  decEq := Bool.decEq

def finiteBoolActions : FiniteMemoryPresentation Bool where
  decEq := Bool.decEq
  values := [false, true]
  complete := by
    intro value
    cases value
    · exact .head _
    · exact .tail false (.head [])
  nodup := by decide

def finiteReducedModelInputs : FiniteModelInputs finiteReducedDynamics where
  values := [false, true]
  decEq := Bool.decEq
  complete := by
    intro covered
    change covered.1.1 ∈ [false, true]
    cases covered.1.1
    · exact .head _
    · exact .tail false (.head [])
  sound := by
    intro input _member
    cases input
    · exact ⟨finiteCoveredSource (false, false), ⟨rfl⟩⟩
    · exact ⟨finiteCoveredSource (true, false), ⟨rfl⟩⟩
  nodup := finiteBoolActions.nodup

def finiteReducedClosure : FiniteClosure finiteReducedDynamics :=
  FiniteClosure.construct finiteBoolCode finiteBoolActions finiteReducedModelInputs

def finiteReducedFiniteCertificate : FiniteCertificate finiteReducedDynamics where
  closure := finiteReducedClosure

def finiteReducedReachableEnumerated
    (latent : Bool)
    (_reachable : ReachableLatent finiteCoverage finiteReducedDynamics latent) :
    PositiveMem latent finiteReducedClosure.allReachableLatents := by
  cases latent
  · change PositiveMem false [true, false]
    exact .tail true (.head [])
  · change PositiveMem true [true, false]
    exact .head _

def finiteActionEnumerated (input : Bool) :
    PositiveMem input finiteBoolActions.values := by
  cases input
  · exact .head _
  · exact .tail false (.head [])

def finiteReducedAlignmentCertificate :
    FiniteExactAlignmentCertificate finiteBehavioralMinimality.realization
      finiteReducedDynamics where
  refinement := finiteReducedRefinement
  finite := finiteReducedFiniteCertificate
  reachableEnumerated := finiteReducedReachableEnumerated
  actionEnumerated := finiteActionEnumerated

theorem finiteReducedEveryReachablePairExact
    (latent : Bool)
    (reachable : ReachableLatent finiteCoverage finiteReducedDynamics latent)
    (input : Bool) :
    finiteReducedAlignmentCertificate.refinement.abstract
        (finiteReducedAlignmentCertificate.receiptForReachable
          latent reachable input).output =
      finiteBehavioralMinimality.reduced.next
        (finiteReducedAlignmentCertificate.refinement.abstract latent) input :=
  finiteReducedAlignmentCertificate.reachablePairExact latent reachable input

def finiteAdmissionCoverage : Coverage finiteAdmissionContract where
  Covered := fun _source => Unit
  nextCovered := fun covered _input => ⟨covered.1, ()⟩
  next_exact := fun _covered _input => rfl

def finiteAdmissionCoveredSource (source : Bool) :
    CoveredSource finiteAdmissionCoverage :=
  ⟨source, ()⟩

def finiteAdmissionIdentityRealization :
    ExactRealization finiteAdmissionContract Bool where
  reduced := finiteAdmissionContract
  project := id
  forward := fun _source _input witness => witness
  backward := fun _source _input witness => witness
  backward_forward := fun _source _input _witness => rfl
  forward_backward := fun _source _input _witness => rfl
  next_exact := fun _source _input => rfl
  event_exact := fun _source _input => rfl
  read_exact := fun _source => rfl

def finiteAdmissionDynamics :
    NeuralDynamics finiteAdmissionCoverage Bool Bool where
  modelInput := id
  encode := id
  predict := fun latent _input => latent

def finiteAdmissionRefinement :
    Refinement finiteAdmissionCoverage finiteAdmissionIdentityRealization
      finiteAdmissionDynamics where
  abstract := id
  initial_exact := fun _covered => rfl
  predict_exact := fun _latent _reachable _input => rfl

def finiteAdmissionFalseExecution :
    ExecutedRun finiteAdmissionContract false [()] false [()] :=
  .cons (perform finiteAdmissionContract false () ()) (.nil false)

def finiteAdmissionTrueExecution :
    ExecutedRun finiteAdmissionContract true [()] true [()] :=
  .cons (perform finiteAdmissionContract true () false) (.nil true)

theorem finiteAdmissionAlignedRunsDistinct :
    Grouping.Continuation.run finiteAdmissionDynamics.predict false [()] ≠
      Grouping.Continuation.run finiteAdmissionDynamics.predict true [()] :=
  finiteAdmissionRefinement.executedRunsDistinctOfAdmissionSeparator
    (finiteAdmissionCoveredSource false)
    (finiteAdmissionCoveredSource true)
    finiteAdmissionFalseExecution finiteAdmissionTrueExecution
    finiteAdmissionWitnessSeparator

theorem finiteAdmissionNoContractAbstraction :
    ContractAbstraction finiteAdmissionCoverage → False :=
  AdmissionWitnessSeparator.noContractAbstraction
    finiteAdmissionWitnessSeparator finiteAdmissionFutureEquivalent
      finiteAdmissionCoverage

end ConstitutiveCircularity.Examples.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Examples.Latent.finiteFalseExecution
#print axioms ConstitutiveCircularity.Examples.Latent.finiteTrueExecution
#print axioms ConstitutiveCircularity.Examples.Latent.finiteTerminalBehavioralSeparator
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedExecutedRunsDistinct
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedExecutedRunsDistinct
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAlignmentAbstraction
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAlignmentTransformation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAlignmentDynamicTransformation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteDynamicTransformationPreservesExecutedDistinction
#print axioms ConstitutiveCircularity.Examples.Latent.finiteBoolCode
#print axioms ConstitutiveCircularity.Examples.Latent.finiteBoolActions
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedModelInputs
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedClosure
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedFiniteCertificate
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedReachableEnumerated
#print axioms ConstitutiveCircularity.Examples.Latent.finiteActionEnumerated
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedAlignmentCertificate
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedEveryReachablePairExact
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionCoverage
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionCoveredSource
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionIdentityRealization
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionDynamics
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionRefinement
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionFalseExecution
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionTrueExecution
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionAlignedRunsDistinct
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAdmissionNoContractAbstraction
/- AXIOM_AUDIT_END -/
