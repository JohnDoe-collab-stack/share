import ConstitutiveCircularity.Latent.ConstitutivePersistenceAlignment
import ConstitutiveCircularity.Examples.Latent.FiniteAlignment

/-!
# Finite constitutive persistence of latent dynamics

The enriched finite latent is carried to the reduced latent through the exact
aligned forgetful transformation.  The example keeps both sides of the
result: phases inside one contract-memory fiber may be forgotten, while two
different memories remain separated and no aligned reverse dynamic step can
exist.  A second positive contract instantiates the admission separator.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Examples.Latent

open ConstitutiveSearch
open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveSearch.ContinuationSignatures.Latent
open StrongPerimetralTurning

/-! ## Existing finite alignment as a constitutive passage -/

def finiteEnrichedConstitutiveNode :
    ConstitutiveLatentNode finiteCoverage
      finiteAlignmentAbstraction.contractMinimality :=
  ConstitutiveLatentNode.ofLeftRefinement
    finiteAlignmentAbstraction finiteEnrichedRefinement

def finiteReducedConstitutiveNode :
    ConstitutiveLatentNode finiteCoverage
      finiteAlignmentAbstraction.contractMinimality :=
  ConstitutiveLatentNode.ofRightRefinement
    finiteAlignmentAbstraction finiteReducedRefinement

def finiteForgetfulConstitutiveStep :
    ConstitutiveLatentStep
      finiteEnrichedConstitutiveNode finiteReducedConstitutiveNode :=
  finiteAlignmentDynamicTransformation

def finiteConstitutiveSeedPersistence :=
  singleConstitutiveLatentSeedPersistence
    finiteForgetfulConstitutiveStep
    (finiteCoveredSource (false, false))

def finiteConstitutiveRunPersistence :=
  singleConstitutiveLatentRunPersistence
    finiteForgetfulConstitutiveStep
    (finiteCoveredSource (false, false)) [false]

theorem finiteConstitutiveRun_target_exact :
    (carryConstitutiveLatentHistory
        (History.single finiteForgetfulConstitutiveStep)
        (constitutiveLatentRunRealization
          finiteEnrichedConstitutiveNode
          (finiteCoveredSource (false, false)) [false])).latent =
      Grouping.Continuation.run finiteReducedDynamics.predict false [false] :=
  singleConstitutiveLatentRun_target_exact
    finiteForgetfulConstitutiveStep
    (finiteCoveredSource (false, false)) [false]

def finiteReducedIdentityStep :
    ConstitutiveLatentStep
      finiteReducedConstitutiveNode finiteReducedConstitutiveNode :=
  DynamicTransformation.identity finiteReducedConstitutiveNode.view

def finiteForgetfulThenIdentityHistory :
    ConstitutiveLatentPassage
      finiteEnrichedConstitutiveNode finiteReducedConstitutiveNode :=
  History.append
    (History.single finiteForgetfulConstitutiveStep)
    (History.single finiteReducedIdentityStep)

def finiteComposedRunPersistence :=
  constitutiveLatentPersistence finiteForgetfulThenIdentityHistory
    (constitutiveLatentRunRealization
      finiteEnrichedConstitutiveNode
      (finiteCoveredSource (false, false)) [false])

/-- The second factor consumes exactly the target produced by the first one. -/
def finiteReducedIdentityRunPersistence :=
  singleConstitutiveLatentPersistence finiteReducedIdentityStep
    (carryConstitutiveLatentHistory
      (History.single finiteForgetfulConstitutiveStep)
      (constitutiveLatentRunRealization
        finiteEnrichedConstitutiveNode
        (finiteCoveredSource (false, false)) [false]))

/-- The generic persistence composition reconstructs the two-step history. -/
def finiteComposedRunPersistenceByComposition :=
  composedConstitutiveLatentPersistence
    (History.single finiteForgetfulConstitutiveStep)
    (History.single finiteReducedIdentityStep)
    (constitutiveLatentRunRealization
      finiteEnrichedConstitutiveNode
      (finiteCoveredSource (false, false)) [false])

theorem finiteComposedRunPersistenceByComposition_passage_exact :
    finiteComposedRunPersistenceByComposition.passage =
      finiteForgetfulThenIdentityHistory :=
  composedConstitutiveLatentPersistence_passage_exact
    (History.single finiteForgetfulConstitutiveStep)
    (History.single finiteReducedIdentityStep)
    (constitutiveLatentRunRealization
      finiteEnrichedConstitutiveNode
      (finiteCoveredSource (false, false)) [false])

theorem finiteComposedRunPersistenceByComposition_target_exact :
    (constitutiveLatentAction.carry finiteForgetfulThenIdentityHistory
        (constitutiveLatentRunRealization
          finiteEnrichedConstitutiveNode
          (finiteCoveredSource (false, false)) [false])) =
      carryConstitutiveLatentHistory
        (History.single finiteReducedIdentityStep)
        (carryConstitutiveLatentHistory
          (History.single finiteForgetfulConstitutiveStep)
          (constitutiveLatentRunRealization
            finiteEnrichedConstitutiveNode
            (finiteCoveredSource (false, false)) [false])) :=
  composedConstitutiveLatentPersistence_target_exact
    (History.single finiteForgetfulConstitutiveStep)
    (History.single finiteReducedIdentityStep)
    (constitutiveLatentRunRealization
      finiteEnrichedConstitutiveNode
      (finiteCoveredSource (false, false)) [false])
    (carryConstitutiveLatentHistory
      (History.single finiteForgetfulConstitutiveStep)
      (constitutiveLatentRunRealization
        finiteEnrichedConstitutiveNode
        (finiteCoveredSource (false, false)) [false]))
    (carryConstitutiveLatentHistory
      (History.single finiteReducedIdentityStep)
      (carryConstitutiveLatentHistory
        (History.single finiteForgetfulConstitutiveStep)
        (constitutiveLatentRunRealization
          finiteEnrichedConstitutiveNode
          (finiteCoveredSource (false, false)) [false])))
    finiteConstitutiveRunPersistence
    finiteReducedIdentityRunPersistence
    rfl
    rfl

theorem finiteComposedRun_carry_exact :
    carryConstitutiveLatentHistory finiteForgetfulThenIdentityHistory
        (constitutiveLatentRunRealization
          finiteEnrichedConstitutiveNode
          (finiteCoveredSource (false, false)) [false]) =
      carryConstitutiveLatentHistory
        (History.single finiteReducedIdentityStep)
        (carryConstitutiveLatentHistory
          (History.single finiteForgetfulConstitutiveStep)
          (constitutiveLatentRunRealization
            finiteEnrichedConstitutiveNode
            (finiteCoveredSource (false, false)) [false])) :=
  carryConstitutiveLatentHistory_append
    (History.single finiteForgetfulConstitutiveStep)
    (History.single finiteReducedIdentityStep)
    (constitutiveLatentRunRealization
      finiteEnrichedConstitutiveNode
      (finiteCoveredSource (false, false)) [false])

theorem finiteForgetfulPassage_noLeftCancellation
    (continuation :
      ConstitutiveLatentPassage
        finiteReducedConstitutiveNode finiteEnrichedConstitutiveNode) :
    History.append
        (History.single finiteForgetfulConstitutiveStep) continuation ≠
      (History.root : ConstitutiveLatentPassage
        finiteEnrichedConstitutiveNode finiteEnrichedConstitutiveNode) :=
  singleConstitutiveLatentPassage_noLeftInverse
    finiteForgetfulConstitutiveStep continuation

theorem finiteConstitutiveMemoriesDistinctAfterTransport :
    (carryConstitutiveLatentHistory
        (History.single finiteForgetfulConstitutiveStep)
        (constitutiveLatentSeedRealization finiteEnrichedConstitutiveNode
          (finiteCoveredSource (false, false)))).latent ≠
      (carryConstitutiveLatentHistory
        (History.single finiteForgetfulConstitutiveStep)
        (constitutiveLatentSeedRealization finiteEnrichedConstitutiveNode
          (finiteCoveredSource (true, false)))).latent := by
  apply carriedConstitutiveLatent_memories_distinct
  intro same
  cases same

def finiteFalsePersistentFutureRun :=
  persistentLatentRunTarget finiteForgetfulConstitutiveStep
    (finiteCoveredSource (false, false)) [false]

def finiteTruePersistentFutureRun :=
  persistentLatentRunTarget finiteForgetfulConstitutiveStep
    (finiteCoveredSource (true, false)) [false]

theorem finitePersistentFutureSeparatedTargets :
    (carryConstitutiveLatentHistory
        (History.single finiteForgetfulConstitutiveStep)
        (constitutiveLatentRunRealization finiteEnrichedConstitutiveNode
          (finiteCoveredSource (false, false)) [false])).latent ≠
      (carryConstitutiveLatentHistory
        (History.single finiteForgetfulConstitutiveStep)
        (constitutiveLatentRunRealization finiteEnrichedConstitutiveNode
          (finiteCoveredSource (true, false)) [false])).latent :=
  DynamicTransformation.persistentTargetRunsDistinctOfFutureSeparator
    finiteAlignmentDynamicTransformation
    (finiteCoveredSource (false, false))
    (finiteCoveredSource (true, false))
    [false] [false] finiteTerminalBehavioralSeparator
    finiteFalsePersistentFutureRun finiteTruePersistentFutureRun

theorem finiteConstitutiveStep_collapsesPhases (memory : Bool) :
    finiteForgetfulConstitutiveStep.faithful.transform (memory, false) =
      finiteForgetfulConstitutiveStep.faithful.transform (memory, true) :=
  finiteForgetfulCollapsesPhases memory

/-! ## The aligned passage has no dynamic reverse -/

def finiteAlignedReverseToSimple
    (reverse : DynamicTransformation
      finiteReducedConstitutiveNode.view
      finiteEnrichedConstitutiveNode.view) :
    DynamicTransformation finiteReducedView finiteEnrichedView where
  faithful :=
    { transform := reverse.faithful.transform
      reachable := reverse.faithful.reachable
      contract_exact := by
        intro latent reachable
        have alignedExact :=
          reverse.faithful.contract_exact latent reachable
        change finiteAlignmentAbstraction.toContractLeft
            (finiteEnrichedRefinement.abstract
              (reverse.faithful.transform latent)) =
          finiteAlignmentAbstraction.toContractRight
            (finiteReducedRefinement.abstract latent) at alignedExact
        change finiteEnrichedRefinement.abstract
            (reverse.faithful.transform latent) =
          finiteReducedRefinement.abstract latent
        have leftIdentity :
            finiteAlignmentAbstraction.toContractLeft
                (finiteEnrichedRefinement.abstract
                  (reverse.faithful.transform latent)) =
              finiteEnrichedRefinement.abstract
                (reverse.faithful.transform latent) :=
          ContractMemoryEquivalence.forward_identity
            finiteCoveredContractMemory _
        have rightIdentity :
            finiteAlignmentAbstraction.toContractRight
                (finiteReducedRefinement.abstract latent) =
              finiteReducedRefinement.abstract latent :=
          rfl
        exact leftIdentity.symm.trans (alignedExact.trans rightIdentity) }
  inputMap := reverse.inputMap
  modelInput_exact := reverse.modelInput_exact
  seed_exact := reverse.seed_exact
  predict_exact := reverse.predict_exact

theorem finiteNoAlignmentDynamicEmbedding :
    DynamicTransformation
      finiteReducedConstitutiveNode.view
      finiteEnrichedConstitutiveNode.view → False := by
  intro reverse
  exact finiteNoDynamicEmbedding (finiteAlignedReverseToSimple reverse)

/-! ## A positive admission-sensitive persistence instance -/

def finitePositiveAdmissionAllow (source : Bool) (_input : Unit) : Type :=
  match source with
  | false => Unit
  | true => Bool

def finitePositiveAdmissionDecision (source : Bool) (input : Unit) :
    PSum (finitePositiveAdmissionAllow source input)
      (finitePositiveAdmissionAllow source input → False) :=
  match source with
  | false => .inl ()
  | true => .inl false

def finitePositiveAdmissionContract :
    FutureContract Bool Unit Unit Bool where
  next := fun source _input => source
  event := fun _source _input => ()
  read := id
  Allow := finitePositiveAdmissionAllow
  decision := finitePositiveAdmissionDecision

def finitePositiveAdmissionBasis :
    FiniteFutureBasis finitePositiveAdmissionContract where
  tests := [[]]
  complete := by
    intro left right agree requests
    have same : left = right :=
      congrArg Outcome.read (agree [] (.head _))
    cases same
    rfl

def finitePositiveAdmissionSignature (memory : Bool) :
    List (Outcome Unit Bool) :=
  [.stop memory]

def finitePositiveAdmissionBehavior :
    BehavioralPresentation finitePositiveAdmissionContract Bool where
  basis := finitePositiveAdmissionBasis
  project := id
  next := fun memory _input => memory
  event := fun _memory _input => ()
  read := id
  next_exact := fun _source _input => rfl
  event_exact := fun _source _input => rfl
  read_exact := fun _source => rfl
  signatureOfMemory := finitePositiveAdmissionSignature
  signature_project := fun _source => rfl
  signature_injective := by
    intro left right same
    change ([Outcome.stop left] : List (Outcome Unit Bool)) =
      [Outcome.stop right] at same
    have sameHead := congrArg List.head? same
    change some (Outcome.stop left) = some (Outcome.stop right) at sameHead
    exact congrArg Outcome.read (Option.some.inj sameHead)

def finitePositiveAdmissionPresentation :
    AdmissionPresentation finitePositiveAdmissionBehavior where
  Allow := finitePositiveAdmissionAllow
  decision := finitePositiveAdmissionDecision
  transport := fun source input =>
    ExactTypeTransport.reflexive
      (finitePositiveAdmissionAllow source input)

def finitePositiveAdmissionMinimality :
    BehavioralMinimality finitePositiveAdmissionContract Bool where
  behavior := finitePositiveAdmissionBehavior
  admission := finitePositiveAdmissionPresentation

def finitePositiveAdmissionCoverage :
    Coverage finitePositiveAdmissionContract where
  Covered := fun _source => Unit
  nextCovered := fun covered _input => ⟨covered.1, ()⟩
  next_exact := fun _covered _input => rfl

def finitePositiveAdmissionCoveredSource (source : Bool) :
    CoveredSource finitePositiveAdmissionCoverage :=
  ⟨source, ()⟩

def finitePositiveAdmissionCoveredMemory :
    CoveredContractMemory finitePositiveAdmissionCoverage Bool where
  minimality := finitePositiveAdmissionMinimality
  covered :=
    { coverMemory := fun memory =>
        ⟨finitePositiveAdmissionCoveredSource memory, rfl⟩ }

def finitePositiveAdmissionAbstraction :
    ContractAbstraction finitePositiveAdmissionCoverage :=
  .equivalent
    { LeftMemory := Bool
      RightMemory := Bool
      left := finitePositiveAdmissionCoveredMemory
      right := finitePositiveAdmissionCoveredMemory }

def finitePositiveAdmissionDynamics :
    NeuralDynamics finitePositiveAdmissionCoverage Bool Bool where
  modelInput := id
  encode := id
  predict := fun latent _input => latent

def finitePositiveAdmissionRefinement :
    Refinement finitePositiveAdmissionCoverage
      finitePositiveAdmissionMinimality.realization
      finitePositiveAdmissionDynamics where
  abstract := id
  initial_exact := fun _covered => rfl
  predict_exact := fun _latent _reachable _input => rfl

def finitePositiveAdmissionLeftView :=
  ReachableContractView.ofLeftRefinement
    finitePositiveAdmissionAbstraction finitePositiveAdmissionRefinement

def finitePositiveAdmissionRightView :=
  ReachableContractView.ofRightRefinement
    finitePositiveAdmissionAbstraction finitePositiveAdmissionRefinement

def finitePositiveAdmissionLeftNode :
    ConstitutiveLatentNode finitePositiveAdmissionCoverage
      finitePositiveAdmissionAbstraction.contractMinimality :=
  ConstitutiveLatentNode.ofLeftRefinement
    finitePositiveAdmissionAbstraction finitePositiveAdmissionRefinement

def finitePositiveAdmissionRightNode :
    ConstitutiveLatentNode finitePositiveAdmissionCoverage
      finitePositiveAdmissionAbstraction.contractMinimality :=
  ConstitutiveLatentNode.ofRightRefinement
    finitePositiveAdmissionAbstraction finitePositiveAdmissionRefinement

def finitePositiveAdmissionTransformation :
    DynamicTransformation
      finitePositiveAdmissionLeftView finitePositiveAdmissionRightView where
  faithful :=
    { transform := id
      reachable := fun _latent reachable => reachable
      contract_exact := by
        intro latent _reachable
        exact ContractMemoryEquivalence.forward_identity
          finitePositiveAdmissionCoveredMemory latent }
  inputMap := id
  modelInput_exact := fun _source => rfl
  seed_exact := fun _covered => rfl
  predict_exact := fun _latent _reachable _input => rfl

def finitePositiveAdmissionStep : ConstitutiveLatentStep
    finitePositiveAdmissionLeftNode finitePositiveAdmissionRightNode :=
  finitePositiveAdmissionTransformation

def finitePositiveAdmissionSeparator :
    AdmissionWitnessSeparator finitePositiveAdmissionContract false true where
  input := ()
  incompatible := finiteNoExactTypeTransportUnitBool

def finiteFalsePersistentAdmissionRun :=
  persistentLatentRunTarget finitePositiveAdmissionStep
    (finitePositiveAdmissionCoveredSource false) []

def finiteTruePersistentAdmissionRun :=
  persistentLatentRunTarget finitePositiveAdmissionStep
    (finitePositiveAdmissionCoveredSource true) []

theorem finitePersistentAdmissionSeparatedTargets :
    finiteFalsePersistentAdmissionRun.targetRealization.latent ≠
      finiteTruePersistentAdmissionRun.targetRealization.latent :=
  DynamicTransformation.persistentTargetRunsDistinctOfAdmissionSeparator
    finitePositiveAdmissionTransformation
    (finitePositiveAdmissionCoveredSource false)
    (finitePositiveAdmissionCoveredSource true)
    [] [] finitePositiveAdmissionSeparator
    finiteFalsePersistentAdmissionRun finiteTruePersistentAdmissionRun

end ConstitutiveCircularity.Examples.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Examples.Latent.finiteEnrichedConstitutiveNode
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedConstitutiveNode
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulConstitutiveStep
#print axioms ConstitutiveCircularity.Examples.Latent.finiteConstitutiveSeedPersistence
#print axioms ConstitutiveCircularity.Examples.Latent.finiteConstitutiveRunPersistence
#print axioms ConstitutiveCircularity.Examples.Latent.finiteConstitutiveRun_target_exact
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedIdentityStep
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulThenIdentityHistory
#print axioms ConstitutiveCircularity.Examples.Latent.finiteComposedRunPersistence
#print axioms ConstitutiveCircularity.Examples.Latent.finiteReducedIdentityRunPersistence
#print axioms ConstitutiveCircularity.Examples.Latent.finiteComposedRunPersistenceByComposition
#print axioms ConstitutiveCircularity.Examples.Latent.finiteComposedRunPersistenceByComposition_passage_exact
#print axioms ConstitutiveCircularity.Examples.Latent.finiteComposedRunPersistenceByComposition_target_exact
#print axioms ConstitutiveCircularity.Examples.Latent.finiteComposedRun_carry_exact
#print axioms ConstitutiveCircularity.Examples.Latent.finiteForgetfulPassage_noLeftCancellation
#print axioms ConstitutiveCircularity.Examples.Latent.finiteConstitutiveMemoriesDistinctAfterTransport
#print axioms ConstitutiveCircularity.Examples.Latent.finiteFalsePersistentFutureRun
#print axioms ConstitutiveCircularity.Examples.Latent.finiteTruePersistentFutureRun
#print axioms ConstitutiveCircularity.Examples.Latent.finitePersistentFutureSeparatedTargets
#print axioms ConstitutiveCircularity.Examples.Latent.finiteConstitutiveStep_collapsesPhases
#print axioms ConstitutiveCircularity.Examples.Latent.finiteAlignedReverseToSimple
#print axioms ConstitutiveCircularity.Examples.Latent.finiteNoAlignmentDynamicEmbedding
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionAllow
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionDecision
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionContract
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionBasis
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionSignature
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionBehavior
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionPresentation
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionMinimality
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionCoverage
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionCoveredSource
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionCoveredMemory
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionAbstraction
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionDynamics
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionRefinement
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionLeftView
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionRightView
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionLeftNode
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionRightNode
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionTransformation
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionStep
#print axioms ConstitutiveCircularity.Examples.Latent.finitePositiveAdmissionSeparator
#print axioms ConstitutiveCircularity.Examples.Latent.finiteFalsePersistentAdmissionRun
#print axioms ConstitutiveCircularity.Examples.Latent.finiteTruePersistentAdmissionRun
#print axioms ConstitutiveCircularity.Examples.Latent.finitePersistentAdmissionSeparatedTargets
/- AXIOM_AUDIT_END -/
