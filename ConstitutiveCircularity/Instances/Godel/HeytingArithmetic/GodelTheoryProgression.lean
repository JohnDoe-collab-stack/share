import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HistoryGodel
import ConstitutiveCircularity.Instances.Godel.OperationalClosure

/-!
# Executed progression of positively sound Gödel theories

One step consumes the exact sentence and truth witness produced at its source
stage.  It stores that sentence as the newest occurrence of the target history,
constructs its checked proof there, and executes a fresh Gödel production for
the target proof regime.  No projection changes the theory implicitly.
-/

set_option autoImplicit false
set_option linter.defProp false
set_option linter.unusedVariables false
set_option linter.checkUnivs false

namespace ConstitutiveCircularity.Instances.Godel
namespace HeytingArithmetic

open StrongPerimetralTurning
open ConstitutiveSearch.ContinuationSignatures

set_option maxRecDepth 1000000
set_option maxHeartbeats 500000

abbrev HistoryCheckedProof
    (history : TheoryHistory)
    (sentence : Sentence) : Type :=
  CheckedSentenceProof Sentence.quote (historyProofCheck history) sentence

abbrev HistoryGodelExecution
    {history : TheoryHistory}
    (sound : SoundTheoryHistory history) :=
  ExecutedGodelProduction
    (soundHistoryEffectiveGodelSystem sound).toGodelSyntax
    (soundHistoryEffectiveGodelSystem sound).unprovabilityFormula
    (soundHistoryEffectiveGodelSystem sound).toGodelInterpretation

abbrev godelSuccessorHistory
    {history : TheoryHistory}
    {sound : SoundTheoryHistory history}
    (sourceExecution : HistoryGodelExecution sound) : TheoryHistory :=
  .extend history sourceExecution.witness.production.sentence

/-- The semantic certificate of the successor consumes the truth witness of
    the exact canonical source production. -/
def soundGodelSuccessor
    {history : TheoryHistory}
    (sourceSound : SoundTheoryHistory history)
    (sourceExecution : HistoryGodelExecution sourceSound) :
    SoundTheoryHistory (godelSuccessorHistory sourceExecution) :=
  .extend sourceSound sourceExecution.witness.trueWitness

/-- The source sentence is proved at the successor by its newest positive
    postulate occurrence. -/
def historyGodelSentenceProofAtSuccessor
    {history : TheoryHistory}
    {sourceSound : SoundTheoryHistory history}
    (sourceExecution : HistoryGodelExecution sourceSound) :
    HistoryCheckedProof (godelSuccessorHistory sourceExecution)
      sourceExecution.witness.production.sentence :=
  newestHistoryCheckedProof history sourceExecution.witness.production.sentence

/-- One exact source production followed by its positive theory extension and
    the freshly executed production of the extended theory. -/
structure ExecutedGodelTheoryProgression
    {history : TheoryHistory}
    (sourceSound : SoundTheoryHistory history) where
  sourceExecution : HistoryGodelExecution sourceSound
  sourceExecutionExact : sourceExecution = soundHistoryGodelExecution sourceSound
  targetSound :
    SoundTheoryHistory
      (.extend history sourceExecution.witness.production.sentence)
  targetSoundExact :
    targetSound =
      SoundTheoryHistory.extend sourceSound sourceExecution.witness.trueWitness
  oldSentenceProofAtTarget :
    HistoryCheckedProof
      (.extend history sourceExecution.witness.production.sentence)
      sourceExecution.witness.production.sentence
  oldSentenceProofAtTargetExact :
    oldSentenceProofAtTarget =
      newestHistoryCheckedProof history
        sourceExecution.witness.production.sentence
  targetExecution : HistoryGodelExecution targetSound
  targetExecutionExact :
    targetExecution = soundHistoryGodelExecution targetSound

/-- Execute a progression step from the retained master execution of the
    source stage.  The equality records that this retained value is the
    canonical execution without replacing it by a fresh computation. -/
def executeGodelTheoryProgressionFrom
    {history : TheoryHistory}
    (sourceSound : SoundTheoryHistory history)
    (sourceExecution : HistoryGodelExecution sourceSound)
    (sourceExecutionExact :
      sourceExecution = soundHistoryGodelExecution sourceSound) :
    ExecutedGodelTheoryProgression sourceSound :=
  let targetSound :
      SoundTheoryHistory
        (.extend history sourceExecution.witness.production.sentence) :=
    soundGodelSuccessor sourceSound sourceExecution
  { sourceExecution := sourceExecution
    sourceExecutionExact := sourceExecutionExact
    targetSound := targetSound
    targetSoundExact := rfl
    oldSentenceProofAtTarget :=
      historyGodelSentenceProofAtSuccessor sourceExecution
    oldSentenceProofAtTargetExact := rfl
    targetExecution := soundHistoryGodelExecution targetSound
    targetExecutionExact := rfl }

/-- The retained-execution constructor stores its received source execution
    itself, rather than an extensionally equal reconstruction. -/
theorem executeGodelTheoryProgressionFrom_sourceExecution
    {history : TheoryHistory}
    (sourceSound : SoundTheoryHistory history)
    (sourceExecution : HistoryGodelExecution sourceSound)
    (sourceExecutionExact :
      sourceExecution = soundHistoryGodelExecution sourceSound) :
    (executeGodelTheoryProgressionFrom sourceSound sourceExecution
      sourceExecutionExact).sourceExecution = sourceExecution :=
  rfl

/-- Execute the canonical first step determined by a sound history. -/
def executeGodelTheoryProgression
    {history : TheoryHistory}
    (sourceSound : SoundTheoryHistory history) :
    ExecutedGodelTheoryProgression sourceSound :=
  executeGodelTheoryProgressionFrom sourceSound
    (soundHistoryGodelExecution sourceSound) rfl

namespace ExecutedGodelTheoryProgression

variable {history : TheoryHistory}
  {sourceSound : SoundTheoryHistory history}
  (progression : ExecutedGodelTheoryProgression sourceSound)

abbrev targetHistory : TheoryHistory :=
  .extend history progression.sourceExecution.witness.production.sentence

theorem sourceExecution_is_master :
    progression.sourceExecution = soundHistoryGodelExecution sourceSound :=
  progression.sourceExecutionExact

theorem targetSound_reuses_source_truth :
    progression.targetSound =
      SoundTheoryHistory.extend sourceSound
        progression.sourceExecution.witness.trueWitness :=
  progression.targetSoundExact

theorem oldSentenceProof_is_newest_axiom :
    progression.oldSentenceProofAtTarget =
      newestHistoryCheckedProof history
        progression.sourceExecution.witness.production.sentence :=
  progression.oldSentenceProofAtTargetExact

theorem targetExecution_is_master :
    progression.targetExecution =
      soundHistoryGodelExecution progression.targetSound :=
  progression.targetExecutionExact

def sourceUnprovable :
    HistoryCheckedProof history
        progression.sourceExecution.witness.production.sentence → Empty :=
  progression.sourceExecution.witness.unprovable

def preserveOldProof
    {sentence : Sentence}
    (proof : HistoryCheckedProof history sentence) :
    HistoryCheckedProof progression.targetHistory sentence :=
  historyCheckedProofPreserved proof

def oldTruthToTargetProof :
    historyTruth progression.sourceExecution.witness.production.sentence →
      HistoryCheckedProof progression.targetHistory
        progression.sourceExecution.witness.production.sentence :=
  fun _truth => progression.oldSentenceProofAtTarget

def targetTrue :
    historyTruth progression.targetExecution.witness.production.sentence :=
  progression.targetExecution.witness.trueWitness

def targetUnprovable :
    HistoryCheckedProof progression.targetHistory
        progression.targetExecution.witness.production.sentence → Empty :=
  progression.targetExecution.witness.unprovable

def oldUnprovableAndTargetProof :
    (HistoryCheckedProof history
        progression.sourceExecution.witness.production.sentence → Empty) ×
      HistoryCheckedProof progression.targetHistory
        progression.sourceExecution.witness.production.sentence :=
  ⟨progression.sourceUnprovable, progression.oldSentenceProofAtTarget⟩

theorem successiveGodelSentences_ne :
    progression.sourceExecution.witness.production.sentence ≠
      progression.targetExecution.witness.production.sentence := by
  intro sameSentence
  have targetProof :
      HistoryCheckedProof progression.targetHistory
        progression.targetExecution.witness.production.sentence :=
    Eq.mp
      (congrArg (HistoryCheckedProof progression.targetHistory) sameSentence)
      progression.oldSentenceProofAtTarget
  exact nomatch progression.targetUnprovable targetProof

def rejectUniformReverseProofTransport
    (reverse : ∀ sentence : Sentence,
      HistoryCheckedProof progression.targetHistory sentence →
        HistoryCheckedProof history sentence) : Empty :=
  progression.sourceUnprovable
    (reverse progression.sourceExecution.witness.production.sentence
      progression.oldSentenceProofAtTarget)

/-! ## Representation-level constructions at the source stage -/

abbrev sourceOperationalSeparationPackage :=
  godelOperationalSeparationPackage progression.sourceExecution

abbrev sourceOperationalGroupingWithoutRead :=
  godelOperationalGroupingWithoutRead progression.sourceExecution

def sourceComputedGroupingToProducedCompleteness
    (preservation : DirectedTerminalReadoutPreservation
      (godelOperationalRealization progression.sourceExecution)
      progression.sourceOperationalGroupingWithoutRead.leftTerminal
      progression.sourceOperationalGroupingWithoutRead.rightTerminal) :
    ExecutedGodelProducedCompleteness progression.sourceExecution.witness :=
  godelComputedGroupingToProducedCompleteness
    progression.sourceExecution preservation

def rejectSourceComputedGrouping
    (preservation : DirectedTerminalReadoutPreservation
      (godelOperationalRealization progression.sourceExecution)
      progression.sourceOperationalGroupingWithoutRead.leftTerminal
      progression.sourceOperationalGroupingWithoutRead.rightTerminal) : Empty :=
  rejectGodelComputedGroupingToEmpty progression.sourceExecution preservation

abbrev sourceTerminalSeparator :=
  progression.sourceOperationalSeparationPackage.terminalSeparator

theorem sourceExactRealizationSeparatesTerminals
    {Memory : Type}
    (realization : ExactRealization
      (godelClosureContract progression.sourceExecution) Memory) :
    realization.project
        progression.sourceOperationalGroupingWithoutRead.leftTerminal ≠
      realization.project
        progression.sourceOperationalGroupingWithoutRead.rightTerminal :=
  godelEveryExactRealizationSeparatesTerminals
    progression.sourceExecution realization

/-! ## The same constructions for the freshly produced target witness -/

abbrev targetOperationalSeparationPackage :=
  godelOperationalSeparationPackage progression.targetExecution

abbrev targetOperationalGroupingWithoutRead :=
  godelOperationalGroupingWithoutRead progression.targetExecution

def targetComputedGroupingToProducedCompleteness
    (preservation : DirectedTerminalReadoutPreservation
      (godelOperationalRealization progression.targetExecution)
      progression.targetOperationalGroupingWithoutRead.leftTerminal
      progression.targetOperationalGroupingWithoutRead.rightTerminal) :
    ExecutedGodelProducedCompleteness progression.targetExecution.witness :=
  godelComputedGroupingToProducedCompleteness
    progression.targetExecution preservation

def rejectTargetComputedGrouping
    (preservation : DirectedTerminalReadoutPreservation
      (godelOperationalRealization progression.targetExecution)
      progression.targetOperationalGroupingWithoutRead.leftTerminal
      progression.targetOperationalGroupingWithoutRead.rightTerminal) : Empty :=
  rejectGodelComputedGroupingToEmpty progression.targetExecution preservation

abbrev targetTerminalSeparator :=
  progression.targetOperationalSeparationPackage.terminalSeparator

theorem targetExactRealizationSeparatesTerminals
    {Memory : Type}
    (realization : ExactRealization
      (godelClosureContract progression.targetExecution) Memory) :
    realization.project
        progression.targetOperationalGroupingWithoutRead.leftTerminal ≠
      realization.project
        progression.targetOperationalGroupingWithoutRead.rightTerminal :=
  godelEveryExactRealizationSeparatesTerminals
    progression.targetExecution realization

end ExecutedGodelTheoryProgression

/-! ## Compilable finite iteration -/

structure SoundGodelTheoryStage where
  history : TheoryHistory
  sound : SoundTheoryHistory history
  execution : HistoryGodelExecution sound
  executionExact : execution = soundHistoryGodelExecution sound

namespace SoundGodelTheoryStage

def initial : SoundGodelTheoryStage :=
  { history := .root
    sound := rootSoundTheoryHistory
    execution := soundHistoryGodelExecution rootSoundTheoryHistory
    executionExact := rfl }

def progression (stage : SoundGodelTheoryStage) :
    ExecutedGodelTheoryProgression stage.sound :=
  executeGodelTheoryProgressionFrom stage.sound stage.execution
    stage.executionExact

/-- A stage progression consumes the execution retained by that stage. -/
theorem progression_sourceExecution_eq (stage : SoundGodelTheoryStage) :
    stage.progression.sourceExecution = stage.execution :=
  rfl

/-- The target stage is formed from the exact outputs retained by one executed
    progression step. -/
def progressionTarget
    {stage : SoundGodelTheoryStage}
    (step : ExecutedGodelTheoryProgression stage.sound) :
    SoundGodelTheoryStage :=
  { history := step.targetHistory
    sound := step.targetSound
    execution := step.targetExecution
    executionExact := step.targetExecutionExact }

def next (stage : SoundGodelTheoryStage) : SoundGodelTheoryStage :=
  progressionTarget stage.progression

/-- The successor retains the target execution produced by the source step. -/
theorem next_execution_eq_targetExecution (stage : SoundGodelTheoryStage) :
    stage.next.execution = stage.progression.targetExecution :=
  rfl

def advance : SoundGodelTheoryStage → Nat → SoundGodelTheoryStage
  | stage, 0 => stage
  | stage, Nat.succ steps => (advance stage steps).next

def tower (height : Nat) : SoundGodelTheoryStage :=
  advance initial height

/-- A finite trace is indexed by the stage actually produced by its preceding
    step.  Its successor constructor can therefore consume only that produced
    stage, never an independently reconstructed stage with the same intended
    depth. -/
inductive ExecutedGodelTheoryTrace
    (source : SoundGodelTheoryStage) :
    Nat → SoundGodelTheoryStage → Type
  | zero : ExecutedGodelTheoryTrace source 0 source
  | succ {depth : Nat} {current : SoundGodelTheoryStage} :
      ExecutedGodelTheoryTrace source depth current →
      (step : ExecutedGodelTheoryProgression current.sound) →
      ExecutedGodelTheoryTrace source (Nat.succ depth)
        (progressionTarget step)

/-- Transport a source proof through the exact progression steps retained by
    the trace.  The successor case consumes the stored step itself; it does
    not reconstruct a progression from the endpoint history. -/
def ExecutedGodelTheoryTrace.preserveProof
    {source target : SoundGodelTheoryStage}
    {depth : Nat}
    (trace : ExecutedGodelTheoryTrace source depth target)
    {sentence : Sentence}
    (proof : HistoryCheckedProof source.history sentence) :
    HistoryCheckedProof target.history sentence :=
  match trace with
  | .zero => proof
  | .succ previous step =>
      step.preserveOldProof (previous.preserveProof proof)

/-- The result of a finite execution retains both its produced endpoint and
    the exact trace that produced it. -/
abbrev ExecutedGodelTheoryRun
    (source : SoundGodelTheoryStage)
    (depth : Nat) : Type :=
  Sigma fun target : SoundGodelTheoryStage =>
    ExecutedGodelTheoryTrace source depth target

/-- Execute and retain the complete finite chain.  The recursive case obtains
    its next source from the endpoint returned by the recursive execution. -/
def executedTrace
    (source : SoundGodelTheoryStage) :
    (depth : Nat) → ExecutedGodelTheoryRun source depth
  | 0 => ⟨source, .zero⟩
  | Nat.succ depth =>
      let previous := executedTrace source depth
      let step := previous.fst.progression
      ⟨progressionTarget step, .succ previous.snd step⟩

/-- The endpoint produced by the shared trace agrees with the simpler
    endpoint-only iterator.  This theorem compares the two APIs after the
    execution; `executedTrace` itself never calls `advance`. -/
theorem executedTrace_target_eq_advance
    (source : SoundGodelTheoryStage)
    (depth : Nat) :
    (executedTrace source depth).fst = advance source depth := by
  induction depth with
  | zero => rfl
  | succ depth inductionHypothesis =>
      change progressionTarget
          ((executedTrace source depth).fst.progression) =
        (advance source depth).next
      rw [inductionHypothesis]
      rfl

def preserveProof
    (stage : SoundGodelTheoryStage)
    (steps : Nat)
    {sentence : Sentence}
    (proof : HistoryCheckedProof stage.history sentence) :
    HistoryCheckedProof (advance stage steps).history sentence :=
  let executed := executedTrace stage steps
  let producedProof : HistoryCheckedProof executed.fst.history sentence :=
    executed.snd.preserveProof proof
  Eq.mp
    (congrArg (fun target : SoundGodelTheoryStage =>
      HistoryCheckedProof target.history sentence)
      (executedTrace_target_eq_advance stage steps))
    producedProof

def currentSentenceProvedAtNext (stage : SoundGodelTheoryStage) :
    HistoryCheckedProof stage.next.history
      stage.execution.witness.production.sentence :=
  stage.progression.oldSentenceProofAtTarget

def currentSentenceUnprovable (stage : SoundGodelTheoryStage) :
    HistoryCheckedProof stage.history
        stage.execution.witness.production.sentence → Empty :=
  stage.execution.witness.unprovable

theorem currentAndNextSentences_ne (stage : SoundGodelTheoryStage) :
    stage.execution.witness.production.sentence ≠
      stage.next.execution.witness.production.sentence :=
  stage.progression.successiveGodelSentences_ne

abbrev currentOperationalSeparationPackage (stage : SoundGodelTheoryStage) :=
  godelOperationalSeparationPackage stage.execution

abbrev currentOperationalGroupingWithoutRead (stage : SoundGodelTheoryStage) :=
  godelOperationalGroupingWithoutRead stage.execution

abbrev currentTerminalSeparator (stage : SoundGodelTheoryStage) :=
  stage.currentOperationalSeparationPackage.terminalSeparator

theorem everyExactRealizationSeparatesCurrentTerminals
    (stage : SoundGodelTheoryStage)
    {Memory : Type}
    (realization : ExactRealization
      (godelClosureContract stage.execution) Memory) :
    realization.project stage.currentOperationalGroupingWithoutRead.leftTerminal ≠
      realization.project stage.currentOperationalGroupingWithoutRead.rightTerminal :=
  godelEveryExactRealizationSeparatesTerminals stage.execution realization

end SoundGodelTheoryStage

end HeytingArithmetic
end ConstitutiveCircularity.Instances.Godel
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HistoryCheckedProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HistoryGodelExecution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.godelSuccessorHistory
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceExecution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceExecutionExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetSound
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetSoundExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldSentenceProofAtTarget
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldSentenceProofAtTargetExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExecution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExecutionExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundGodelSuccessor
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyGodelSentenceProofAtSuccessor
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.executeGodelTheoryProgressionFrom
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.executeGodelTheoryProgressionFrom_sourceExecution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.executeGodelTheoryProgression
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetHistory
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceExecution_is_master
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceUnprovable
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetSound_reuses_source_truth
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldSentenceProof_is_newest_axiom
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExecution_is_master
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.preserveOldProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldTruthToTargetProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetTrue
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetUnprovable
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldUnprovableAndTargetProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.successiveGodelSentences_ne
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.rejectUniformReverseProofTransport
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceOperationalSeparationPackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceOperationalGroupingWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceComputedGroupingToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.rejectSourceComputedGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceTerminalSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceExactRealizationSeparatesTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetOperationalSeparationPackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetOperationalGroupingWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetComputedGroupingToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.rejectTargetComputedGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetTerminalSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExactRealizationSeparatesTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.history
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.sound
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.execution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executionExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.initial
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progression
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progressionTarget
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progression_sourceExecution_eq
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.next
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.next_execution_eq_targetExecution
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.advance
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.tower
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.zero
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.succ
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.preserveProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryRun
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace_target_eq_advance
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.preserveProof
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.currentSentenceProvedAtNext
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.currentSentenceUnprovable
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.currentAndNextSentences_ne
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.currentOperationalSeparationPackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.currentOperationalGroupingWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.currentTerminalSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.everyExactRealizationSeparatesCurrentTerminals
/- AXIOM_AUDIT_END -/
