import Tests.Godel.GodelOperationalClosureDependencies
import ConstitutiveCircularity.Instances.Godel.OperationalPerimetralBridge

set_option genInjectivity false
namespace ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression
open StrongPerimetralTurning ConstitutiveSearch ConstitutiveSearch.ContinuationSignatures
open ConstitutiveCircularity.Instances.Godel

/-- A nonempty executed collision exists when the fixed contract permits it. -/
def trivialContract : FutureContract ClosurePole Unit Unit Unit where
  next := fun source _ => source
  event := fun _ _ => ()
  read := fun _ => ()
  Allow := fun _ _ => Unit
  decision := fun _ _ => .inl ()

def trivialReduced : FutureContract Unit Unit Unit Unit where
  next := fun _ _ => ()
  event := fun _ _ => ()
  read := fun _ => ()
  Allow := fun _ _ => Unit
  decision := fun _ _ => .inl ()

def trivialRealization : ExactRealization trivialContract Unit where
  reduced := trivialReduced
  project := fun _ => ()
  forward := fun _ _ witness => witness
  backward := fun _ _ witness => witness
  backward_forward := fun _ _ _ => rfl
  forward_backward := fun _ _ _ => rfl
  next_exact := fun _ _ => rfl
  event_exact := fun _ _ => rfl
  read_exact := fun _ => rfl

def trivialExecutedGrouping :
    ExecutedCommonMemoryGrouping trivialRealization .left .right where
  trace := ⟨(), []⟩
  leftTerminal := .left
  leftEvents := [()]
  leftRun := .cons (perform trivialContract .left () ()) (.nil ClosurePole.left)
  rightTerminal := .right
  rightEvents := [()]
  rightRun := .cons (perform trivialContract .right () ()) (.nil ClosurePole.right)
  terminalCollision := rfl

theorem trivial_grouping_read_exact :
    trivialContract.read trivialExecutedGrouping.leftTerminal =
      trivialContract.read trivialExecutedGrouping.rightTerminal :=
  trivialExecutedGrouping.terminalReadEqual

variable {coding : GodelDiagonalSyntax} {formula : coding.UnaryFormula}
  {interpretation : GodelProvabilityInterpretation coding formula}
  (execution : ExecutedGodelProduction coding formula interpretation)

def history_exists_independently := godelOperationalH1 (godelPositiveExecutionCore execution)

theorem production_origin_is_executed :
    (history_exists_independently execution).occurrenceOrigin
        (history_exists_independently execution).productionOccurrence =
      .executed (godelPositiveExecutionCore execution).occurrences.selfApplyOccurrence :=
  (history_exists_independently execution).productionOrigin

theorem certification_origin_is_executed :
    (history_exists_independently execution).occurrenceOrigin
        (history_exists_independently execution).certificationOccurrence =
      .executed (godelPositiveExecutionCore execution).occurrences.certifyOccurrence :=
  (history_exists_independently execution).certificationOrigin

theorem continuation_origin_is_generated :
    (history_exists_independently execution).occurrenceOrigin
        (history_exists_independently execution).continuationOccurrence =
      .generatedContinuation :=
  (history_exists_independently execution).continuationOrigin

theorem H1_occurrences_remain_distinct :
    let h1 := history_exists_independently execution
    h1.productionOccurrence ≠ h1.certificationOccurrence ∧
      h1.certificationOccurrence ≠ h1.continuationOccurrence ∧
      h1.productionOccurrence ≠ h1.continuationOccurrence :=
  ⟨(history_exists_independently execution).productionCertificationDistinct,
    (history_exists_independently execution).certificationContinuationDistinct,
    (history_exists_independently execution).productionContinuationDistinct⟩

theorem H1_has_exactly_the_three_roles
    (occurrence : History.Occurrence (history_exists_independently execution).history) :
    occurrence = (history_exists_independently execution).productionOccurrence ∨
      occurrence = (history_exists_independently execution).certificationOccurrence ∨
      occurrence = (history_exists_independently execution).continuationOccurrence :=
  (history_exists_independently execution).occurrenceExhaustive occurrence

/-- The Godel runtime itself supplies the positive countermodel to an
event-only obstruction: the two executed close runs share operational memory
before any readout-preservation law is imposed. -/
def operational_collision_without_read := godelOperationalGroupingWithoutRead execution

/-- The separator is indexed by, and consumes, the grouping value supplied by
the caller rather than reconstructing the canonical grouping internally. -/
def separator_from_computed_grouping :
    FutureSeparator (godelClosureContract execution)
      (operational_collision_without_read execution).leftTerminal
      (operational_collision_without_read execution).rightTerminal :=
  godelTerminalSeparatorFromGrouping execution
    (operational_collision_without_read execution)

/-- The canonical package stores one grouping occurrence and exposes only the
separator derived from that stored occurrence. -/
def operational_separation_package :=
  godelOperationalSeparationPackage execution

theorem operational_separation_package_reuses_computed_grouping :
    (operational_separation_package execution).grouping =
      operational_collision_without_read execution :=
  rfl

theorem packaged_terminal_separator_is_derived_from_stored_grouping :
    (operational_separation_package execution).terminalSeparator =
      godelTerminalSeparatorFromGrouping execution
        (operational_separation_package execution).grouping :=
  rfl

theorem packaged_terminal_separator_is_immediate :
    (operational_separation_package execution).terminalSeparator.requests = [] :=
  rfl

theorem operational_adapter_reuses_the_computed_contract :
    (godelOperationalRealization execution).reduced.next =
        (godelOperationalRealizationWithoutRead execution).reduced.next ∧
      (godelOperationalRealization execution).reduced.event =
        (godelOperationalRealizationWithoutRead execution).reduced.event ∧
      (godelOperationalRealization execution).reduced.Allow =
        (godelOperationalRealizationWithoutRead execution).reduced.Allow ∧
      (godelOperationalRealization execution).reduced.decision =
        (godelOperationalRealizationWithoutRead execution).reduced.decision :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem operational_adapter_reuses_the_projection :
    (godelOperationalRealization execution).project =
      (godelOperationalRealizationWithoutRead execution).project :=
  rfl

/-- The concrete operational collision is exposed through the generic
readout-free grouping API without rebuilding either run. -/
def computed_operational_grouping := godelExecutedOperationalGrouping execution

theorem computed_operational_grouping_keeps_the_executed_request :
    (computed_operational_grouping execution).requests =
      [godelCloseRequest execution] :=
  rfl

theorem computed_operational_grouping_reuses_both_runs :
    (computed_operational_grouping execution).leftRun =
        (operational_collision_without_read execution).leftRun ∧
      (computed_operational_grouping execution).rightRun =
        (operational_collision_without_read execution).rightRun :=
  ⟨rfl, rfl⟩

theorem computed_operational_grouping_keeps_the_collision :
    (computed_operational_grouping execution).terminalCollision =
      (operational_collision_without_read execution).terminalCollision :=
  rfl

def computed_grouping_directed_bridge
    (preservation : DirectedTerminalReadoutPreservation
      (godelOperationalRealization execution)
      (operational_collision_without_read execution).leftTerminal
      (operational_collision_without_read execution).rightTerminal) :
    ExecutedGodelProducedCompleteness execution.witness :=
  godelComputedGroupingToProducedCompleteness execution preservation

def computed_grouping_directed_rejection
    (preservation : DirectedTerminalReadoutPreservation
      (godelOperationalRealization execution)
      (operational_collision_without_read execution).leftTerminal
      (operational_collision_without_read execution).rightTerminal) : Empty :=
  rejectGodelComputedGroupingToEmpty execution preservation

theorem operational_collision_without_read_is_nonempty :
    (operational_collision_without_read execution).requests ≠ [] :=
  (operational_collision_without_read execution).nonempty

theorem operational_collision_without_read_is_computed :
    Grouping.Continuation.run
        (godelOperationalRealizationWithoutRead execution).reduced.next
        ((godelOperationalRealizationWithoutRead execution).project (semanticSource execution))
        [godelCloseRequest execution] =
      Grouping.Continuation.run
        (godelOperationalRealizationWithoutRead execution).reduced.next
        ((godelOperationalRealizationWithoutRead execution).project (syntacticSource execution))
        [godelCloseRequest execution] :=
  (operational_collision_without_read execution).terminalCollision

theorem operational_events_do_not_separate_the_poles :
    (operational_collision_without_read execution).leftEvents =
      (operational_collision_without_read execution).rightEvents :=
  godelOperationalGroupingWithoutRead_events_equal execution

def adding_terminal_read_exact_is_rejected
    (reducedRead : GodelOperationalMemory execution → Type)
    (readExact : ∀ source,
      (godelClosureContract execution).read source =
        reducedRead (godelOperationalProject execution source)) : Empty :=
  rejectGodelTerminalReadExactToEmpty execution reducedRead readExact

theorem sources_keep_the_same_H1 :
    (semanticSource execution).h1 = history_exists_independently execution ∧
      (syntacticSource execution).h1 = history_exists_independently execution := ⟨rfl, rfl⟩

theorem sources_keep_the_same_master_core :
    (semanticSource execution).core = (syntacticSource execution).core := rfl

theorem rich_initial_sources_are_distinct :
    semanticSource execution ≠ syntacticSource execution :=
  semanticSource_ne_syntacticSource execution

def operationalActivePole : GodelOperationalMemory execution → Option ClosurePole
  | .active _ _ pole _ => some pole
  | .grouped _ _ _ => none

theorem operational_initial_memories_are_distinct :
    (godelOperationalRealizationWithoutRead execution).project (semanticSource execution) ≠
      (godelOperationalRealizationWithoutRead execution).project (syntacticSource execution) := by
  intro same
  have poles := congrArg (operationalActivePole execution) same
  cases poles

theorem close_changes_the_phase :
    (semanticSource execution).phase = .active ∧
      (godelRuntimeNext execution (semanticSource execution) .close).phase = .terminal :=
  ⟨rfl, rfl⟩

theorem rich_terminal_sources_remain_distinct :
    (operational_collision_without_read execution).leftTerminal ≠
      (operational_collision_without_read execution).rightTerminal := by
  intro same
  have poles := congrArg GodelClosureSource.pole same
  cases poles

theorem terminal_separator_is_immediate :
    (godelTerminalSeparator execution).requests = [] := rfl

theorem continue_constructs_the_next_history :
    (godelOpenRuntime execution .left).terminal.history =
      (semanticSource execution).history.extend := rfl

theorem identity_preserves_roles :
    ((godelIdentityRealization execution).project (semanticSource execution)).pole = .left ∧
      ((godelIdentityRealization execution).project (syntacticSource execution)).pole = .right := ⟨rfl, rfl⟩

/-- Each layer consumes the prior value. Both runs are constructed from the
two separately authorized steps and remain open in the identity realization. -/
def positiveExecution :=
  let context := godelReceivedClosureContext execution
  let action := godelSearchCloseAction context
  let authorization := godelAuthorizeCloseAction action
  let decomposition := godelDecomposeCloseAction authorization
  (GodelExecutedCloseAction.execute : GodelExecutedCloseAction decomposition)

theorem positive_execution_uses_singleton :
    (positiveExecution execution).leftRun.toAdmitted =
      Grouping.Continuation.Admitted.cons
        (godelAuthorizeCloseAction (godelSearchCloseAction (godelReceivedClosureContext execution))).left
        (.nil _) := rfl

theorem exact_identity_outputs_stay_distinct :
    godelRuntimeRun execution (semanticSource execution) [godelCloseRequest execution] ≠
      godelRuntimeRun execution (syntacticSource execution) [godelCloseRequest execution] :=
  godelIdentity_close_outputs_distinct execution

variable {execution} {Memory : Type}
  {realization : ExactRealization (godelClosureContract execution) Memory}

theorem kernel_direct_read_client
    (grouping : ExecutedCommonMemoryGrouping realization (semanticSource execution) (syntacticSource execution)) :
    interpretation.Truth execution.witness.production.sentence = coding.Proof execution.witness.production.sentence := by
  have projections := grouping.projectedTerminalsEqual
  have terminalReads := (realization.read_exact grouping.leftTerminal).trans
    ((congrArg realization.reduced.read projections).trans (realization.read_exact grouping.rightTerminal).symm)
  have leftStable := (congrArg (godelClosureContract execution).read grouping.leftRun.terminal_eq_run).trans
    (read_run execution _ grouping.requests)
  have rightStable := (congrArg (godelClosureContract execution).read grouping.rightRun.terminal_eq_run).trans
    (read_run execution _ grouping.requests)
  exact leftStable.symm.trans (terminalReads.trans rightStable)

theorem all_futures_is_a_parallel_consequence
    (grouping : ExecutedCommonMemoryGrouping realization (semanticSource execution) (syntacticSource execution)) :
    FutureEquivalent (godelClosureContract execution) grouping.leftTerminal grouping.rightTerminal :=
  grouping.terminalFutureEquivalent

theorem historical_wrapper_keeps_singleton (closure : OperationalSameRegimeClosureAt execution realization) :
    closure.executedGrouping.requests = [godelCloseRequest execution] := closure.requests_exact

def produced_completeness_precedes_rejection
    (closure : OperationalSameRegimeClosureAt execution realization) :
    ExecutedGodelProducedCompleteness execution.witness :=
  godelOperationalClosureToProducedCompleteness closure

theorem every_exact_realization_separates
    (realization : ExactRealization (godelClosureContract execution) Memory) :
    Grouping.Continuation.run realization.reduced.next
        (realization.project (semanticSource execution)) [godelCloseRequest execution] ≠
      Grouping.Continuation.run realization.reduced.next
        (realization.project (syntacticSource execution)) [godelCloseRequest execution] :=
  godelExactRuntimeRejectsCommonTerminalMemory execution realization

theorem every_exact_realization_separates_produced_terminals
    (realization : ExactRealization (godelClosureContract execution) Memory) :
    realization.project (operational_collision_without_read execution).leftTerminal ≠
      realization.project (operational_collision_without_read execution).rightTerminal :=
  godelEveryExactRealizationSeparatesTerminals execution realization

variable (execution)
def historical_bridge_consumes_the_same_core :=
  let core := godelPositiveExecutionCore execution
  let h1 := godelOperationalH1 core
  godelOperationalPerimetralBridge core h1

theorem bridge_is_exhaustive_forward
    (occurrence : History.Occurrence (history_exists_independently execution).history) :
    (historical_bridge_consumes_the_same_core execution).transport.backward
        ((historical_bridge_consumes_the_same_core execution).transport.forward occurrence) = occurrence :=
  (historical_bridge_consumes_the_same_core execution).transport.forwardBackward occurrence

theorem bridge_is_exhaustive_backward
    (occurrence : History.Occurrence (godelPerimetralContinuation execution).history) :
    (historical_bridge_consumes_the_same_core execution).transport.forward
        ((historical_bridge_consumes_the_same_core execution).transport.backward occurrence) = occurrence :=
  (historical_bridge_consumes_the_same_core execution).transport.backwardForward occurrence

theorem bridge_preserves_both_immediate_orders :
    let bridge := historical_bridge_consumes_the_same_core execution
    let h1 := history_exists_independently execution
    History.OccurrenceNext (bridge.transport.forward h1.productionOccurrence)
        (bridge.transport.forward h1.certificationOccurrence) ∧
      History.OccurrenceNext (bridge.transport.forward h1.certificationOccurrence)
        (bridge.transport.forward h1.continuationOccurrence) :=
  ⟨(historical_bridge_consumes_the_same_core execution).productionNextCertification,
    (historical_bridge_consumes_the_same_core execution).certificationNextContinuation⟩

theorem bridge_maps_the_three_roles :
    let bridge := historical_bridge_consumes_the_same_core execution
    let h1 := history_exists_independently execution
    bridge.transport.forward h1.productionOccurrence = bridge.affirmative.productionOccurrence ∧
      bridge.transport.forward h1.certificationOccurrence = bridge.affirmative.certificationOccurrence ∧
      bridge.transport.forward h1.continuationOccurrence = bridge.affirmative.continuationOccurrence :=
  ⟨(historical_bridge_consumes_the_same_core execution).productionExact,
    (historical_bridge_consumes_the_same_core execution).certificationExact,
    (historical_bridge_consumes_the_same_core execution).continuationExact⟩

-- Compatibility clients retain the public surface of the generic grouping.
#check ExecutedCommonMemoryGrouping.requests
#check ExecutedCommonMemoryGrouping.nonempty
#check ExecutedCommonMemoryGrouping.producedMemory
#check ExecutedCommonMemoryGrouping.rightProducesMemory
#check ExecutedCommonMemoryGrouping.leftTerminalExact
#check ExecutedCommonMemoryGrouping.rightTerminalExact
#check ExecutedCommonMemoryGrouping.leftEventsExact
#check ExecutedCommonMemoryGrouping.rightEventsExact
#check ExecutedCommonMemoryGrouping.projectedTerminalsEqual
#check ExecutedCommonMemoryGrouping.terminalReadEqual
#check ExecutedCommonMemoryGrouping.terminalFutureEquivalent
#check godelClosureContract
#check «initialize»
#check semanticSource
#check syntacticSource
#check godelRuntimePerform
#check godelRuntimeRun
#check godelIdentityRealization
#check godelOpenRuntime
#check godelOpenCloseRun
#check godelExactRunExact
#check godelExecutedGroupingToEndpointEquality
#check OperationalSameRegimeClosureAt
#check godelOperationalClosureToProducedCompleteness
#check rejectGodelOperationalClosureToEmpty
#check godelExactRuntimeRejectsCommonTerminalMemory
#check godelWitnessReadouts_ne
#check godelTerminalSeparatorFromGrouping
#check GodelOperationalSeparationPackage
#check godelOperationalSeparationPackage
#check godelTerminalSeparator
#check godelEveryExactRealizationSeparatesTerminals
#check GodelClosureSource.depth
#check GodelClosureSource.history
#check GodelClosureSource.provenance
#check GodelClosureSource.history_continue
#check GodelClosureSource.history_close
#check GodelClosureSource.provenance_continue
#check GodelClosureSource.provenance_close
#check GodelClosureSource.continueOccurrenceSplit
#check pole_run
#check read_run
#check endpointAt
#check godelEndpointAt_matches_perimeter
#check GodelClosureSource.perimetralEndpoint
#check GodelClosureSource.perimetralDifference
#check GodelClosureSource.perimetralProvenance_is_initial


-- Complete compatibility inventory against the base public declarations.
#check ConstitutiveCircularity.Instances.Godel.ClosurePole
#check ConstitutiveCircularity.Instances.Godel.endpointAt
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource
#check ConstitutiveCircularity.Instances.Godel.godelEndpointAt
#check ConstitutiveCircularity.Instances.Godel.GodelRuntimeState
#check ConstitutiveCircularity.Instances.Godel.«initialize»
#check ConstitutiveCircularity.Instances.Godel.semanticSource
#check ConstitutiveCircularity.Instances.Godel.syntacticSource
#check ConstitutiveCircularity.Instances.Godel.semanticSource_ne_syntacticSource
#check ConstitutiveCircularity.Instances.Godel.GodelRuntimeRequest
#check ConstitutiveCircularity.Instances.Godel.godelContinueRequest
#check ConstitutiveCircularity.Instances.Godel.godelCloseRequest
#check ConstitutiveCircularity.Instances.Godel.GodelRuntimeEvent
#check ConstitutiveCircularity.Instances.Godel.godelRuntimeNext
#check ConstitutiveCircularity.Instances.Godel.godelRuntimeEvent
#check ConstitutiveCircularity.Instances.Godel.GodelRuntimeAllow
#check ConstitutiveCircularity.Instances.Godel.godelRuntimeDecision
#check ConstitutiveCircularity.Instances.Godel.godelClosureContract
#check ConstitutiveCircularity.Instances.Godel.godelRuntimePerform
#check ConstitutiveCircularity.Instances.Godel.godelRuntimeRun
#check ConstitutiveCircularity.Instances.Godel.GodelReachableRuntime
#check ConstitutiveCircularity.Instances.Godel.godelIdentityRealization
#check ConstitutiveCircularity.Instances.Godel.godelOperationalReducedContract
#check ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead
#check ConstitutiveCircularity.Instances.Godel.godelOperationalRealizationWithoutRead
#check ConstitutiveCircularity.Instances.Godel.godelRuntimeNext_pole
#check ConstitutiveCircularity.Instances.Godel.pole_run
#check ConstitutiveCircularity.Instances.Godel.read_run
#check ConstitutiveCircularity.Instances.Godel.godel_read_semantic
#check ConstitutiveCircularity.Instances.Godel.godel_read_syntactic
#check ConstitutiveCircularity.Instances.Godel.godelCloseAuthorized
#check ConstitutiveCircularity.Instances.Godel.godelOpenCloseRun
#check ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead
#check ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead
#check ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead.toOperational
#check ConstitutiveCircularity.Instances.Godel.godelOperationalRealization
#check ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.toExecutedOperationalGrouping
#check ConstitutiveCircularity.Instances.Godel.godelExecutedOperationalGrouping
#check ConstitutiveCircularity.Instances.Godel.godelComputedGroupingToProducedCompleteness
#check ConstitutiveCircularity.Instances.Godel.rejectGodelComputedGroupingToEmpty
#check ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead_events_equal
#check ConstitutiveCircularity.Instances.Godel.godelOpenContinueRun
#check ConstitutiveCircularity.Instances.Godel.godelOpenRuntime
#check ConstitutiveCircularity.Instances.Godel.godelIdentity_close_outputs_distinct
#check ConstitutiveCircularity.Instances.Godel.godelExactRunExact
#check ConstitutiveCircularity.Instances.Godel.godelExecutedGroupingToEndpointEquality
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource.history
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource.provenance
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource.occurrences
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource.history_continue
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource.history_close
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource.provenance_continue
#check ConstitutiveCircularity.Instances.Godel.GodelClosureSource.continueOccurrenceSplit
#check ConstitutiveCircularity.Instances.Godel.initialize_history
#check ConstitutiveCircularity.Instances.Godel.godelEndpointAt_matches_perimeter
#check ConstitutiveCircularity.Instances.Godel.GodelInitializedAt
#check ConstitutiveCircularity.Instances.Godel.GodelInitializedAt.source
#check ConstitutiveCircularity.Instances.Godel.GodelInitializedAt.source_exact
#check ConstitutiveCircularity.Instances.Godel.GodelInitializedAt.source_history
#check ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt
#check ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.leftSource
#check ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.rightSource
#check ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.request
#check ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.leftSource_exact
#check ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.rightSource_exact
#check ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.sources_distinct
#check ConstitutiveCircularity.Instances.Godel.godelReceivedClosureContext
#check ConstitutiveCircularity.Instances.Godel.GodelSearchedCloseAction
#check ConstitutiveCircularity.Instances.Godel.godelSearchCloseAction
#check ConstitutiveCircularity.Instances.Godel.godelSearchedCloseAction_preservesHistory
#check ConstitutiveCircularity.Instances.Godel.godelSearchedCloseAction_preservesProvenance
#check ConstitutiveCircularity.Instances.Godel.GodelAuthorizedCloseAction
#check ConstitutiveCircularity.Instances.Godel.godelAuthorizeCloseAction
#check ConstitutiveCircularity.Instances.Godel.GodelDecomposedCloseAction
#check ConstitutiveCircularity.Instances.Godel.godelDecomposeCloseAction
#check ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction
#check ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.leftRun
#check ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.rightRun
#check ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.leftReducedTerminal
#check ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.rightReducedTerminal
#check ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.requests_exact
#check ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.grouping
#check ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt
#check ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.executedGrouping
#check ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.requests_exact
#check ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.producedMemory
#check ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.rightProducesMemory
#check ConstitutiveCircularity.Instances.Godel.godelOperationalClosureOfTerminalCollision
#check ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToEndpointEquality
#check ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToProducedCompleteness
#check ConstitutiveCircularity.Instances.Godel.rejectGodelOperationalClosureToEmpty
#check ConstitutiveCircularity.Instances.Godel.rejectGodelOperationalClosure
#check ConstitutiveCircularity.Instances.Godel.godelExactRuntimeRejectsCommonTerminalMemory
#check ConstitutiveSearch.ContinuationSignatures.identityRealization
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.producedMemory
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightProducesMemory
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.leftReducedAdmitted
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightReducedAdmitted
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.leftTerminalExact
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightTerminalExact
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.leftEventsExact
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightEventsExact
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.projectedTerminalsEqual
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.terminalReadEqual
#check ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.terminalFutureEquivalent
#check ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimeterResource
#check ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimeterCompatible
#check ConstitutiveCircularity.Instances.Godel.godelPerimeterNode
#check ConstitutiveCircularity.Instances.Godel.godelPerimeter
#check ConstitutiveCircularity.Instances.Godel.godelProductionPosition
#check ConstitutiveCircularity.Instances.Godel.godelCertificationPosition
#check ConstitutiveCircularity.Instances.Godel.godelProductionNextCertification
#check ConstitutiveCircularity.Instances.Godel.ExecutedGodelTotalLoop
#check ConstitutiveCircularity.Instances.Godel.ExecutedGodelTotalLoop.toProducedCompleteness
#check ConstitutiveCircularity.Instances.Godel.godelCircularPresentation
#check ConstitutiveCircularity.Instances.Godel.godelInitialDifference_is_witness
#check ConstitutiveCircularity.Instances.Godel.godelInitialProvenance
#check ConstitutiveCircularity.Instances.Godel.godelProvenance_retains_witness
#check ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimetralOccurrenceCorrespondence
#check ConstitutiveCircularity.Instances.Godel.executedGodelPerimetralOccurrenceCorrespondence
#check ConstitutiveCircularity.Instances.Godel.godelPerimetralPresentation
#check ConstitutiveCircularity.Instances.Godel.godelPerimetralContinuation
#check ConstitutiveCircularity.Instances.Godel.godelContinuation_sourceResource_is_continued
#check ConstitutiveCircularity.Instances.Godel.godelContinuation_sourceDifference_is_witness
#check ConstitutiveCircularity.Instances.Godel.godelContinuation_sourceProvenance_retains_witness
#check ConstitutiveCircularity.Instances.Godel.godelContinuationSourceProvenanceAtWitness
#check ConstitutiveCircularity.Instances.Godel.godelContinuationGeneratedStep
#check ConstitutiveCircularity.Instances.Godel.godelContinuation_targetResource_is_firstFree
#check ConstitutiveCircularity.Instances.Godel.godelContinuation_compatibility_is_leaveBoundary
#check ConstitutiveCircularity.Instances.Godel.godelFinalJunction_is_continuationToProduction
#check ConstitutiveCircularity.Instances.Godel.GodelAffirmativeConstitution
#check ConstitutiveCircularity.Instances.Godel.godelAffirmativeConstitution
#check ConstitutiveCircularity.Instances.Godel.GodelPositiveSameRegimeAdmission
#check ConstitutiveCircularity.Instances.Godel.godelFinalInterpretationOf
#check ConstitutiveCircularity.Instances.Godel.godelBilateralClosureAttemptOf
#check ConstitutiveCircularity.Instances.Godel.godelExplicitTotalizationOf
#check ConstitutiveCircularity.Instances.Godel.godelImplicitTotalizationOf
#check ConstitutiveCircularity.Instances.Godel.godelExplicitKernelOf
#check ConstitutiveCircularity.Instances.Godel.godelImplicitKernelOf
#check ConstitutiveCircularity.Instances.Godel.godelExplicitKernelToProducedCompleteness
#check ConstitutiveCircularity.Instances.Godel.godelImplicitKernelToProducedCompleteness
#check ConstitutiveCircularity.Instances.Godel.godelExplicitAdmissionToProducedCompleteness
#check ConstitutiveCircularity.Instances.Godel.godelImplicitAdmissionToProducedCompleteness
#check ConstitutiveCircularity.Instances.Godel.godelExplicitKernelToTotalLoop
#check ConstitutiveCircularity.Instances.Godel.godelImplicitKernelToTotalLoop
#check ConstitutiveCircularity.Instances.Godel.rejectGodelExplicitAdmissionToEmpty
#check ConstitutiveCircularity.Instances.Godel.rejectGodelImplicitAdmissionToEmpty
#check ConstitutiveCircularity.Instances.Godel.rejectGodelExplicitSameRegimeAdmission
#check ConstitutiveCircularity.Instances.Godel.rejectGodelImplicitSameRegimeAdmission
#check ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimetralCorrespondence
#check ConstitutiveCircularity.Instances.Godel.executedGodelPerimetralCorrespondence
#check ConstitutiveCircularity.Instances.Godel.effectiveGodelPerimetralCorrespondence

end ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.trivialContract
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.trivialReduced
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.trivialRealization
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.trivialExecutedGrouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.trivial_grouping_read_exact
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.history_exists_independently
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.production_origin_is_executed
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.certification_origin_is_executed
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.continuation_origin_is_generated
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.H1_occurrences_remain_distinct
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.H1_has_exactly_the_three_roles
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_collision_without_read
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_adapter_reuses_the_computed_contract
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_adapter_reuses_the_projection
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.computed_operational_grouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.computed_operational_grouping_keeps_the_executed_request
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.computed_operational_grouping_reuses_both_runs
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.computed_operational_grouping_keeps_the_collision
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.computed_grouping_directed_bridge
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.computed_grouping_directed_rejection
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_collision_without_read_is_nonempty
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_collision_without_read_is_computed
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_events_do_not_separate_the_poles
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.adding_terminal_read_exact_is_rejected
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.sources_keep_the_same_H1
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.sources_keep_the_same_master_core
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.rich_initial_sources_are_distinct
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operationalActivePole
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_initial_memories_are_distinct
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.close_changes_the_phase
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.rich_terminal_sources_remain_distinct
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.separator_from_computed_grouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_separation_package
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.operational_separation_package_reuses_computed_grouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.packaged_terminal_separator_is_derived_from_stored_grouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.packaged_terminal_separator_is_immediate
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.terminal_separator_is_immediate
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.continue_constructs_the_next_history
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.identity_preserves_roles
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.positiveExecution
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.positive_execution_uses_singleton
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.exact_identity_outputs_stay_distinct
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.kernel_direct_read_client
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.all_futures_is_a_parallel_consequence
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.historical_wrapper_keeps_singleton
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.produced_completeness_precedes_rejection
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.every_exact_realization_separates
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.every_exact_realization_separates_produced_terminals
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.historical_bridge_consumes_the_same_core
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.bridge_is_exhaustive_forward
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.bridge_is_exhaustive_backward
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.bridge_preserves_both_immediate_orders
#print axioms ConstitutiveCircularity.Tests.Godel.GodelOperationalClosureRegression.bridge_maps_the_three_roles
#print axioms ConstitutiveCircularity.Instances.Godel.ClosurePole
#print axioms ConstitutiveCircularity.Instances.Godel.endpointAt
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource
#print axioms ConstitutiveCircularity.Instances.Godel.godelEndpointAt
#print axioms ConstitutiveCircularity.Instances.Godel.GodelRuntimeState
#print axioms ConstitutiveCircularity.Instances.Godel.«initialize»
#print axioms ConstitutiveCircularity.Instances.Godel.semanticSource
#print axioms ConstitutiveCircularity.Instances.Godel.syntacticSource
#print axioms ConstitutiveCircularity.Instances.Godel.semanticSource_ne_syntacticSource
#print axioms ConstitutiveCircularity.Instances.Godel.GodelRuntimeRequest
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinueRequest
#print axioms ConstitutiveCircularity.Instances.Godel.godelCloseRequest
#print axioms ConstitutiveCircularity.Instances.Godel.GodelRuntimeEvent
#print axioms ConstitutiveCircularity.Instances.Godel.godelRuntimeNext
#print axioms ConstitutiveCircularity.Instances.Godel.godelRuntimeEvent
#print axioms ConstitutiveCircularity.Instances.Godel.GodelRuntimeAllow
#print axioms ConstitutiveCircularity.Instances.Godel.godelRuntimeDecision
#print axioms ConstitutiveCircularity.Instances.Godel.godelClosureContract
#print axioms ConstitutiveCircularity.Instances.Godel.godelRuntimePerform
#print axioms ConstitutiveCircularity.Instances.Godel.godelRuntimeRun
#print axioms ConstitutiveCircularity.Instances.Godel.GodelReachableRuntime
#print axioms ConstitutiveCircularity.Instances.Godel.godelIdentityRealization
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalReducedContract
#print axioms ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalRealizationWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.godelRuntimeNext_pole
#print axioms ConstitutiveCircularity.Instances.Godel.pole_run
#print axioms ConstitutiveCircularity.Instances.Godel.read_run
#print axioms ConstitutiveCircularity.Instances.Godel.godel_read_semantic
#print axioms ConstitutiveCircularity.Instances.Godel.godel_read_syntactic
#print axioms ConstitutiveCircularity.Instances.Godel.godelCloseAuthorized
#print axioms ConstitutiveCircularity.Instances.Godel.godelOpenCloseRun
#print axioms ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead_events_equal
#print axioms ConstitutiveCircularity.Instances.Godel.godelWitnessReadouts_ne
#print axioms ConstitutiveCircularity.Instances.Godel.godelTerminalSeparatorFromGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.GodelOperationalSeparationPackage
#print axioms ConstitutiveCircularity.Instances.Godel.GodelOperationalSeparationPackage.terminalSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage
#print axioms ConstitutiveCircularity.Instances.Godel.godelTerminalSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.godelEveryExactRealizationSeparatesTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.godelOpenContinueRun
#print axioms ConstitutiveCircularity.Instances.Godel.godelOpenRuntime
#print axioms ConstitutiveCircularity.Instances.Godel.godelIdentity_close_outputs_distinct
#print axioms ConstitutiveCircularity.Instances.Godel.godelExactRunExact
#print axioms ConstitutiveCircularity.Instances.Godel.godelExecutedGroupingToEndpointEquality
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource.history
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource.provenance
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource.occurrences
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource.history_continue
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource.history_close
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource.provenance_continue
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureSource.continueOccurrenceSplit
#print axioms ConstitutiveCircularity.Instances.Godel.initialize_history
#print axioms ConstitutiveCircularity.Instances.Godel.godelEndpointAt_matches_perimeter
#print axioms ConstitutiveCircularity.Instances.Godel.GodelInitializedAt
#print axioms ConstitutiveCircularity.Instances.Godel.GodelInitializedAt.source
#print axioms ConstitutiveCircularity.Instances.Godel.GodelInitializedAt.source_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelInitializedAt.source_history
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.leftSource
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.rightSource
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.request
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.leftSource_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.rightSource_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt.sources_distinct
#print axioms ConstitutiveCircularity.Instances.Godel.godelReceivedClosureContext
#print axioms ConstitutiveCircularity.Instances.Godel.GodelSearchedCloseAction
#print axioms ConstitutiveCircularity.Instances.Godel.godelSearchCloseAction
#print axioms ConstitutiveCircularity.Instances.Godel.godelSearchedCloseAction_preservesHistory
#print axioms ConstitutiveCircularity.Instances.Godel.godelSearchedCloseAction_preservesProvenance
#print axioms ConstitutiveCircularity.Instances.Godel.GodelAuthorizedCloseAction
#print axioms ConstitutiveCircularity.Instances.Godel.godelAuthorizeCloseAction
#print axioms ConstitutiveCircularity.Instances.Godel.GodelDecomposedCloseAction
#print axioms ConstitutiveCircularity.Instances.Godel.godelDecomposeCloseAction
#print axioms ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction
#print axioms ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.leftRun
#print axioms ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.rightRun
#print axioms ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.leftReducedTerminal
#print axioms ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.rightReducedTerminal
#print axioms ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.requests_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.grouping
#print axioms ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt
#print axioms ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.executedGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.requests_exact
#print axioms ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.producedMemory
#print axioms ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt.rightProducesMemory
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalClosureOfTerminalCollision
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToEndpointEquality
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelOperationalClosureToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelOperationalClosure
#print axioms ConstitutiveCircularity.Instances.Godel.godelExactRuntimeRejectsCommonTerminalMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.identityRealization
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.producedMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightProducesMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.leftReducedAdmitted
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightReducedAdmitted
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.leftTerminalExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightTerminalExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.leftEventsExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightEventsExact
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.projectedTerminalsEqual
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.terminalReadEqual
#print axioms ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.terminalFutureEquivalent
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimeterResource
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimeterCompatible
#print axioms ConstitutiveCircularity.Instances.Godel.godelPerimeterNode
#print axioms ConstitutiveCircularity.Instances.Godel.godelPerimeter
#print axioms ConstitutiveCircularity.Instances.Godel.godelProductionPosition
#print axioms ConstitutiveCircularity.Instances.Godel.godelCertificationPosition
#print axioms ConstitutiveCircularity.Instances.Godel.godelProductionNextCertification
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelTotalLoop
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelTotalLoop.toProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.godelCircularPresentation
#print axioms ConstitutiveCircularity.Instances.Godel.godelInitialDifference_is_witness
#print axioms ConstitutiveCircularity.Instances.Godel.godelInitialProvenance
#print axioms ConstitutiveCircularity.Instances.Godel.godelProvenance_retains_witness
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimetralOccurrenceCorrespondence
#print axioms ConstitutiveCircularity.Instances.Godel.executedGodelPerimetralOccurrenceCorrespondence
#print axioms ConstitutiveCircularity.Instances.Godel.godelPerimetralPresentation
#print axioms ConstitutiveCircularity.Instances.Godel.godelPerimetralContinuation
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinuation_sourceResource_is_continued
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinuation_sourceDifference_is_witness
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinuation_sourceProvenance_retains_witness
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinuationSourceProvenanceAtWitness
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinuationGeneratedStep
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinuation_targetResource_is_firstFree
#print axioms ConstitutiveCircularity.Instances.Godel.godelContinuation_compatibility_is_leaveBoundary
#print axioms ConstitutiveCircularity.Instances.Godel.godelFinalJunction_is_continuationToProduction
#print axioms ConstitutiveCircularity.Instances.Godel.GodelAffirmativeConstitution
#print axioms ConstitutiveCircularity.Instances.Godel.godelAffirmativeConstitution
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPositiveSameRegimeAdmission
#print axioms ConstitutiveCircularity.Instances.Godel.godelFinalInterpretationOf
#print axioms ConstitutiveCircularity.Instances.Godel.godelBilateralClosureAttemptOf
#print axioms ConstitutiveCircularity.Instances.Godel.godelExplicitTotalizationOf
#print axioms ConstitutiveCircularity.Instances.Godel.godelImplicitTotalizationOf
#print axioms ConstitutiveCircularity.Instances.Godel.godelExplicitKernelOf
#print axioms ConstitutiveCircularity.Instances.Godel.godelImplicitKernelOf
#print axioms ConstitutiveCircularity.Instances.Godel.godelExplicitKernelToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.godelImplicitKernelToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.godelExplicitAdmissionToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.godelImplicitAdmissionToProducedCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.godelExplicitKernelToTotalLoop
#print axioms ConstitutiveCircularity.Instances.Godel.godelImplicitKernelToTotalLoop
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelExplicitAdmissionToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelImplicitAdmissionToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelExplicitSameRegimeAdmission
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelImplicitSameRegimeAdmission
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelPerimetralCorrespondence
#print axioms ConstitutiveCircularity.Instances.Godel.executedGodelPerimetralCorrespondence
#print axioms ConstitutiveCircularity.Instances.Godel.effectiveGodelPerimetralCorrespondence
/- AXIOM_AUDIT_END -/
