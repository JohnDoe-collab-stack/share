import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgressionTransversal

set_option autoImplicit false
set_option linter.defProp false
set_option linter.unusedVariables false
set_option linter.checkUnivs false
set_option maxRecDepth 1000000

namespace ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression

open StrongPerimetralTurning
open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveCircularity.Instances.Godel
open ConstitutiveCircularity.Instances.Godel.HeytingArithmetic
open ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage

theorem every_earlier_sentence_differs_from_every_later_sentence
    (source : SoundGodelTheoryStage)
    {earlier later : Nat}
    (strict : earlier < later) :
    (advance source earlier).execution.witness.production.sentence ≠
      (advance source later).execution.witness.production.sentence :=
  earlierGodelSentence_ne_later source strict

theorem every_produced_sentence_has_a_unique_depth :
    Function.Injective
      (fun depth => (advance initial depth).execution.witness.production.sentence) :=
  godelSentenceAt_injective initial

theorem all_computed_terminal_readouts_are_pairwise_distinct :
    Function.Injective (fun index : Nat × ClosurePole =>
      godelTerminalProgressionRead (godelTerminalAt initial index)) :=
  godelTerminalProgressionRead_injective initial

theorem static_countable_view_uses_left_produced_terminal (depth : Nat) :
    (godelTerminalProgressionCountableSeparation initial).source depth =
      godelTerminalAt initial (depth, ClosurePole.left) :=
  rfl

theorem distinct_depths_are_not_future_equivalent :
    ¬ FutureEquivalent godelTerminalProgressionContract
        (godelTerminalAt initial (0, .left))
        (godelTerminalAt initial (1, .left)) :=
  godelTerminalProgression_not_future_equivalent initial (by
    intro same
    have sameDepth := congrArg Prod.fst same
    cases sameDepth)

theorem same_stage_poles_are_not_future_equivalent :
    ¬ FutureEquivalent godelTerminalProgressionContract
        (godelTerminalAt initial (0, .left))
        (godelTerminalAt initial (0, .right)) :=
  godelTerminalProgression_not_future_equivalent initial (by
    intro same
    have samePole := congrArg Prod.snd same
    cases samePole)

/-- Forgetting the endpoint really collapses both poles at one stage.  This
positive equality isolates the information supplied by the endpoint field. -/
def sentenceOnlyRead (source : GodelTerminalProgressionSource) : Sentence :=
  source.stage.execution.witness.production.sentence

theorem sentence_only_read_collapses_same_stage_poles (depth : Nat) :
    sentenceOnlyRead (godelTerminalAt initial (depth, .left)) =
      sentenceOnlyRead (godelTerminalAt initial (depth, .right)) := rfl

theorem one_contract_step_consumes_the_produced_successor
    (index : Nat × ClosurePole)
    (request : ULift.{1} Unit) :
    godelTerminalProgressionContract.next
        (godelTerminalAt initial index) request =
      godelTerminalAt initial (index.1 + 1, index.2) :=
  godelTerminalAt_next initial index request

def exactIdentity :
    ExactRealization godelTerminalProgressionContract
      GodelTerminalProgressionSource :=
  godelTerminalProgressionIdentityRealization

theorem every_exact_memory_contains_the_transversal_index
    {Memory : Type 1}
    (realization : ExactRealization godelTerminalProgressionContract Memory) :
    Function.Injective (fun index : Nat × ClosurePole =>
      realization.project (godelTerminalAt initial index)) :=
  godelTerminalProgressionExactMemory_injective initial realization

theorem no_finitely_presented_exact_memory
    {Memory : Type 1}
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization godelTerminalProgressionContract Memory → False :=
  godelTerminalProgression_no_exact_realization_on_finite_memory
    initial finite

def liftedUnitFiniteMemory :
    FiniteMemoryPresentation (ULift.{1} Unit) where
  decEq := inferInstance
  values := [⟨()⟩]
  complete := by
    intro memory
    cases memory with
    | up value =>
        cases value
        exact .head _
  nodup :=
    .cons (fun _ member => nomatch member) .nil

theorem lifted_unit_memory_cannot_realize_the_contract :
    ExactRealization godelTerminalProgressionContract (ULift.{1} Unit) →
      False :=
  godelTerminalProgression_no_exact_realization_on_finite_memory
    initial liftedUnitFiniteMemory

theorem every_exact_memory_contains_each_finite_prefix
    (height : Nat)
    {Memory : Type 1}
    (realization : ExactRealization godelTerminalProgressionContract Memory) :
    Function.Injective (fun index : Fin (height + 1) × ClosurePole =>
      realization.project
        (godelTerminalAt initial (index.1.val, index.2))) :=
  godelTerminalProgressionExactMemory_finitePrefix_injective
    initial height realization

def dynamicDepthThree :=
  godelExecutedTerminalAfter initial ClosurePole.left 3

def dynamicDepthThreeTheoryTrace :
    ExecutedGodelTheoryTrace initial dynamicDepthThree.node.depth
      dynamicDepthThree.node.stage :=
  dynamicDepthThree.node.trace.toExecutedTrace

theorem retained_finite_prefix_stores_the_root_package_once
    (root : SoundGodelTheoryStage)
    (package : GodelOperationalSeparationPackage root.execution) :
    (GodelExecutedTerminalTrace.zero package).retainedPackages =
      [{ stage := root, package := package }] :=
  rfl

theorem retained_finite_prefix_is_extended_without_rebuilding_its_prefix
    {root : SoundGodelTheoryStage}
    {depth : Nat}
    {stage : SoundGodelTheoryStage}
    (previous : GodelExecutedTerminalTrace root depth stage)
    (step : ExecutedGodelTheoryProgression stage.sound)
    (package : GodelOperationalSeparationPackage
      (progressionTarget step).execution) :
    (GodelExecutedTerminalTrace.succ previous step package).retainedPackages =
      previous.retainedPackages ++
        [{ stage := progressionTarget step, package := package }] :=
  rfl

theorem retained_finite_prefix_has_exactly_depth_plus_one_packages
    {root : SoundGodelTheoryStage}
    {depth : Nat}
    {stage : SoundGodelTheoryStage}
    (trace : GodelExecutedTerminalTrace root depth stage) :
    trace.retainedPackages.length = depth + 1 :=
  trace.retainedPackages_length

theorem dynamic_depth_three_is_the_executed_advance :
    dynamicDepthThree.node.stage = advance initial 3 :=
  godelExecutedTerminalAfter_stage_eq_advance initial ClosurePole.left 3

theorem dynamic_contract_next_produces_the_next_depth
    (pole : ClosurePole)
    (depth : Nat) :
    (godelExecutedTerminalProgressionContract initial).next
        (godelExecutedTerminalAfter initial pole depth)
        godelTerminalProgressionAdvanceRequest =
      godelExecutedTerminalAfter initial pole (Nat.succ depth) :=
  godelExecutedTerminalAfter_next initial pole depth

theorem all_dynamically_executed_terminal_readouts_are_pairwise_distinct :
    Function.Injective (fun index : Nat × ClosurePole =>
      godelExecutedTerminalProgressionRead
        (godelExecutedTerminalAfter initial index.2 index.1)) :=
  godelExecutedTerminalProgressionRead_injective initial

theorem dynamic_countable_view_uses_executed_left_orbit (depth : Nat) :
    (godelExecutedTerminalProgressionCountableSeparation initial).source depth =
      godelExecutedTerminalAfter initial ClosurePole.left depth :=
  rfl

theorem dynamically_executed_positions_are_not_future_equivalent :
    ¬ FutureEquivalent (godelExecutedTerminalProgressionContract initial)
        (godelExecutedTerminalAfter initial ClosurePole.left 0)
        (godelExecutedTerminalAfter initial ClosurePole.left 1) :=
  godelExecutedTerminalProgression_not_future_equivalent initial
    (left := (0, ClosurePole.left))
    (right := (1, ClosurePole.left)) (by
    intro same
    have sameDepth := congrArg Prod.fst same
    cases sameDepth)

def dynamicExactIdentity :
    ExactRealization (godelExecutedTerminalProgressionContract initial)
      (GodelExecutedTerminalProgressionSource initial) :=
  godelExecutedTerminalProgressionIdentityRealization initial

theorem dynamic_identity_projection_commutes_with_reduced_execution
    (pole : ClosurePole)
    (depth : Nat) :
    dynamicExactIdentity.project
        (godelExecutedTerminalAfter initial pole depth) =
      godelExecutedTerminalReducedAfter initial dynamicExactIdentity
        pole depth :=
  godelExecutedTerminal_project_after_eq_reducedAfter
    initial dynamicExactIdentity pole depth

theorem every_exact_memory_contains_the_dynamically_executed_index
    {Memory : Type 1}
    (realization : ExactRealization
      (godelExecutedTerminalProgressionContract initial) Memory) :
    Function.Injective (fun index : Nat × ClosurePole =>
      godelExecutedTerminalReducedAfter initial realization
        index.2 index.1) :=
  godelExecutedTerminalProgressionExactMemory_injective initial realization

theorem every_exact_memory_contains_each_dynamic_finite_prefix
    (height : Nat)
    {Memory : Type 1}
    (realization : ExactRealization
      (godelExecutedTerminalProgressionContract initial) Memory) :
    Function.Injective (fun index : Fin (height + 1) × ClosurePole =>
      godelExecutedTerminalReducedAfter initial realization
        index.2 index.1.val) :=
  godelExecutedTerminalProgressionExactMemory_finitePrefix_injective
    initial height realization

theorem no_finitely_presented_dynamic_exact_memory
    {Memory : Type 1}
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization (godelExecutedTerminalProgressionContract initial)
        Memory → False :=
  godelExecutedTerminalProgression_no_exact_realization_on_finite_memory
    initial finite

theorem identity_next_mutation_collapses_depths_zero_and_one :
    godelExecutedTerminalIdentityNextAfter initial ClosurePole.left 0 =
      godelExecutedTerminalIdentityNextAfter initial ClosurePole.left 1 :=
  godelExecutedTerminalIdentityNext_zero_eq_one initial ClosurePole.left

theorem identity_next_mutation_is_not_injective :
    ¬ Function.Injective
      (godelExecutedTerminalIdentityNextAfter initial ClosurePole.left) :=
  godelExecutedTerminalIdentityNext_not_injective initial ClosurePole.left

/-- A distinct mutation still advances the stored node but resets every pole
to the left one.  It therefore preserves stage progress while destroying the
same-depth pole distinction. -/
def poleResetNextContract :
    FutureContract (GodelExecutedTerminalProgressionSource initial)
      (ULift.{1} Unit) (ULift.{1} Unit)
      GodelTerminalProgressionReadout :=
  { godelExecutedTerminalProgressionContract initial with
    next := fun source _ => { node := source.node.next, pole := .left } }

def poleResetAfter (pole : ClosurePole) :
    Nat → GodelExecutedTerminalProgressionSource initial
  | 0 => godelExecutedTerminalProgressionSeed initial pole
  | Nat.succ depth =>
      poleResetNextContract.next (poleResetAfter pole depth)
        godelTerminalProgressionAdvanceRequest

theorem pole_reset_mutation_collapses_both_poles_at_depth_one :
    poleResetAfter ClosurePole.left 1 =
      poleResetAfter ClosurePole.right 1 :=
  rfl

theorem pole_reset_mutation_is_not_injective_at_depth_one :
    ¬ Function.Injective (fun pole : ClosurePole => poleResetAfter pole 1) := by
  intro injective
  have impossible : ClosurePole.left = ClosurePole.right :=
    injective pole_reset_mutation_collapses_both_poles_at_depth_one
  cases impossible

end ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.every_earlier_sentence_differs_from_every_later_sentence
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.every_produced_sentence_has_a_unique_depth
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.all_computed_terminal_readouts_are_pairwise_distinct
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.static_countable_view_uses_left_produced_terminal
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.distinct_depths_are_not_future_equivalent
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.same_stage_poles_are_not_future_equivalent
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.sentenceOnlyRead
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.sentence_only_read_collapses_same_stage_poles
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.one_contract_step_consumes_the_produced_successor
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.exactIdentity
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.every_exact_memory_contains_the_transversal_index
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.no_finitely_presented_exact_memory
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.liftedUnitFiniteMemory
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.lifted_unit_memory_cannot_realize_the_contract
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.every_exact_memory_contains_each_finite_prefix
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamicDepthThree
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamicDepthThreeTheoryTrace
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.retained_finite_prefix_stores_the_root_package_once
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.retained_finite_prefix_is_extended_without_rebuilding_its_prefix
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.retained_finite_prefix_has_exactly_depth_plus_one_packages
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamic_depth_three_is_the_executed_advance
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamic_contract_next_produces_the_next_depth
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.all_dynamically_executed_terminal_readouts_are_pairwise_distinct
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamic_countable_view_uses_executed_left_orbit
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamically_executed_positions_are_not_future_equivalent
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamicExactIdentity
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.dynamic_identity_projection_commutes_with_reduced_execution
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.every_exact_memory_contains_the_dynamically_executed_index
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.every_exact_memory_contains_each_dynamic_finite_prefix
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.no_finitely_presented_dynamic_exact_memory
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.identity_next_mutation_collapses_depths_zero_and_one
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.identity_next_mutation_is_not_injective
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.poleResetNextContract
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.poleResetAfter
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.pole_reset_mutation_collapses_both_poles_at_depth_one
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionTransversalRegression.pole_reset_mutation_is_not_injective_at_depth_one
/- AXIOM_AUDIT_END -/
