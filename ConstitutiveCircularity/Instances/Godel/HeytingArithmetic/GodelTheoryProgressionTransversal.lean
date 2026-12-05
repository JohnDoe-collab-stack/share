import ConstitutiveCircularity.Foundation.ConstructivePrelude
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgression
import ConstitutiveCircularity.Continuation.CountableFutureSeparation

/-!
# Transversal exact-memory obstruction for the executed Goedel progression

The local runtime theorem separates the two terminals produced at one stage.
This module constructs a single contract over the terminal packages produced
along the finite-stage progression.  Its readout retains the sentence actually
produced at the stage and the endpoint readout of the selected terminal.

The progression proves more than successive freshness: every earlier produced
sentence is distinct from every later one.  Combined with the local terminal
separator, this makes the transversal readout injective on
`Nat × ClosurePole`.  Exact readout preservation therefore gives an explicit
injection of that index type into the memory of every exact realization.

No cardinal quotient or physical memory-cost interpretation is asserted.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option linter.defProp false
set_option linter.unusedVariables false
set_option linter.checkUnivs false

namespace ConstitutiveCircularity.Instances.Godel
namespace HeytingArithmetic
namespace SoundGodelTheoryStage

open StrongPerimetralTurning
open ConstitutiveSearch.ContinuationSignatures

universe u

theorem advance_add
    (stage : SoundGodelTheoryStage) (first second : Nat) :
    advance (advance stage first) second = advance stage (first + second) := by
  induction second with
  | zero => rfl
  | succ second inductionHypothesis =>
      change (advance (advance stage first) second).next =
        (advance stage (first + second)).next
      exact congrArg next inductionHypothesis

/-- A sentence produced at an earlier stage cannot reappear at a later stage.
The old sentence has a checked proof at the later stage, whereas the later
stage's own sentence is unprovable there. -/
theorem earlierGodelSentence_ne_later
    (source : SoundGodelTheoryStage)
    {earlier later : Nat}
    (strict : earlier < later) :
    (advance source earlier).execution.witness.production.sentence ≠
      (advance source later).execution.witness.production.sentence := by
  let earlierStage := advance source earlier
  let laterStage := advance source later
  obtain ⟨gap, gapExact⟩ := Nat.le.dest strict
  have endpointExact : advance earlierStage.next gap = laterStage := by
    unfold earlierStage laterStage
    calc
      advance (advance source earlier).next gap =
          advance (advance source (earlier + 1)) gap := rfl
      _ = advance source ((earlier + 1) + gap) := advance_add source (earlier + 1) gap
      _ = advance source later := congrArg (advance source) gapExact
  have earlierProofAtLater :
      HistoryCheckedProof laterStage.history
        earlierStage.execution.witness.production.sentence :=
    Eq.mp
      (congrArg (fun stage : SoundGodelTheoryStage =>
        HistoryCheckedProof stage.history
          earlierStage.execution.witness.production.sentence) endpointExact)
      (preserveProof earlierStage.next gap
        (currentSentenceProvedAtNext earlierStage))
  intro sameSentence
  have laterProof :
      HistoryCheckedProof laterStage.history
        laterStage.execution.witness.production.sentence :=
    Eq.mp
      (congrArg (HistoryCheckedProof laterStage.history) sameSentence)
      earlierProofAtLater
  exact nomatch currentSentenceUnprovable laterStage laterProof

theorem godelSentenceAt_injective
    (source : SoundGodelTheoryStage) :
    Function.Injective
      (fun depth => (advance source depth).execution.witness.production.sentence) := by
  intro left right sameSentence
  by_cases equal : left = right
  · exact equal
  · cases Nat.lt_or_gt_of_ne equal with
    | inl earlier =>
        exact False.elim
          (earlierGodelSentence_ne_later source earlier sameSentence)
    | inr later =>
        exact False.elim
          (earlierGodelSentence_ne_later source later sameSentence.symm)

/-- One source of the transversal contract retains a produced stage, the one
canonical operational package selected for that stage, and one terminal pole.
The package stores the executed grouping from which its terminal separator is
derived. -/
structure GodelTerminalProgressionSource where
  stage : SoundGodelTheoryStage
  package : GodelOperationalSeparationPackage stage.execution
  pole : ClosurePole

def godelTerminalProgressionSourceAt
    (stage : SoundGodelTheoryStage) (pole : ClosurePole) :
    GodelTerminalProgressionSource :=
  ⟨stage, godelOperationalSeparationPackage stage.execution, pole⟩

def GodelTerminalProgressionSource.terminal
    (source : GodelTerminalProgressionSource) :
    GodelClosureSource source.stage.execution :=
  match source.pole with
  | .left => source.package.grouping.leftTerminal
  | .right => source.package.grouping.rightTerminal

/-- The first field is not an externally supplied stage tag: it is the exact
sentence retained by the executed stage.  The second field is the readout of
the terminal computed by that stage's stored operational grouping. -/
structure GodelTerminalProgressionReadout where
  sentence : Sentence
  endpoint : Type

def godelTerminalProgressionRead
    (source : GodelTerminalProgressionSource) :
    GodelTerminalProgressionReadout :=
  ⟨source.stage.execution.witness.production.sentence,
    (godelClosureContract source.stage.execution).read source.terminal⟩

/-- A single advance request moves to the actually produced successor stage,
constructs its canonical terminal package, and retains the selected pole. -/
def godelTerminalProgressionContract :
    FutureContract GodelTerminalProgressionSource (ULift.{1} Unit)
      (ULift.{1} Unit) GodelTerminalProgressionReadout where
  next := fun source _ =>
    godelTerminalProgressionSourceAt source.stage.next source.pole
  event := fun _ _ => ⟨()⟩
  read := godelTerminalProgressionRead
  Allow := fun _ _ => ULift.{1} Unit
  decision := fun _ _ => .inl ⟨()⟩

def godelTerminalAt
    (source : SoundGodelTheoryStage) (index : Nat × ClosurePole) :
    GodelTerminalProgressionSource :=
  godelTerminalProgressionSourceAt (advance source index.1) index.2

theorem godelTerminalAt_next
    (source : SoundGodelTheoryStage)
    (index : Nat × ClosurePole)
    (request : ULift.{1} Unit) :
    godelTerminalProgressionContract.next
        (godelTerminalAt source index) request =
      godelTerminalAt source (index.1 + 1, index.2) := by
  rcases index with ⟨depth, pole⟩
  rfl

/-- Distinct stages have distinct produced sentences; the two poles of one
stage are separated by the terminal separator derived from that stage's
stored grouping. -/
theorem godelTerminalProgressionRead_injective
    (source : SoundGodelTheoryStage) :
    Function.Injective (fun index : Nat × ClosurePole =>
      godelTerminalProgressionRead (godelTerminalAt source index)) := by
  intro left right sameRead
  rcases left with ⟨leftDepth, leftPole⟩
  rcases right with ⟨rightDepth, rightPole⟩
  have sameDepth : leftDepth = rightDepth :=
    godelSentenceAt_injective source
      (congrArg GodelTerminalProgressionReadout.sentence sameRead)
  subst rightDepth
  cases leftPole <;> cases rightPole
  · rfl
  · have sameEndpoint :=
      congrArg GodelTerminalProgressionReadout.endpoint sameRead
    have impossible :=
      (godelTerminalAt source
        (leftDepth, ClosurePole.left)).package.terminalSeparator.different
          (congrArg Outcome.stop sameEndpoint)
    exact False.elim impossible
  · have sameEndpoint :=
      congrArg GodelTerminalProgressionReadout.endpoint sameRead
    have impossible :=
      (godelTerminalAt source
        (leftDepth, ClosurePole.left)).package.terminalSeparator.different
          (congrArg Outcome.stop sameEndpoint.symm)
    exact False.elim impossible
  · rfl

/-- Countable left-pole view of the same produced stage packages.  The full
`Nat × ClosurePole` injection below remains the stronger Gödel-specific
result; this adapter exposes only the common finite-future interface. -/
def godelTerminalProgressionCountableSeparation
    (source : SoundGodelTheoryStage) :
    CountableFutureSeparation godelTerminalProgressionContract where
  source := fun depth => godelTerminalAt source (depth, .left)
  separator := by
    intro left right different
    exact
      { requests := []
        different := by
          intro sameOutcome
          apply different
          have sameRead := congrArg Outcome.read sameOutcome
          have sameIndex :
              (left, ClosurePole.left) = (right, ClosurePole.left) :=
            godelTerminalProgressionRead_injective source sameRead
          exact congrArg Prod.fst sameIndex }

/-- Distinct transversal indices are behaviorally distinguishable already by
the empty request list.  The result is stated directly, without constructing a
quotient of sources by future equivalence. -/
theorem godelTerminalProgression_not_future_equivalent
    (source : SoundGodelTheoryStage)
    {left right : Nat × ClosurePole}
    (different : left ≠ right) :
    ¬ FutureEquivalent godelTerminalProgressionContract
        (godelTerminalAt source left)
        (godelTerminalAt source right) := by
  intro equivalent
  apply different
  apply godelTerminalProgressionRead_injective source
  have sameOutcome := equivalent []
  change
    Outcome.stop
        (godelTerminalProgressionRead (godelTerminalAt source left)) =
      Outcome.stop
        (godelTerminalProgressionRead (godelTerminalAt source right))
    at sameOutcome
  injection sameOutcome

/-- Every exact realization of the one transversal contract contains an
explicit injective image of all finite-stage terminal pairs. -/
theorem godelTerminalProgressionExactMemory_injective
    (source : SoundGodelTheoryStage)
    {Memory : Type 1}
    (realization : ExactRealization godelTerminalProgressionContract Memory) :
    Function.Injective (fun index : Nat × ClosurePole =>
      realization.project (godelTerminalAt source index)) := by
  intro left right sameMemory
  apply godelTerminalProgressionRead_injective source
  exact
    (realization.read_exact (godelTerminalAt source left)).trans
      ((congrArg (fun memory => realization.reduced.read memory) sameMemory).trans
        (realization.read_exact (godelTerminalAt source right)).symm)

/-- No memory equipped with a positive finite presentation can realize the
transversal contract exactly.  Restricting the transversal memory injection
to the left terminal pole would embed every natural number in that memory. -/
theorem godelTerminalProgression_no_exact_realization_on_finite_memory
    (source : SoundGodelTheoryStage)
    {Memory : Type 1}
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization godelTerminalProgressionContract Memory → False := by
  intro realization
  have naturalInjection :
      Function.Injective (fun depth : Nat =>
        realization.project
          (godelTerminalAt source (depth, .left))) := by
    intro left right sameMemory
    have sameIndex :
        (left, ClosurePole.left) = (right, ClosurePole.left) :=
      godelTerminalProgressionExactMemory_injective
        source realization sameMemory
    exact congrArg Prod.fst sameIndex
  exact finite.no_nat_injection _ naturalInjection

/-- Every finite prefix inherits the same injectivity without introducing a
cardinal library or a nonconstructive quotient. -/
theorem godelTerminalProgressionExactMemory_finitePrefix_injective
    (source : SoundGodelTheoryStage)
    (height : Nat)
    {Memory : Type 1}
    (realization : ExactRealization godelTerminalProgressionContract Memory) :
    Function.Injective (fun index : Fin (height + 1) × ClosurePole =>
      realization.project
        (godelTerminalAt source (index.1.val, index.2))) := by
  intro left right sameMemory
  have sameIndex : (left.1.val, left.2) = (right.1.val, right.2) :=
    godelTerminalProgressionExactMemory_injective source realization sameMemory
  have sameValue : left.1.val = right.1.val :=
    congrArg (fun index : Nat × ClosurePole => index.1) sameIndex
  have samePole : left.2 = right.2 :=
    congrArg (fun index : Nat × ClosurePole => index.2) sameIndex
  exact Prod.ext (Fin.ext sameValue) samePole

def godelTerminalProgressionIdentityRealization :
    ExactRealization godelTerminalProgressionContract
      GodelTerminalProgressionSource :=
  identityRealization godelTerminalProgressionContract

/-! ## Dynamically executed transversal progression -/

/-- An executed terminal trace enriches every retained theory-progression
step with the operational package of the stage produced at that node.  Its
indices prevent a package from a different execution from being inserted. -/
inductive GodelExecutedTerminalTrace
    (root : SoundGodelTheoryStage) :
    Nat → SoundGodelTheoryStage → Type 1 where
  | zero
      (package : GodelOperationalSeparationPackage root.execution) :
      GodelExecutedTerminalTrace root 0 root
  | succ
      {depth : Nat}
      {current : SoundGodelTheoryStage}
      (previous : GodelExecutedTerminalTrace root depth current)
      (step : ExecutedGodelTheoryProgression current.sound)
      (package : GodelOperationalSeparationPackage
        (progressionTarget step).execution) :
      GodelExecutedTerminalTrace root (Nat.succ depth)
        (progressionTarget step)

/-- The package at the terminal node is read from the enriched trace itself. -/
def GodelExecutedTerminalTrace.terminalPackage
    {root : SoundGodelTheoryStage}
    {depth : Nat}
    {stage : SoundGodelTheoryStage}
    (trace : GodelExecutedTerminalTrace root depth stage) :
    GodelOperationalSeparationPackage stage.execution :=
  match trace with
  | .zero package => package
  | .succ _ _ package => package

/-- Forget only the operational packages, retaining the exact executed
theory-progression trace. -/
def GodelExecutedTerminalTrace.toExecutedTrace
    {root : SoundGodelTheoryStage}
    {depth : Nat}
    {stage : SoundGodelTheoryStage}
    (trace : GodelExecutedTerminalTrace root depth stage) :
    ExecutedGodelTheoryTrace root depth stage :=
  match trace with
  | .zero _ => .zero
  | .succ previous step _ =>
      .succ previous.toExecutedTrace step

/-- One node shared by the two terminal views at a fixed executed depth. -/
structure GodelExecutedTerminalProgressionNode
    (root : SoundGodelTheoryStage) where
  depth : Nat
  stage : SoundGodelTheoryStage
  trace : GodelExecutedTerminalTrace root depth stage

/-- View the terminal of one retained enriched trace as an existential node. -/
def GodelExecutedTerminalTrace.terminalNode
    {root : SoundGodelTheoryStage}
    {depth : Nat}
    {stage : SoundGodelTheoryStage}
    (trace : GodelExecutedTerminalTrace root depth stage) :
    GodelExecutedTerminalProgressionNode root :=
  { depth := depth
    stage := stage
    trace := trace }

/-- One package retained by an enriched trace, together with the exact stage
whose execution indexes its type.  The existential stage is data, not a
reconstruction from a numerical depth. -/
structure GodelRetainedTerminalPackage where
  stage : SoundGodelTheoryStage
  package : GodelOperationalSeparationPackage stage.execution

/-- Enumerate the packages structurally stored in the fields of one finite
trace.  The successor clause extends the enumeration of the stored
predecessor; it does not rerun `advance`, `executedTrace`, or a package
producer for an old node. -/
def GodelExecutedTerminalTrace.retainedPackages
    {root : SoundGodelTheoryStage}
    {depth : Nat}
    {stage : SoundGodelTheoryStage}
    (trace : GodelExecutedTerminalTrace root depth stage) :
    List GodelRetainedTerminalPackage :=
  match trace with
  | .zero package =>
      [{ stage := root, package := package }]
  | .succ previous step package =>
      previous.retainedPackages ++
        [{ stage := progressionTarget step, package := package }]

/-- A trace of depth `depth` structurally stores one package for the root and
one package for each of its `depth` successor constructors. -/
theorem GodelExecutedTerminalTrace.retainedPackages_length
    {root : SoundGodelTheoryStage}
    {depth : Nat}
    {stage : SoundGodelTheoryStage}
    (trace : GodelExecutedTerminalTrace root depth stage) :
    trace.retainedPackages.length = depth + 1 := by
  induction trace with
  | zero package => rfl
  | @succ depth current previous step package inductionHypothesis =>
      change (previous.retainedPackages ++
        [({ stage := progressionTarget step, package := package } :
          GodelRetainedTerminalPackage)]).length =
          Nat.succ depth + 1
      rw [ConstitutiveSearch.Constructive.list_length_append]
      rw [inductionHypothesis]
      rfl

/-- A source of the dynamic contract is a pole view of one executed node. -/
structure GodelExecutedTerminalProgressionSource
    (root : SoundGodelTheoryStage) where
  node : GodelExecutedTerminalProgressionNode root
  pole : ClosurePole

/-- The initial node stores the canonical package of the retained root
execution. -/
def godelExecutedTerminalProgressionInitialNode
    (root : SoundGodelTheoryStage) :
    GodelExecutedTerminalProgressionNode root :=
  { depth := 0
    stage := root
    trace := .zero (godelOperationalSeparationPackage root.execution) }

/-- Advancing a node consumes its stored endpoint and trace, executes that
endpoint's retained progression, and stores the target package once. -/
def GodelExecutedTerminalProgressionNode.next
    {root : SoundGodelTheoryStage}
    (node : GodelExecutedTerminalProgressionNode root) :
    GodelExecutedTerminalProgressionNode root :=
  let step := node.stage.progression
  let target := progressionTarget step
  let targetPackage := godelOperationalSeparationPackage target.execution
  { depth := Nat.succ node.depth
    stage := target
    trace := .succ node.trace step targetPackage }

def godelExecutedTerminalProgressionSeed
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole) :
    GodelExecutedTerminalProgressionSource root :=
  { node := godelExecutedTerminalProgressionInitialNode root
    pole := pole }

def GodelExecutedTerminalProgressionNode.terminal
    {root : SoundGodelTheoryStage}
    (node : GodelExecutedTerminalProgressionNode root)
    (pole : ClosurePole) :
    GodelClosureSource node.stage.execution :=
  let package := node.trace.terminalPackage
  match pole with
  | .left => package.grouping.leftTerminal
  | .right => package.grouping.rightTerminal

def GodelExecutedTerminalProgressionSource.terminal
    {root : SoundGodelTheoryStage}
    (source : GodelExecutedTerminalProgressionSource root) :
    GodelClosureSource source.node.stage.execution :=
  source.node.terminal source.pole

def GodelExecutedTerminalProgressionNode.endpoint
    {root : SoundGodelTheoryStage}
    (node : GodelExecutedTerminalProgressionNode root)
    (pole : ClosurePole) : Type :=
  (godelClosureContract node.stage.execution).read (node.terminal pole)

def godelExecutedTerminalProgressionRead
    {root : SoundGodelTheoryStage}
    (source : GodelExecutedTerminalProgressionSource root) :
    GodelTerminalProgressionReadout :=
  ⟨source.node.stage.execution.witness.production.sentence,
    source.node.endpoint source.pole⟩

/-- The dynamic contract extends the enriched trace stored in the current
source.  It never calls `advance` or reconstructs an independent trace. -/
def godelExecutedTerminalProgressionContract
    (root : SoundGodelTheoryStage) :
    FutureContract (GodelExecutedTerminalProgressionSource root)
      (ULift.{1} Unit) (ULift.{1} Unit)
      GodelTerminalProgressionReadout where
  next := fun source _ =>
    { node := source.node.next
      pole := source.pole }
  event := fun _ _ => ⟨()⟩
  read := godelExecutedTerminalProgressionRead
  Allow := fun _ _ => ULift.{1} Unit
  decision := fun _ _ => .inl ⟨()⟩

def godelTerminalProgressionAdvanceRequest : ULift.{1} Unit :=
  ⟨()⟩

/-- Canonical dynamic positions are obtained only by iterating the actual
`next` field of the dynamic contract. -/
def godelExecutedTerminalAfter
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole) :
    Nat → GodelExecutedTerminalProgressionSource root
  | 0 => godelExecutedTerminalProgressionSeed root pole
  | Nat.succ depth =>
      (godelExecutedTerminalProgressionContract root).next
        (godelExecutedTerminalAfter root pole depth)
        godelTerminalProgressionAdvanceRequest

theorem godelExecutedTerminalAfter_next
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole)
    (depth : Nat) :
    (godelExecutedTerminalProgressionContract root).next
        (godelExecutedTerminalAfter root pole depth)
        godelTerminalProgressionAdvanceRequest =
      godelExecutedTerminalAfter root pole (Nat.succ depth) :=
  rfl

/-- The comparison with `advance` is proved after executing the dynamic
contract; it is not used to define the dynamic source. -/
theorem godelExecutedTerminalAfter_stage_eq_advance
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole) :
    ∀ depth,
      (godelExecutedTerminalAfter root pole depth).node.stage =
        advance root depth
  | 0 => rfl
  | Nat.succ depth => by
      change progressionTarget
          ((godelExecutedTerminalAfter root pole depth).node.stage.progression) =
        (advance root depth).next
      rw [godelExecutedTerminalAfter_stage_eq_advance root pole depth]
      rfl

theorem godelExecutedTerminalAfter_node_eq
    (root : SoundGodelTheoryStage)
    (leftPole rightPole : ClosurePole) :
    ∀ depth,
      (godelExecutedTerminalAfter root leftPole depth).node =
        (godelExecutedTerminalAfter root rightPole depth).node
  | 0 => rfl
  | Nat.succ depth =>
      congrArg GodelExecutedTerminalProgressionNode.next
        (godelExecutedTerminalAfter_node_eq root leftPole rightPole depth)

theorem godelExecutedTerminalAfter_pole
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole) :
    ∀ depth,
      (godelExecutedTerminalAfter root pole depth).pole = pole
  | 0 => rfl
  | Nat.succ depth =>
      godelExecutedTerminalAfter_pole root pole depth

/-- Dynamic readouts distinguish every executed depth/pole pair.  At one
depth the proof consumes the terminal package stored by the enriched trace. -/
theorem godelExecutedTerminalProgressionRead_injective
    (root : SoundGodelTheoryStage) :
    Function.Injective (fun index : Nat × ClosurePole =>
      godelExecutedTerminalProgressionRead
        (godelExecutedTerminalAfter root index.2 index.1)) := by
  intro left right sameRead
  rcases left with ⟨leftDepth, leftPole⟩
  rcases right with ⟨rightDepth, rightPole⟩
  have sameSentence :=
    congrArg GodelTerminalProgressionReadout.sentence sameRead
  change
    (godelExecutedTerminalAfter root leftPole leftDepth).node.stage.execution.witness.production.sentence =
      (godelExecutedTerminalAfter root rightPole rightDepth).node.stage.execution.witness.production.sentence
    at sameSentence
  rw [godelExecutedTerminalAfter_stage_eq_advance root leftPole leftDepth,
    godelExecutedTerminalAfter_stage_eq_advance root rightPole rightDepth]
    at sameSentence
  have sameDepth : leftDepth = rightDepth :=
    godelSentenceAt_injective root sameSentence
  subst rightDepth
  cases leftPole <;> cases rightPole
  · rfl
  · have sameEndpoint :=
      congrArg GodelTerminalProgressionReadout.endpoint sameRead
    dsimp only [godelExecutedTerminalProgressionRead] at sameEndpoint
    rw [← godelExecutedTerminalAfter_node_eq root ClosurePole.left
      ClosurePole.right leftDepth] at sameEndpoint
    rw [godelExecutedTerminalAfter_pole root ClosurePole.left leftDepth,
      godelExecutedTerminalAfter_pole root ClosurePole.right leftDepth]
      at sameEndpoint
    have impossible :=
      (godelExecutedTerminalAfter root ClosurePole.left leftDepth).node.trace.terminalPackage.terminalSeparator.different
        (congrArg Outcome.stop sameEndpoint)
    exact False.elim impossible
  · have sameEndpoint :=
      congrArg GodelTerminalProgressionReadout.endpoint sameRead
    dsimp only [godelExecutedTerminalProgressionRead] at sameEndpoint
    rw [← godelExecutedTerminalAfter_node_eq root ClosurePole.left
      ClosurePole.right leftDepth] at sameEndpoint
    rw [godelExecutedTerminalAfter_pole root ClosurePole.right leftDepth,
      godelExecutedTerminalAfter_pole root ClosurePole.left leftDepth]
      at sameEndpoint
    have impossible :=
      (godelExecutedTerminalAfter root ClosurePole.left leftDepth).node.trace.terminalPackage.terminalSeparator.different
        (congrArg Outcome.stop sameEndpoint.symm)
    exact False.elim impossible
  · rfl

/-- Countable left-pole view of the dynamically executed terminal orbit.
The source family is the actual iteration of the dynamic contract's `next`;
the stronger reduced-memory theorem below is retained unchanged. -/
def godelExecutedTerminalProgressionCountableSeparation
    (root : SoundGodelTheoryStage) :
    CountableFutureSeparation
      (godelExecutedTerminalProgressionContract root) where
  source := fun depth =>
    godelExecutedTerminalAfter root ClosurePole.left depth
  separator := by
    intro left right different
    exact
      { requests := []
        different := by
          intro sameOutcome
          apply different
          have sameRead := congrArg Outcome.read sameOutcome
          have sameIndex :
              (left, ClosurePole.left) = (right, ClosurePole.left) :=
            godelExecutedTerminalProgressionRead_injective root sameRead
          exact congrArg Prod.fst sameIndex }

theorem godelExecutedTerminalProgression_not_future_equivalent
    (root : SoundGodelTheoryStage)
    {left right : Nat × ClosurePole}
    (different : left ≠ right) :
    ¬ FutureEquivalent (godelExecutedTerminalProgressionContract root)
        (godelExecutedTerminalAfter root left.2 left.1)
        (godelExecutedTerminalAfter root right.2 right.1) := by
  intro equivalent
  apply different
  apply godelExecutedTerminalProgressionRead_injective root
  exact equivalent.read

/-- Memory reached by iterating the reduced contract from one projected
terminal seed. -/
def godelExecutedTerminalReducedAfter
    (root : SoundGodelTheoryStage)
    {Memory : Type 1}
    (realization : ExactRealization
      (godelExecutedTerminalProgressionContract root) Memory)
    (pole : ClosurePole) : Nat → Memory
  | 0 => realization.project
      (godelExecutedTerminalProgressionSeed root pole)
  | Nat.succ depth =>
      realization.reduced.next
        (godelExecutedTerminalReducedAfter root realization pole depth)
        godelTerminalProgressionAdvanceRequest

/-- `next_exact` commutes the executed source iteration with the actually
executed reduced-memory iteration. -/
theorem godelExecutedTerminal_project_after_eq_reducedAfter
    (root : SoundGodelTheoryStage)
    {Memory : Type 1}
    (realization : ExactRealization
      (godelExecutedTerminalProgressionContract root) Memory)
    (pole : ClosurePole) :
    ∀ depth,
      realization.project (godelExecutedTerminalAfter root pole depth) =
        godelExecutedTerminalReducedAfter root realization pole depth
  | 0 => rfl
  | Nat.succ depth => by
      calc
        realization.project
            (godelExecutedTerminalAfter root pole (Nat.succ depth)) =
          realization.reduced.next
            (realization.project
              (godelExecutedTerminalAfter root pole depth))
            godelTerminalProgressionAdvanceRequest :=
              realization.next_exact _ _
        _ = godelExecutedTerminalReducedAfter root realization pole
              (Nat.succ depth) :=
              congrArg
                (fun memory => realization.reduced.next memory
                  godelTerminalProgressionAdvanceRequest)
                (godelExecutedTerminal_project_after_eq_reducedAfter
                  root realization pole depth)

/-- Every exact realization contains an injective image of all dynamic
depth/pole positions in the memories reached by its own reduced `next`. -/
theorem godelExecutedTerminalProgressionExactMemory_injective
    (root : SoundGodelTheoryStage)
    {Memory : Type 1}
    (realization : ExactRealization
      (godelExecutedTerminalProgressionContract root) Memory) :
    Function.Injective (fun index : Nat × ClosurePole =>
      godelExecutedTerminalReducedAfter root realization index.2 index.1) := by
  intro left right sameMemory
  apply godelExecutedTerminalProgressionRead_injective root
  have sameProjected :
      realization.project
          (godelExecutedTerminalAfter root left.2 left.1) =
        realization.project
          (godelExecutedTerminalAfter root right.2 right.1) := by
    rw [godelExecutedTerminal_project_after_eq_reducedAfter
      root realization left.2 left.1]
    rw [godelExecutedTerminal_project_after_eq_reducedAfter
      root realization right.2 right.1]
    exact sameMemory
  exact
    (realization.read_exact
      (godelExecutedTerminalAfter root left.2 left.1)).trans
      ((congrArg (fun memory => realization.reduced.read memory)
        sameProjected).trans
        (realization.read_exact
          (godelExecutedTerminalAfter root right.2 right.1)).symm)

theorem godelExecutedTerminalProgression_no_exact_realization_on_finite_memory
    (root : SoundGodelTheoryStage)
    {Memory : Type 1}
    (finite : FiniteMemoryPresentation Memory) :
    ExactRealization (godelExecutedTerminalProgressionContract root) Memory →
      False := by
  intro realization
  have naturalInjection :
      Function.Injective (fun depth : Nat =>
        godelExecutedTerminalReducedAfter root realization
          ClosurePole.left depth) := by
    intro left right sameMemory
    have sameIndex :
        (left, ClosurePole.left) = (right, ClosurePole.left) :=
      godelExecutedTerminalProgressionExactMemory_injective
        root realization sameMemory
    exact congrArg Prod.fst sameIndex
  exact finite.no_nat_injection _ naturalInjection

theorem godelExecutedTerminalProgressionExactMemory_finitePrefix_injective
    (root : SoundGodelTheoryStage)
    (height : Nat)
    {Memory : Type 1}
    (realization : ExactRealization
      (godelExecutedTerminalProgressionContract root) Memory) :
    Function.Injective (fun index : Fin (height + 1) × ClosurePole =>
      godelExecutedTerminalReducedAfter root realization index.2 index.1.val) := by
  intro left right sameMemory
  have sameIndex :
      (left.1.val, left.2) = (right.1.val, right.2) :=
    godelExecutedTerminalProgressionExactMemory_injective
      root realization sameMemory
  have sameValue : left.1.val = right.1.val :=
    congrArg (fun index : Nat × ClosurePole => index.1) sameIndex
  have samePole : left.2 = right.2 :=
    congrArg (fun index : Nat × ClosurePole => index.2) sameIndex
  exact Prod.ext
    (Fin.ext sameValue)
    samePole

def godelExecutedTerminalProgressionIdentityRealization
    (root : SoundGodelTheoryStage) :
    ExactRealization (godelExecutedTerminalProgressionContract root)
      (GodelExecutedTerminalProgressionSource root) :=
  identityRealization (godelExecutedTerminalProgressionContract root)

/-- Adversarial mutation: all fields except `next` are unchanged. -/
def godelExecutedTerminalProgressionIdentityNextContract
    (root : SoundGodelTheoryStage) :
    FutureContract (GodelExecutedTerminalProgressionSource root)
      (ULift.{1} Unit) (ULift.{1} Unit)
      GodelTerminalProgressionReadout :=
  { godelExecutedTerminalProgressionContract root with
    next := fun source _ => source }

def godelExecutedTerminalIdentityNextAfter
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole) :
    Nat → GodelExecutedTerminalProgressionSource root
  | 0 => godelExecutedTerminalProgressionSeed root pole
  | Nat.succ depth =>
      (godelExecutedTerminalProgressionIdentityNextContract root).next
        (godelExecutedTerminalIdentityNextAfter root pole depth)
        godelTerminalProgressionAdvanceRequest

/-- The identity-next mutation collapses depths zero and one positively. -/
theorem godelExecutedTerminalIdentityNext_zero_eq_one
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole) :
    godelExecutedTerminalIdentityNextAfter root pole 0 =
      godelExecutedTerminalIdentityNextAfter root pole 1 :=
  rfl

theorem godelExecutedTerminalIdentityNext_not_injective
    (root : SoundGodelTheoryStage)
    (pole : ClosurePole) :
    ¬ Function.Injective
      (godelExecutedTerminalIdentityNextAfter root pole) := by
  intro injective
  have impossible : (0 : Nat) = 1 :=
    injective (godelExecutedTerminalIdentityNext_zero_eq_one root pole)
  cases impossible

end SoundGodelTheoryStage
end HeytingArithmetic
end ConstitutiveCircularity.Instances.Godel
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.advance_add
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.earlierGodelSentence_ne_later
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelSentenceAt_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelTerminalProgressionSource
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionSourceAt
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelTerminalProgressionSource.terminal
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelTerminalProgressionReadout
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionRead
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionContract
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalAt
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalAt_next
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionRead_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionCountableSeparation
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgression_not_future_equivalent
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionExactMemory_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgression_no_exact_realization_on_finite_memory
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionExactMemory_finitePrefix_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionIdentityRealization
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.terminalPackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.toExecutedTrace
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalProgressionNode
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.terminalNode
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelRetainedTerminalPackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.retainedPackages
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.retainedPackages_length
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalProgressionSource
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionInitialNode
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalProgressionNode.next
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionSeed
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalProgressionNode.terminal
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalProgressionSource.terminal
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalProgressionNode.endpoint
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionRead
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionContract
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionAdvanceRequest
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalAfter
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalAfter_next
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalAfter_stage_eq_advance
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalAfter_node_eq
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalAfter_pole
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionRead_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionCountableSeparation
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgression_not_future_equivalent
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalReducedAfter
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminal_project_after_eq_reducedAfter
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionExactMemory_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgression_no_exact_realization_on_finite_memory
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionExactMemory_finitePrefix_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionIdentityRealization
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionIdentityNextContract
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalIdentityNextAfter
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalIdentityNext_zero_eq_one
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalIdentityNext_not_injective
/- AXIOM_AUDIT_END -/
