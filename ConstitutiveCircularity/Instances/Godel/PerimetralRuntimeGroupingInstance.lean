import ConstitutiveCircularity.Perimeter.Runtime
import ConstitutiveCircularity.Perimeter.Grouping
import ConstitutiveCircularity.Continuation.ProducedGroupingSeparation
import ConstitutiveCircularity.Instances.Godel.OperationalPerimetralBridge
open StrongPerimetralTurning

/-!
# Gödel instance of the common runtime and grouping

The operational source and the Strong runtime are retained together.  A
`continue` request consumes the Strong producer once; a `close` request leaves
the Strong history unchanged.  The canonical close runs are then exposed as
dependent receipts of the common operational image, from which the existing
future separator is reconstructed through the generic contractual bridge.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity.Instances.Godel
open ConstitutiveSearch
open ConstitutiveSearch.ContinuationSignatures

universe uA uB uC uP uV

variable {coding : GodelDiagonalSyntax.{uC,uA,uB,uP,uV}}
  {unprovabilityFormula : coding.UnaryFormula}
  {interpretation : GodelProvabilityInterpretation coding unprovabilityFormula}
  (execution : ExecutedGodelProduction coding unprovabilityFormula interpretation)

namespace GodelPerimetralRuntimeGrouping

abbrev Presentation := godelPerimetralPresentation execution

/-- Convert the positive continuation retained by the Gödel correspondence
to the prefix witness consumed by the canonical Strong runtime. -/
def initialPrefix :
    ConstitutivePrefix (perimeterDeployment (Presentation execution))
      (godelPerimetralContinuation execution) :=
  let strict := (executedGodelPerimetralCorrespondence execution).strictContinuation
  { continuation := strict.continuation.toHistory
    historyExact := strict.historyExact }

/-- The exact post-perimeter Strong runtime already produced by the certified
Gödel execution. -/
def initialRuntime :
    PerimetralRuntime.RuntimeState (Presentation execution) :=
  PerimetralRuntime.RuntimeState.ofHistory
    (godelPerimetralContinuation execution) (initialPrefix execution)

/-- The initial runtime exposes the exact Strong prefix it stores. -/
def initialRuntimeFromDeployment :
    PerimetralRuntime.FromDeployment (Presentation execution)
      (initialRuntime execution) :=
  (initialRuntime execution).fromDeployment

/-- Compatibility name for the runtime whose deployment provenance is now
stored intrinsically by `PerimetralRuntime.RuntimeState`. -/
def initialDeployedRuntime :
    PerimetralRuntime.RuntimeState (Presentation execution) :=
  initialRuntime execution

/-- Operational and Strong states paired by their stored master history and
the positive prefix from the Strong perimeter deployment.  Neither side is
reconstructed from a numeric depth. -/
structure PairedState where
  source : GodelClosureSource execution
  runtime : PerimetralRuntime.RuntimeState (Presentation execution)
  historyExact : runtime.history = source.perimetralHistory

namespace PairedState

def runtimeFromDeployment (state : PairedState execution) :
    PerimetralRuntime.FromDeployment (Presentation execution) state.runtime :=
  state.runtime.fromDeployment

end PairedState

/-- Initial pairing for either Gödelian pole. -/
def initialPaired (pole : ClosurePole) : PairedState execution where
  source := «initialize» execution pole
  runtime := initialDeployedRuntime execution
  historyExact := rfl

theorem close_perimetralHistory (source : GodelClosureSource execution) :
    (godelRuntimeNext execution source .close).perimetralHistory =
      source.perimetralHistory := by
  cases source
  case mk core h1 pole operationalHistory phase =>
    cases phase <;> rfl

/-- A `continue` request consumes exactly one Strong production and retains
the resulting equality with the operational history. -/
def PairedState.continue (state : PairedState execution)
    (active : state.source.phase = .active) : PairedState execution :=
  let advance := PerimetralRuntime.execute state.runtime
  { source := godelRuntimeNext execution state.source .continue
    runtime := advance.next
    historyExact := by
      change
        appendGenerated state.runtime.history
            (generate state.runtime.history.endpoint) =
          (godelRuntimeNext execution state.source .continue).perimetralHistory
      rw [state.historyExact]
      exact (state.source.perimetralHistory_continue active).symm }

/-- A `close` request changes the operational phase while retaining the exact
Strong runtime and its history. -/
def PairedState.close (state : PairedState execution) : PairedState execution where
  source := godelRuntimeNext execution state.source .close
  runtime := state.runtime
  historyExact := state.historyExact.trans (close_perimetralHistory execution _).symm

/-! ## Common constituted profiles for the two closure poles -/

/-- Both profiles are anchored in the production occurrence actually retained
by the post-perimeter Gödel history. -/
def parentScope : PerimetralGrouping.ParentScope (initialRuntime execution) where
  Slot := Unit
  parent := fun _ => (godelAffirmativeConstitution execution).productionOccurrence

/-- The local pole identity is preserved independently of the common target
memory reached after closure. -/
def fiber : PerimetralGrouping.ConstitutiveFiber (parentScope execution) where
  Position := fun _ => ClosurePole
  Occurrence := fun _ => ClosurePole
  realize := fun _ pole => pole
  classify := fun _ pole => pole
  realizeClassify := fun _ _ => rfl
  classifyRealize := fun _ _ => rfl
  SourceEvidence := fun _ _ _ => Unit
  FormationEvidence := fun _ _ _ _ => Unit
  TargetEvidence := fun _ _ _ => Unit
  ProvenanceEvidence := fun _ _ _ _ => Unit
  sourceEvidence := fun _ _ => ()
  formationEvidence := fun _ _ => ()
  targetEvidence := fun _ _ => ()
  provenanceEvidence := fun _ _ => ()

def profiles : PerimetralGrouping.ConstitutedProfiles (fiber execution) where
  Profile := ClosurePole
  component := fun pole _ =>
    { position := pole
      occurrence := pole
      occurrenceExact := rfl }

/-!
The operational grouping is stored once and becomes the master dependency of
every downstream construction.  The equality records that the stored value is
the grouping executed by the certified Gödel production; receipts, semantics,
and separation are all indexed by this same stored value.
-/
structure StoredClosureGrouping where
  runtime : PerimetralRuntime.RuntimeState (Presentation execution)
  runtimeExact : runtime = initialRuntime execution
  leftContinued : PairedState execution
  leftContinuedExact :
    leftContinued =
      PairedState.continue execution (initialPaired execution .left)
        (show (initialPaired execution .left).source.phase = .active from rfl)
  rightContinued : PairedState execution
  rightContinuedExact :
    rightContinued =
      PairedState.continue execution (initialPaired execution .right)
        (show (initialPaired execution .right).source.phase = .active from rfl)
  leftClosed : PairedState execution
  leftClosedExact : leftClosed = (initialPaired execution .left).close
  rightClosed : PairedState execution
  rightClosedExact : rightClosed = (initialPaired execution .right).close
  grouping : GodelOperationalGroupingWithoutRead execution
  groupingExact : grouping = godelOperationalGroupingWithoutRead execution
  leftRuntimeExact : leftClosed.runtime = runtime
  rightRuntimeExact : rightClosed.runtime = runtime
  leftTerminalExact : leftClosed.source = grouping.leftTerminal
  rightTerminalExact : rightClosed.source = grouping.rightTerminal

namespace StoredClosureGrouping

def runtimeFromDeployment (stored : StoredClosureGrouping execution) :
    PerimetralRuntime.FromDeployment (Presentation execution) stored.runtime :=
  stored.runtime.fromDeployment

end StoredClosureGrouping

def storedClosureGrouping : StoredClosureGrouping execution where
  runtime := initialDeployedRuntime execution
  runtimeExact := rfl
  leftContinued := PairedState.continue execution (initialPaired execution .left) rfl
  leftContinuedExact := rfl
  rightContinued := PairedState.continue execution (initialPaired execution .right) rfl
  rightContinuedExact := rfl
  leftClosed := (initialPaired execution .left).close
  leftClosedExact := rfl
  rightClosed := (initialPaired execution .right).close
  rightClosedExact := rfl
  grouping := godelOperationalGroupingWithoutRead execution
  groupingExact := rfl
  leftRuntimeExact := rfl
  rightRuntimeExact := rfl
  leftTerminalExact := rfl
  rightTerminalExact := rfl

def reducedTerminalFrom
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    ClosurePole → GodelOperationalMemory execution
  | .left =>
      (godelOperationalRealizationWithoutRead execution).project
        grouping.leftTerminal
  | .right =>
      (godelOperationalRealizationWithoutRead execution).project
        grouping.rightTerminal

def reducedTerminal : ClosurePole → GodelOperationalMemory execution :=
  reducedTerminalFrom execution (storedClosureGrouping execution).grouping

/-- The convergence proof is transported from the collision already retained
by the canonical grouping.  The image targets themselves are projections of
its stored terminals; no reduced run is re-executed to choose them. -/
theorem reducedTerminalsConvergeFrom
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    reducedTerminalFrom execution grouping .left =
      reducedTerminalFrom execution grouping .right := by
  let realization := godelOperationalRealizationWithoutRead execution
  have leftExact :
      reducedTerminalFrom execution grouping .left =
        Grouping.Continuation.run realization.reduced.next
          (realization.project (semanticSource execution)) grouping.requests :=
    (congrArg realization.project grouping.leftRun.terminal_eq_run).trans
      (godelOperationalRunExact execution (semanticSource execution)
        grouping.requests)
  have rightExact :
      reducedTerminalFrom execution grouping .right =
        Grouping.Continuation.run realization.reduced.next
          (realization.project (syntacticSource execution)) grouping.requests :=
    (congrArg realization.project grouping.rightRun.terminal_eq_run).trans
      (godelOperationalRunExact execution (syntacticSource execution)
        grouping.requests)
  exact leftExact.trans (grouping.terminalCollision.trans rightExact.symm)

theorem reducedTerminalsConverge :
    reducedTerminal execution .left = reducedTerminal execution .right :=
  reducedTerminalsConvergeFrom execution
    (storedClosureGrouping execution).grouping

/-- Exact dependent receipts selecting one of the two already executed close
runs. -/
inductive ClosureProduction
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    (pole : ClosurePole) → GodelOperationalMemory execution → Type (max uA uC uP uV)
  | left : ClosureProduction grouping .left
      (reducedTerminalFrom execution grouping .left)
  | right : ClosureProduction grouping .right
      (reducedTerminalFrom execution grouping .right)

def imageFrom (grouping : GodelOperationalGroupingWithoutRead execution) :
    PerimetralGrouping.ProducedOperationalImage (profiles execution) where
  Target := GodelOperationalMemory execution
  Production := ClosureProduction execution grouping
  execute
    | .left => ⟨reducedTerminalFrom execution grouping .left, .left⟩
    | .right => ⟨reducedTerminalFrom execution grouping .right, .right⟩

def image : PerimetralGrouping.ProducedOperationalImage (profiles execution) :=
  imageFrom execution (storedClosureGrouping execution).grouping

/-- Runtime-indexed receipts for the two closure productions.  The stored
master package contains the paired Strong transition that reaches the source
terminal selected by each constructor. -/
inductive StoredClosureProduction
    (stored : StoredClosureGrouping execution) :
    (pole : ClosurePole) → GodelOperationalMemory execution →
      Type (max uA uC uP uV)
  | left : StoredClosureProduction stored .left
      (reducedTerminalFrom execution stored.grouping .left)
  | right : StoredClosureProduction stored .right
      (reducedTerminalFrom execution stored.grouping .right)

def imageOfStored (stored : StoredClosureGrouping execution) :
    PerimetralGrouping.ProducedOperationalImage (profiles execution) where
  Target := GodelOperationalMemory execution
  Production := StoredClosureProduction execution stored
  execute
    | .left =>
        ⟨reducedTerminalFrom execution stored.grouping .left, .left⟩
    | .right =>
        ⟨reducedTerminalFrom execution stored.grouping .right, .right⟩

def executedGroupingOfStored (stored : StoredClosureGrouping execution) :
    PerimetralGrouping.ExecutedOperationalGrouping
      (imageOfStored execution stored) where
  left := (imageOfStored execution stored).produce .left
  right := (imageOfStored execution stored).produce .right
  targetsConverge := reducedTerminalsConvergeFrom execution stored.grouping

/-- The two Gödelian productions form the same common convergent family as
the SAT and ConLeche instances. -/
def operationalGroupingFan :
    PerimetralGrouping.OperationalGroupingFan (image execution) where
  Index := ClosurePole
  anchor := .left
  occurrence := fun pole => (image execution).produce pole
  commonTarget := reducedTerminal execution .right
  converges
    | .left => reducedTerminalsConverge execution
    | .right => rfl

def operationalGroupingFan_nontrivial :
    PerimetralGrouping.NontrivialOperationalGroupingFan
      (operationalGroupingFan execution) where
  second := .right
  sourcesDistinct := by
    intro same
    cases same

def runtimeInstance :
    ConstitutiveRuntimeAuthority.RuntimeState
      (PerimetralRuntime.constitutiveAuthority (Presentation execution)) :=
  (initialRuntime execution).toConstitutive

/-- Gödel closes every obligation of the common conditional interface. -/
def groupingInstance :
    ConstitutiveGrouping.Instance.{
      max (max (max uA uC) uP) uV,
      max (max (max uA uC) uP) uV,
      max (max (max uA uC) uP) uV,
      max (max (max uA uC) uP) uV,
      max (max (max uA uC) uP) uV,
      max (max (max uA uC) uP) uV,
      0, 0, 0, 0,
      max (max (max uA uC) uP) uV,
      max (max (max uA uC) uP) uV,
      0} where
  authority := PerimetralRuntime.constitutiveAuthority (Presentation execution)
  runtime := runtimeInstance execution
  scope := (parentScope execution).toConstitutive
  fiber := (fiber execution).toConstitutive
  profiles := profiles execution
  image := image execution
  fan := operationalGroupingFan execution
  nontrivial :=
    show ConstitutiveGrouping.NontrivialOperationalGroupingFan
        (operationalGroupingFan execution) from
      operationalGroupingFan_nontrivial execution

def executedGrouping :
    PerimetralGrouping.ExecutedOperationalGrouping (image execution) :=
  (groupingInstance execution).executedGrouping

theorem executedGrouping_nontrivial :
    PerimetralGrouping.NontrivialOperationalGrouping
      (executedGrouping execution) :=
  (groupingInstance execution).executedGrouping_nontrivial

/-! ## Contractual interpretation of the exact production receipts -/

def contractSemanticsFrom
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    ProducedContractSemantics (imageFrom execution grouping)
      (godelClosureContract execution) :=
  ⟨(fun
    | .left => semanticSource execution
    | .right => syntacticSource execution),
  (by
    intro source target production
    cases production <;> exact grouping.requests),
  (by
    intro source target production
    cases production
    · exact grouping.leftTerminal
    · exact grouping.rightTerminal),
  (by
    intro source target production
    cases production
    · exact grouping.leftEvents
    · exact grouping.rightEvents),
  (by
    intro source target production
    cases production
    · exact grouping.leftRun
    · exact grouping.rightRun),
  (by
    intro source target production
    cases production
    · exact (godelClosureContract execution).read
        grouping.leftTerminal
    · exact (godelClosureContract execution).read
        grouping.rightTerminal),
  (by
    intro source target production
    cases production <;> rfl)⟩

def contractSemantics :
    ProducedContractSemantics (image execution) (godelClosureContract execution) :=
  contractSemanticsFrom execution (storedClosureGrouping execution).grouping

/-- Contract semantics indexed by the paired runtime package.  The terminal
equalities retained by `stored` are consumed explicitly before the old run
certificates are returned. -/
def contractSemanticsOfStored (stored : StoredClosureGrouping execution) :
    ProducedContractSemantics (imageOfStored execution stored)
      (godelClosureContract execution) :=
  ⟨(fun
    | .left => semanticSource execution
    | .right => syntacticSource execution),
  (by
    intro source target production
    cases production <;> exact stored.grouping.requests),
  (by
    intro source target production
    cases production
    · exact stored.leftClosed.source
    · exact stored.rightClosed.source),
  (by
    intro source target production
    cases production
    · exact stored.grouping.leftEvents
    · exact stored.grouping.rightEvents),
  (by
    intro source target production
    cases production
    · rw [stored.leftTerminalExact]
      exact stored.grouping.leftRun
    · rw [stored.rightTerminalExact]
      exact stored.grouping.rightRun),
  (by
    intro source target production
    cases production
    · exact (godelClosureContract execution).read stored.leftClosed.source
    · exact (godelClosureContract execution).read stored.rightClosed.source),
  (by
    intro source target production
    cases production <;> rfl)⟩

def outcomeDisagreement :
    ProducedGroupingOutcomeDisagreement (contractSemantics execution)
      (executedGrouping execution) :=
  ⟨[],
    (godelTerminalSeparatorFromGrouping execution
      (storedClosureGrouping execution).grouping).different⟩

def terminalSeparator :
    FutureSeparator (godelClosureContract execution)
      ((contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).left)
      ((contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).right) :=
  (outcomeDisagreement execution).futureSeparator

def outcomeDisagreementOfStored (stored : StoredClosureGrouping execution) :
    ProducedGroupingOutcomeDisagreement
      (contractSemanticsOfStored execution stored)
      (executedGroupingOfStored execution stored) :=
  ⟨[], by
    change
      (godelClosureContract execution).outcome stored.leftClosed.source [] ≠
        (godelClosureContract execution).outcome stored.rightClosed.source []
    rw [stored.leftTerminalExact, stored.rightTerminalExact]
    exact (godelTerminalSeparatorFromGrouping execution stored.grouping).different⟩

def terminalSeparatorOfStored (stored : StoredClosureGrouping execution) :
    FutureSeparator (godelClosureContract execution)
      ((contractSemanticsOfStored execution stored).occurrenceTerminal
        (executedGroupingOfStored execution stored).left)
      ((contractSemanticsOfStored execution stored).occurrenceTerminal
        (executedGroupingOfStored execution stored).right) :=
  (outcomeDisagreementOfStored execution stored).futureSeparator

/-- The canonical executed Gödel grouping supplies a universal distinction
between its two contractual terminals under its own closure contract. -/
theorem terminalRepresentationNecessity :
    ExactRepresentationNecessity (godelClosureContract execution)
      ((contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).left)
      ((contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).right) :=
  (outcomeDisagreement execution).exactRepresentationNecessity

/-- Stored runtime data supplies the same necessity before transport to the
canonical public grouping. -/
theorem terminalRepresentationNecessityOfStored
    (stored : StoredClosureGrouping execution) :
    ExactRepresentationNecessity (godelClosureContract execution)
      ((contractSemanticsOfStored execution stored).occurrenceTerminal
        (executedGroupingOfStored execution stored).left)
      ((contractSemanticsOfStored execution stored).occurrenceTerminal
        (executedGroupingOfStored execution stored).right) :=
  (outcomeDisagreementOfStored execution stored).exactRepresentationNecessity

/-- Canonical public products obtained by eliminating the exactness witness of
one stored master grouping.  The constructor below is the only producer: it
derives both fields from that master grouping after transporting it to the
canonical public presentation. -/
structure CanonicalClosureProducts where
  grouping : PerimetralGrouping.ExecutedOperationalGrouping (image execution)
  groupingExact : grouping = executedGrouping execution
  separator : FutureSeparator (godelClosureContract execution)
    ((contractSemantics execution).occurrenceTerminal
      (executedGrouping execution).left)
    ((contractSemantics execution).occurrenceTerminal
      (executedGrouping execution).right)
  separatorExact : separator = terminalSeparator execution

def canonicalClosureProducts
    (grouping : GodelOperationalGroupingWithoutRead execution)
    (groupingExact : grouping = godelOperationalGroupingWithoutRead execution) :
    CanonicalClosureProducts execution := by
  cases groupingExact
  exact
    { grouping := executedGrouping execution
      groupingExact := rfl
      separator := terminalSeparator execution
      separatorExact := rfl }

/-! ## Conservativity with the preceding specialized presentation

These declarations occur after the canonical producer.  They can compare the
common route with the preceding specialized terms, but cannot serve as inputs
to `canonicalClosureProducts` or to any definition on its construction path.
-/

/-- The preceding common-memory grouping reconstructed from an explicit
stored grouping.  It remains available only for conservativity statements. -/
def executedGroupingFrom
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    PerimetralGrouping.ExecutedOperationalGrouping
      (imageFrom execution grouping) where
  left := (imageFrom execution grouping).produce .left
  right := (imageFrom execution grouping).produce .right
  targetsConverge := reducedTerminalsConvergeFrom execution grouping

theorem executedGroupingFrom_nontrivial
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    PerimetralGrouping.NontrivialOperationalGrouping
      (executedGroupingFrom execution grouping) where
  sourcesDistinct := by
    intro same
    cases same

theorem groupingInstance_executed_exact :
    (groupingInstance execution).executedGrouping =
      executedGroupingFrom execution
        (storedClosureGrouping execution).grouping := by
  rfl

/-- The preceding finite outcome disagreement, reconstructed from an explicit
stored grouping for comparison with the canonical common route. -/
def outcomeDisagreementFrom
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    ProducedGroupingOutcomeDisagreement
      (contractSemanticsFrom execution grouping)
      (executedGroupingFrom execution grouping) :=
  ⟨[],
    (godelTerminalSeparatorFromGrouping execution
      grouping).different⟩

def terminalSeparatorFrom
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    FutureSeparator (godelClosureContract execution)
      ((contractSemanticsFrom execution grouping).occurrenceTerminal
        (executedGroupingFrom execution grouping).left)
      ((contractSemanticsFrom execution grouping).occurrenceTerminal
        (executedGroupingFrom execution grouping).right) :=
  (outcomeDisagreementFrom execution grouping).futureSeparator

@[simp] theorem leftTerminalFrom_exact
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    (contractSemanticsFrom execution grouping).occurrenceTerminal
        (executedGroupingFrom execution grouping).left =
      grouping.leftTerminal :=
  rfl

@[simp] theorem rightTerminalFrom_exact
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    (contractSemanticsFrom execution grouping).occurrenceTerminal
        (executedGroupingFrom execution grouping).right =
      grouping.rightTerminal :=
  rfl

@[simp] theorem leftTerminal_exact :
    (contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).left =
      (godelOperationalGroupingWithoutRead execution).leftTerminal :=
  rfl

@[simp] theorem rightTerminal_exact :
    (contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).right =
      (godelOperationalGroupingWithoutRead execution).rightTerminal :=
  rfl

@[simp] theorem terminalSeparatorFrom_requests
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    (terminalSeparatorFrom execution grouping).requests = [] :=
  rfl

@[simp] theorem terminalSeparator_requests :
    (terminalSeparator execution).requests = [] :=
  rfl

theorem everyExactRealizationSeparatesProducedTerminals
    {Memory : Type (max uA uC uP uV)}
    (realization : ExactRealization (godelClosureContract execution) Memory) :
    realization.project
        ((contractSemantics execution).occurrenceTerminal
          (executedGrouping execution).left) ≠
      realization.project
        ((contractSemantics execution).occurrenceTerminal
          (executedGrouping execution).right) :=
  terminalRepresentationNecessity execution Memory realization

theorem everyExactRealizationSeparatesStoredTerminals
    (grouping : GodelOperationalGroupingWithoutRead execution)
    {Memory : Type (max uA uC uP uV)}
    (realization : ExactRealization (godelClosureContract execution) Memory) :
    realization.project
        ((contractSemanticsFrom execution grouping).occurrenceTerminal
          (executedGroupingFrom execution grouping).left) ≠
      realization.project
        ((contractSemanticsFrom execution grouping).occurrenceTerminal
          (executedGroupingFrom execution grouping).right) :=
  (outcomeDisagreementFrom execution grouping).exactRepresentationNecessity
    Memory realization

/-- The separation route that consumes the paired Strong runtime, the
executed closure states, and the grouping terminals retained by one master
package. -/
theorem everyExactRealizationSeparatesRuntimeTerminals
    (stored : StoredClosureGrouping execution)
    {Memory : Type (max uA uC uP uV)}
    (realization : ExactRealization (godelClosureContract execution) Memory) :
    realization.project
        ((contractSemanticsOfStored execution stored).occurrenceTerminal
          (executedGroupingOfStored execution stored).left) ≠
      realization.project
        ((contractSemanticsOfStored execution stored).occurrenceTerminal
          (executedGroupingOfStored execution stored).right) :=
  terminalRepresentationNecessityOfStored execution stored Memory realization

/-- The common grouping route yields exactly the public terminal obligation
for the canonical stored grouping. -/
theorem everyExactRealizationSeparatesCanonicalTerminals
    {Memory : Type (max uA uC uP uV)}
    (realization : ExactRealization (godelClosureContract execution) Memory) :
    realization.project
        (godelOperationalGroupingWithoutRead execution).leftTerminal ≠
      realization.project
        (godelOperationalGroupingWithoutRead execution).rightTerminal := by
  simpa only [leftTerminal_exact, rightTerminal_exact] using
    (everyExactRealizationSeparatesProducedTerminals execution realization)

end GodelPerimetralRuntimeGrouping
end ConstitutiveCircularity.Instances.Godel
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.Presentation
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.initialPrefix
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.initialRuntime
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.initialRuntimeFromDeployment
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.initialDeployedRuntime
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.PairedState
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.PairedState.runtime
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.PairedState.runtimeFromDeployment
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.initialPaired
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.close_perimetralHistory
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.PairedState.continue
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.PairedState.close
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.parentScope
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.fiber
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.profiles
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.StoredClosureGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.StoredClosureGrouping.runtime
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.StoredClosureGrouping.runtimeFromDeployment
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.StoredClosureGrouping.runtimeExact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.StoredClosureGrouping.leftRuntimeExact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.StoredClosureGrouping.rightRuntimeExact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.storedClosureGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.reducedTerminalFrom
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.reducedTerminal
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.reducedTerminalsConvergeFrom
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.reducedTerminalsConverge
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.ClosureProduction
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.imageFrom
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.image
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.StoredClosureProduction
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.imageOfStored
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.executedGroupingOfStored
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.executedGroupingFrom
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.executedGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.executedGroupingFrom_nontrivial
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.executedGrouping_nontrivial
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.operationalGroupingFan
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.operationalGroupingFan_nontrivial
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.runtimeInstance
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.groupingInstance
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.groupingInstance_executed_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.contractSemanticsFrom
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.contractSemantics
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.contractSemanticsOfStored
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.outcomeDisagreementFrom
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.outcomeDisagreement
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.terminalSeparatorFrom
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.terminalSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.outcomeDisagreementOfStored
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.terminalSeparatorOfStored
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.terminalRepresentationNecessity
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.terminalRepresentationNecessityOfStored
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.CanonicalClosureProducts
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.canonicalClosureProducts
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.leftTerminalFrom_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.rightTerminalFrom_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.leftTerminal_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.rightTerminal_exact
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.terminalSeparatorFrom_requests
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.terminalSeparator_requests
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.everyExactRealizationSeparatesProducedTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.everyExactRealizationSeparatesStoredTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.everyExactRealizationSeparatesRuntimeTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping.everyExactRealizationSeparatesCanonicalTerminals
/- AXIOM_AUDIT_END -/
