import ConstitutiveCircularity.Foundation.History
import ConstitutiveCircularity.Foundation.FiniteOccurrencePersistence
import ConstitutiveCircularity.Runtime.Authority

/-!
# Canonical runtime over generated histories

The runtime has one owner and one dynamics. Its state retains one exact
proof-relevant history; one advance is one positive step at the reached
endpoint. The successor and the old/fresh occurrence split are projections of
that same stored advance.
-/

namespace ConstitutiveSearch
namespace GeneratedHistoryRuntime

open StrongPerimetralTurning
open ConstitutiveRuntimeAuthority

universe uState uStep

set_option linter.checkUnivs false in
/-- The only instance parameters of the canonical generated-history runtime. -/
structure Parameters where
  State : Type uState
  Step : State → State → Type uStep
  origin : State

/-- One reached endpoint together with the exact history that reaches it. -/
structure RuntimeState (parameters : Parameters) where
  private mk ::
  endpoint : parameters.State
  history : History parameters.Step parameters.origin endpoint

set_option linter.checkUnivs false in
/-- One complete instantiation of the generated-history runtime. -/
structure Instance where
  parameters : Parameters.{uState, uStep}
  state : RuntimeState parameters

namespace RuntimeState

def root (parameters : Parameters) : RuntimeState parameters :=
  { endpoint := parameters.origin
    history := .root }

def ofHistory {parameters : Parameters} {endpoint : parameters.State}
    (history : History parameters.Step parameters.origin endpoint) :
    RuntimeState parameters :=
  { endpoint := endpoint
    history := history }

private def packed {parameters : Parameters} (state : RuntimeState parameters) :
    Σ endpoint, History parameters.Step parameters.origin endpoint :=
  ⟨state.endpoint, state.history⟩

private def ofPacked {parameters : Parameters}
    (packed : Σ endpoint, History parameters.Step parameters.origin endpoint) :
    RuntimeState parameters :=
  RuntimeState.ofHistory packed.2

end RuntimeState

/-- One positive step at the endpoint of the exact source history. -/
structure ExecutedAdvance {parameters : Parameters}
    (source : RuntimeState parameters) where
  private mk ::
  target : parameters.State
  step : parameters.Step source.endpoint target

namespace ExecutedAdvance

variable {parameters : Parameters} {source : RuntimeState parameters}

def ofStep (source : RuntimeState parameters) {target : parameters.State}
    (step : parameters.Step source.endpoint target) : ExecutedAdvance source :=
  { target := target
    step := step }

def next (advance : ExecutedAdvance source) : RuntimeState parameters :=
  RuntimeState.ofHistory (.extend source.history advance.step)

@[simp] theorem next_history (advance : ExecutedAdvance source) :
    advance.next.history = .extend source.history advance.step :=
  rfl

/-- The exact old-plus-fresh decomposition is the common finite occurrence
persistence theorem specialized to this stored step. -/
def occurrenceSplit (advance : ExecutedAdvance source) :
    ExactTypeTransport
      (History.Occurrence source.history ⊕ Unit)
      (History.Occurrence advance.next.history) :=
  History.appendExactlyOneOccurrenceTransport source.history
    (.single advance.step)

def oldOccurrence (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence source.history) :
    History.Occurrence advance.next.history :=
  advance.occurrenceSplit.forward (.inl occurrence)

def freshOccurrence (advance : ExecutedAdvance source) :
    History.Occurrence advance.next.history :=
  advance.occurrenceSplit.forward (.inr ())

@[simp] theorem occurrenceSplit_old (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence source.history) :
    advance.occurrenceSplit.forward (.inl occurrence) =
      History.Occurrence.earlier occurrence :=
  rfl

@[simp] theorem occurrenceSplit_fresh (advance : ExecutedAdvance source) :
    advance.occurrenceSplit.forward (.inr ()) = History.Occurrence.last :=
  rfl

theorem oldOccurrence_injective (advance : ExecutedAdvance source) :
    Function.Injective advance.oldOccurrence := by
  intro left right same
  exact History.Occurrence.earlier.inj same

theorem old_fresh_disjoint (advance : ExecutedAdvance source)
    (old : History.Occurrence source.history) :
    advance.oldOccurrence old ≠ advance.freshOccurrence := by
  intro same
  cases same

def classifyOccurrence (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence advance.next.history) :
    History.Occurrence source.history ⊕ Unit :=
  advance.occurrenceSplit.backward occurrence

@[simp] theorem classify_old (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence source.history) :
    advance.classifyOccurrence (advance.oldOccurrence occurrence) =
      .inl occurrence :=
  rfl

@[simp] theorem classify_fresh (advance : ExecutedAdvance source) :
    advance.classifyOccurrence advance.freshOccurrence = .inr () :=
  rfl

theorem oldLocated (advance : ExecutedAdvance source)
    (old : History.Occurrence source.history) :
    (advance.oldOccurrence old).locatedStep = old.locatedStep :=
  rfl

end ExecutedAdvance

/-- A positive source of steps, separated from the runtime operations. -/
structure TotalProducer (parameters : Parameters) where
  produce : (source : parameters.State) →
    Σ target, parameters.Step source target

namespace TotalProducer

def execute {parameters : Parameters} (producer : TotalProducer parameters)
    (source : RuntimeState parameters) : ExecutedAdvance source :=
  let produced := producer.produce source.endpoint
  ExecutedAdvance.ofStep source produced.2

end TotalProducer

/-- The generated-history instance of the common constitutive runtime
authority. The abstract history is the exact reached state itself, so no
endpoint or history is reconstructed by the adapter. -/
def authority (parameters : Parameters) : ConstitutiveRuntimeAuthority.Authority where
  Node := parameters.State
  Formation := parameters.Step
  History := RuntimeState parameters
  Occurrence := fun state => History.Occurrence state.history
  located := fun occurrence =>
    ⟨occurrence.locatedStep.source,
      occurrence.locatedStep.target,
      occurrence.locatedStep.step⟩
  Reached := fun _ => Unit
  Advance := fun state _ => ExecutedAdvance state
  nextHistory := fun _ advance => advance.next
  nextReached := fun _ _ => ()
  occurrenceSplit := fun _ advance => advance.occurrenceSplit
  oldLocated := fun _ advance old => by
    cases advance.oldLocated old
    rfl

namespace RuntimeState

/-- View this exact generated-history state as a reached state of the common
runtime authority. -/
def runtime {parameters : Parameters} (state : RuntimeState parameters) :
    ConstitutiveRuntimeAuthority.RuntimeState (authority parameters) where
  history := state
  reached := ()

@[simp] theorem runtime_history {parameters : Parameters}
    (state : RuntimeState parameters) : state.runtime.history = state :=
  rfl

end RuntimeState

namespace ExecutedAdvance

/-- View the same stored step through the common runtime authority. -/
def toAuthority {parameters : Parameters} {source : RuntimeState parameters}
    (advance : ExecutedAdvance source) :
    ConstitutiveRuntimeAuthority.ExecutedAdvance
      (authority parameters) source.runtime :=
  advance

@[simp] theorem toAuthority_next {parameters : Parameters}
    {source : RuntimeState parameters} (advance : ExecutedAdvance source) :
    advance.toAuthority.next = advance.next.runtime :=
  rfl

end ExecutedAdvance

end GeneratedHistoryRuntime
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Parameters
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.RuntimeState
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Instance
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.RuntimeState.root
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.RuntimeState.ofHistory
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.ofStep
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.next
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.next_history
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.occurrenceSplit
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.oldOccurrence
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.freshOccurrence
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.occurrenceSplit_old
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.occurrenceSplit_fresh
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.oldOccurrence_injective
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.old_fresh_disjoint
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.classifyOccurrence
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.classify_old
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.classify_fresh
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.oldLocated
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.TotalProducer
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.TotalProducer.execute
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.authority
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.RuntimeState.runtime
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.RuntimeState.runtime_history
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.toAuthority
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ExecutedAdvance.toAuthority_next
/- AXIOM_AUDIT_END -/
