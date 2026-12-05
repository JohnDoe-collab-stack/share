import ConstitutiveCircularity.Execution.ExecutedRelationalOccurrence
import ConstitutiveCircularity.Runtime.RelationalGeneratedHistory

/-!
# Runtime package of one produced formation

An instance supplies one exact executed occurrence.  This package is its
single downstream authority for the singleton relational history, the
generated history, the reached runtime state, and the runtime instance.
Instance-specific states, transitions, receipts, profiles, and readouts stay
outside this module.
-/

namespace ConstitutiveSearch
namespace GeneratedHistoryRuntime

universe uState uRequest uRun

/-- One already produced formation occurrence.  The private constructor keeps
all downstream objects tied to this exact head. -/
structure ProducedFormation
    {State : Type uState} {Request : Type uRequest}
    (Run : State → Request → State → Type uRun)
    (source : State) where
  private mk ::
  head : ExecutedRelationalOccurrence Run source

namespace ProducedFormation

variable {State : Type uState} {Request : Type uRequest}
  {Run : State → Request → State → Type uRun}
  {source : State}

/-- Form the common runtime package from the occurrence already produced by
the instance. -/
def ofHead (head : ExecutedRelationalOccurrence Run source) :
    ProducedFormation Run source :=
  { head := head }

/-- The unique singleton relational history headed by the stored occurrence. -/
def history (formation : ProducedFormation Run source) :
    ExecutedRelationalHistory Run source [formation.head.request]
      formation.head.target :=
  .cons formation.head (.nil formation.head.target)

/-- The generated history is the canonical conversion of that same singleton
relational history. -/
def generatedHistory (formation : ProducedFormation Run source) :
    StrongPerimetralTurning.History (Relational.RelationalStep Run)
      source formation.head.target :=
  Relational.toStrongHistory formation.history

/-- The reached generated-history state retains the generated singleton
history derived from the stored occurrence. -/
def runtimeState (formation : ProducedFormation Run source) :
    RuntimeState (Relational.relationalParameters Run source) :=
  RuntimeState.ofHistory formation.generatedHistory

/-- The canonical runtime instance shares the parameters and exact reached
state already derived by this package. -/
def runtimeInstance (formation : ProducedFormation Run source) : Instance where
  parameters := Relational.relationalParameters Run source
  state := formation.runtimeState

@[simp] theorem history_head (formation : ProducedFormation Run source) :
    formation.history =
      .cons formation.head (.nil formation.head.target) :=
  rfl

@[simp] theorem generatedHistory_exact
    (formation : ProducedFormation Run source) :
    formation.generatedHistory =
      Relational.toStrongHistory formation.history :=
  rfl

@[simp] theorem runtimeState_history
    (formation : ProducedFormation Run source) :
    formation.runtimeState.history = formation.generatedHistory :=
  rfl

@[simp] theorem runtimeInstance_state
    (formation : ProducedFormation Run source) :
    formation.runtimeInstance.state = formation.runtimeState :=
  rfl

end ProducedFormation
end GeneratedHistoryRuntime
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.ofHead
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.history
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.generatedHistory
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.runtimeState
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.runtimeInstance
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.history_head
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.generatedHistory_exact
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.runtimeState_history
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.ProducedFormation.runtimeInstance_state
/- AXIOM_AUDIT_END -/
