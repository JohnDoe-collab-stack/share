import ConstitutiveCircularity.Foundation.History
import ConstitutiveCircularity.Execution.ExecutedRelationalOccurrence
import ConstitutiveCircularity.Runtime.GeneratedHistory

/-!
# Executed relational histories as generated histories

This module is the neutral bridge between an already executed,
request-indexed relational history and the common generated-history runtime.
Both conversions consume the same stored executions.  No request, endpoint,
or run witness is reconstructed from a readout.
-/

namespace ConstitutiveSearch
namespace GeneratedHistoryRuntime
namespace Relational

open StrongPerimetralTurning

universe uState uRequest uRun uStep

variable {State : Type uState} {Request : Type uRequest}
  {Run : State → Request → State → Type uRun}

private def prependPacked
    {Step : State → State → Type uStep} {source middle : State}
    (first : History Step source middle)
    (packed : Σ target, History Step middle target) :
    Σ target, History Step source target :=
  ⟨packed.1, History.append first packed.2⟩

abbrev RelationalStep (Run : State → Request → State → Type uRun)
    (source target : State) : Type (max uRequest uRun) :=
  Σ request : Request, Run source request target

def relationalParameters (Run : State → Request → State → Type uRun)
    (source : State) : Parameters where
  State := State
  Step := RelationalStep Run
  origin := source

def relationalSingleton {source : State}
    (head : ExecutedRelationalOccurrence Run source) :
    History (RelationalStep Run) source head.target :=
  .extend .root ⟨head.request, head.execution⟩

def toStrongHistory :
    {source terminal : State} → {requests : List Request} →
    ExecutedRelationalHistory Run source requests terminal →
      History (RelationalStep Run) source terminal
  | _, _, _, .nil _ => .root
  | _, _, _, .cons head tail =>
      History.append (relationalSingleton head) (toStrongHistory tail)

/-- Append the exact executed occurrence through the common relational-history
append.  The request list and terminal remain indices of the same executions. -/
def snocExecuted {source current : State} {requests : List Request}
    (history : ExecutedRelationalHistory Run source requests current)
    (occurrence : ExecutedRelationalOccurrence Run current) :
    ExecutedRelationalHistory Run source
      (requests ++ [occurrence.request]) occurrence.target :=
  ExecutedRelationalHistory.append history
    (.cons occurrence (.nil occurrence.target))

private def snocPackedExecuted {source current target : State}
    (packed : Σ requests,
      ExecutedRelationalHistory Run source requests current)
    (request : Request) (execution : Run current request target) :
    Σ requests, ExecutedRelationalHistory Run source requests target :=
  ⟨packed.1 ++ [request],
    snocExecuted packed.2
      { request := request
        target := target
        execution := execution }⟩

private def prependPackedExecuted {source terminal : State}
    (head : ExecutedRelationalOccurrence Run source)
    (packed : Σ requests,
      ExecutedRelationalHistory Run head.target requests terminal) :
    Σ requests, ExecutedRelationalHistory Run source requests terminal :=
  ⟨head.request :: packed.1, .cons head packed.2⟩

/-- Reconstruct the request-indexed relational history from the same stored
generated steps. This is a structural inverse only: execution remains
authorized by the original relational witnesses. -/
def fromStrongHistory :
    {source terminal : State} →
    (history : History (RelationalStep Run) source terminal) →
      Σ requests, ExecutedRelationalHistory Run source requests terminal :=
  fun {source terminal} history =>
    match history with
    | .root => ⟨[], .nil source⟩
    | .extend history ⟨request, execution⟩ =>
        snocPackedExecuted (fromStrongHistory history) request execution

@[simp] theorem toStrongHistory_nil (source : State) :
    toStrongHistory (Run := Run) (.nil source) = .root :=
  rfl

@[simp] theorem toStrongHistory_cons {source terminal : State}
    {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal) :
    toStrongHistory (.cons head tail) =
      History.append (relationalSingleton head) (toStrongHistory tail) :=
  rfl

theorem toStrongHistory_snoc {source current : State}
    {requests : List Request}
    (history : ExecutedRelationalHistory Run source requests current)
    (occurrence : ExecutedRelationalOccurrence Run current) :
    toStrongHistory (snocExecuted history occurrence) =
      .extend (toStrongHistory history)
        ⟨occurrence.request, occurrence.execution⟩ := by
  induction history with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      change History.append (relationalSingleton head)
          (toStrongHistory (snocExecuted tail occurrence)) =
        .extend
          (History.append (relationalSingleton head) (toStrongHistory tail))
          ⟨occurrence.request, occurrence.execution⟩
      rw [inductionHypothesis]
      rfl

@[simp] theorem toStrongHistory_fromStrongHistory
    {source terminal : State}
    (history : History (RelationalStep Run) source terminal) :
    toStrongHistory (fromStrongHistory history).2 = history := by
  induction history with
  | root => rfl
  | extend history step inductionHypothesis =>
      cases step with
      | mk request execution =>
          let occurrence : ExecutedRelationalOccurrence Run _ :=
            { request := request
              target := _
              execution := execution }
          exact
            (toStrongHistory_snoc (fromStrongHistory history).2 occurrence).trans
              (congrArg
                (fun prior => History.extend prior ⟨request, execution⟩)
                inductionHypothesis)

theorem fromStrongHistory_prepend {source terminal : State}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : History (RelationalStep Run) head.target terminal) :
    fromStrongHistory
        (History.append (relationalSingleton head) tail) =
      prependPackedExecuted head (fromStrongHistory tail) := by
  induction tail with
  | root => rfl
  | extend tail step inductionHypothesis =>
      cases step with
      | mk request execution =>
          exact congrArg
            (fun packed => snocPackedExecuted packed request execution)
            inductionHypothesis

@[simp] theorem fromStrongHistory_toStrongHistory
    {source terminal : State} {requests : List Request}
    (history : ExecutedRelationalHistory Run source requests terminal) :
    fromStrongHistory (toStrongHistory history) = ⟨requests, history⟩ := by
  induction history with
  | nil => rfl
  | @cons source terminal requests head tail inductionHypothesis =>
      rw [toStrongHistory_cons, fromStrongHistory_prepend]
      exact congrArg
        (fun packed : Σ tailRequests,
            ExecutedRelationalHistory Run head.target tailRequests terminal =>
          prependPackedExecuted head packed)
        inductionHypothesis

def relationalHeadOccurrence {source terminal : State}
    {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal) :
    History.Occurrence (toStrongHistory (.cons head tail)) :=
  History.embedLeftOccurrence
    (.last : History.Occurrence (relationalSingleton head))
    (toStrongHistory tail)

def relationalTailOccurrence {source terminal : State}
    {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal)
    (occurrence : History.Occurrence (toStrongHistory tail)) :
    History.Occurrence (toStrongHistory (.cons head tail)) :=
  History.embedRightOccurrence (relationalSingleton head) occurrence

@[simp] theorem relationalHeadOccurrence_locatedStep
    {source terminal : State} {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal) :
    (relationalHeadOccurrence head tail).locatedStep =
      { source := source
        target := head.target
        step := ⟨head.request, head.execution⟩ } :=
  History.locatedStep_embedLeft
    (.last : History.Occurrence (relationalSingleton head))
    (toStrongHistory tail)

@[simp] theorem relationalTailOccurrence_locatedStep
    {source terminal : State} {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal)
    (occurrence : History.Occurrence (toStrongHistory tail)) :
    (relationalTailOccurrence head tail occurrence).locatedStep =
      occurrence.locatedStep :=
  History.locatedStep_embedRight (relationalSingleton head) occurrence

theorem relationalTailOccurrence_injective {source terminal : State}
    {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal) :
    Function.Injective (relationalTailOccurrence head tail) :=
  History.embedRightOccurrence_injective (relationalSingleton head)

theorem relationalHead_tail_disjoint {source terminal : State}
    {requests : List Request}
    (head : ExecutedRelationalOccurrence Run source)
    (tail : ExecutedRelationalHistory Run head.target requests terminal)
    (occurrence : History.Occurrence (toStrongHistory tail)) :
    relationalHeadOccurrence head tail ≠
      relationalTailOccurrence head tail occurrence :=
  History.leftRightDisjoint _ _

end Relational
end GeneratedHistoryRuntime
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.RelationalStep
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalParameters
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalSingleton
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.toStrongHistory
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.snocExecuted
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.fromStrongHistory
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.toStrongHistory_nil
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.toStrongHistory_cons
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.toStrongHistory_snoc
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.toStrongHistory_fromStrongHistory
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.fromStrongHistory_prepend
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.fromStrongHistory_toStrongHistory
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalHeadOccurrence
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalTailOccurrence
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalHeadOccurrence_locatedStep
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalTailOccurrence_locatedStep
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalTailOccurrence_injective
#print axioms ConstitutiveSearch.GeneratedHistoryRuntime.Relational.relationalHead_tail_disjoint
/- AXIOM_AUDIT_END -/
