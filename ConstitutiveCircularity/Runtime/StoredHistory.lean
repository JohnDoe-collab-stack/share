import ConstitutiveCircularity.Execution.ExecutedRelationalOccurrence
import ConstitutiveCircularity.Runtime.Authority

/-!
# Runtime cursor over an executed relational history

The cursor is an inductive zipper into one stored master history.  Advancing it
consumes the next stored occurrence and extends the executed prefix; it never
replays a producer and never reconstructs an endpoint from a depth.
-/

namespace ConstitutiveSearch
namespace RelationalHistoryRuntime

open ConstitutiveRuntimeAuthority

universe uState uRequest uRun

variable {State : Type uState} {Request : Type uRequest}
  {Run : State → Request → State → Type uRun}

/-- A positively stored executed prefix with its exact terminal. -/
structure Prefix (Run : State → Request → State → Type uRun)
    (source : State) where
  terminal : State
  requests : List Request
  history : ExecutedRelationalHistory Run source requests terminal

/-- Occurrences of one prefix, in their executed order. -/
def PrefixOccurrence :
    {source terminal : State} → {requests : List Request} →
    ExecutedRelationalHistory Run source requests terminal → Type
  | _, _, _, .nil _ => Empty
  | _, _, _, .cons _ tail => Unit ⊕ PrefixOccurrence tail

/-- The source, target, request, and run carried by a prefix occurrence. -/
def located :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    PrefixOccurrence history →
      Σ source : State, Σ target : State,
        Σ request : Request, Run source request target
  | _, _, _, .nil _, occurrence => nomatch occurrence
  | _, _, _, .cons head tail, occurrence =>
      match occurrence with
      | .inl _ => ⟨_, head.target, head.request, head.execution⟩
      | .inr tailOccurrence => located (history := tail) tailOccurrence

/-- A position in one fixed master history.  The constructor path is the
decomposition witness; no equality of flattened request lists is used. -/
inductive Cursor :
    {source terminal : State} → {requests : List Request} →
    (master : ExecutedRelationalHistory Run source requests terminal) →
      Type (max uState uRequest (uRun + 1))
  | here {source terminal requests}
      {master : ExecutedRelationalHistory Run source requests terminal} :
      Cursor master
  | next {source terminal requests}
      {head : ExecutedRelationalOccurrence Run source}
      {tail : ExecutedRelationalHistory Run head.target requests terminal} :
      Cursor tail → Cursor (.cons head tail)

namespace Cursor

/-- The prefix selected by the cursor, retaining every consumed occurrence. -/
def executedPrefix
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    (cursor : Cursor master) : Prefix Run source :=
  match cursor with
  | .here =>
      { terminal := source
        requests := []
        history := .nil source }
  | @Cursor.next _ _ _ _ _ _ head _ tailCursor =>
      let tailPrefix := executedPrefix tailCursor
      { terminal := tailPrefix.terminal
        requests := head.request :: tailPrefix.requests
        history := .cons head tailPrefix.history }

/-- Evidence that the cursor still has one stored occurrence to consume. -/
inductive Advance :
    {source terminal : State} → {requests : List Request} →
    {master : ExecutedRelationalHistory Run source requests terminal} →
    (cursor : Cursor master) → Type (max uState uRequest (uRun + 1))
  | here {source terminal requests}
      {head : ExecutedRelationalOccurrence Run source}
      {tail : ExecutedRelationalHistory Run head.target requests terminal} :
      Advance (Cursor.here (master := .cons head tail))
  | next {source terminal requests}
      {head : ExecutedRelationalOccurrence Run source}
      {tail : ExecutedRelationalHistory Run head.target requests terminal}
      {cursor : Cursor tail} :
      Advance cursor → Advance (Cursor.next cursor)

/-- Move the zipper by consuming exactly the stored head of its suffix. -/
def Advance.nextCursor :
    {source terminal : State} → {requests : List Request} →
    {master : ExecutedRelationalHistory Run source requests terminal} →
    {cursor : Cursor master} → Advance cursor → Cursor master
  | _, _, _, _, _, .here => .next .here
  | _, _, _, _, _, .next advance => .next advance.nextCursor

/-- Decide from the zipper itself whether a next stored occurrence exists. -/
def advance? :
    {source terminal : State} → {requests : List Request} →
    {master : ExecutedRelationalHistory Run source requests terminal} →
    (cursor : Cursor master) → Option (Advance cursor)
  | _, _, _, master, cursor =>
      match cursor with
      | .here =>
          match master with
          | .nil _ => none
          | .cons _ _ => some .here
      | .next tailCursor =>
          Option.map Advance.next tailCursor.advance?

/-- The canonical terminal position of one stored master history.  It is
computed by consuming the constructors of that history, not from a length. -/
def terminal :
    {source terminal : State} → {requests : List Request} →
    (master : ExecutedRelationalHistory Run source requests terminal) →
      Cursor master
  | _, _, _, .nil _ => .here
  | _, _, _, .cons _ tail => .next (terminal tail)

/-- The canonical terminal cursor has no stored occurrence left to consume. -/
theorem terminal_no_advance :
    {source target : State} → {requests : List Request} →
    (master : ExecutedRelationalHistory Run source requests target) →
      advance? (terminal master) = none
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ tail => by
      change Option.map Advance.next (advance? (terminal tail)) = none
      rw [terminal_no_advance tail]
      rfl

/-- Exact old/fresh occurrence split produced by one cursor advance. -/
def Advance.occurrenceSplit :
    {source terminal : State} → {requests : List Request} →
    {master : ExecutedRelationalHistory Run source requests terminal} →
    {cursor : Cursor master} → (advance : Advance cursor) →
    ExactTypeTransport
      (PrefixOccurrence cursor.executedPrefix.history ⊕ Unit)
      (PrefixOccurrence advance.nextCursor.executedPrefix.history)
  | _, _, _, _, _, .here =>
      { forward := fun occurrence =>
          match occurrence with
          | .inl impossible => nomatch impossible
          | .inr _ => .inl ()
        backward := fun occurrence =>
          match occurrence with
          | .inl _ => .inr ()
          | .inr impossible => nomatch impossible
        forwardBackward := by
          intro occurrence
          cases occurrence with
          | inl impossible => exact Empty.elim impossible
          | inr freshUnit => cases freshUnit; rfl
        backwardForward := by
          intro occurrence
          cases occurrence with
          | inl freshUnit => cases freshUnit; rfl
          | inr impossible => exact Empty.elim impossible }
  | _, _, _, _, _, .next advance =>
      let tailSplit := advance.occurrenceSplit
      { forward := fun occurrence =>
          match occurrence with
          | .inl (.inl head) => .inl head
          | .inl (.inr old) => .inr (tailSplit.forward (.inl old))
          | .inr fresh => .inr (tailSplit.forward (.inr fresh))
        backward := fun occurrence =>
          match occurrence with
          | .inl head => .inl (.inl head)
          | .inr tail =>
              match tailSplit.backward tail with
              | .inl old => .inl (.inr old)
              | .inr fresh => .inr fresh
        forwardBackward := by
          intro occurrence
          cases occurrence with
          | inl old =>
              cases old with
              | inl head => cases head; rfl
              | inr tail =>
                  simp only
                  rw [tailSplit.forwardBackward]
          | inr fresh =>
              simp only
              change (match tailSplit.backward
                (tailSplit.forward (Sum.inr fresh)) with
                | .inl old => Sum.inl (Sum.inr old)
                | .inr freshUnit => Sum.inr freshUnit) = Sum.inr fresh
              rw [tailSplit.forwardBackward]
        backwardForward := by
          intro occurrence
          cases occurrence with
          | inl head => cases head; rfl
          | inr tail =>
              simp only
              have exact := tailSplit.backwardForward tail
              cases h : tailSplit.backward tail with
              | inl old =>
                  change Sum.inr (tailSplit.forward (Sum.inl old)) = Sum.inr tail
                  rw [h] at exact
                  exact congrArg Sum.inr exact
              | inr fresh =>
                  change Sum.inr (tailSplit.forward (Sum.inr fresh)) = Sum.inr tail
                  rw [h] at exact
                  exact congrArg Sum.inr exact }

theorem Advance.oldLocated
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    {cursor : Cursor master} (advance : Advance cursor)
    (old : PrefixOccurrence cursor.executedPrefix.history) :
    located (advance.occurrenceSplit.forward (.inl old)) = located old := by
  induction advance with
  | here => exact Empty.elim old
  | @next source terminal requests head tail cursor advance ih =>
      cases old with
      | inl headUnit => cases headUnit; rfl
      | inr tailOccurrence =>
          exact ih tailOccurrence

/-- The exact suffix of the master history selected by this cursor. -/
def remainingHistory :
    {source terminal : State} → {requests : List Request} →
    {master : ExecutedRelationalHistory Run source requests terminal} →
    Cursor master →
      Σ reached, Σ remainingRequests,
        ExecutedRelationalHistory Run reached remainingRequests terminal
  | source, _, requests, master, .here =>
      ⟨source, requests, master⟩
  | _, _, _, _, @Cursor.next _ _ _ _ _ _ _ _ cursor =>
      remainingHistory cursor

/-- Number of stored occurrences consumed before the selected suffix. -/
def offset :
    {source terminal : State} → {requests : List Request} →
    {master : ExecutedRelationalHistory Run source requests terminal} →
    Cursor master → Nat
  | _, _, _, _, .here => 0
  | _, _, _, _, .next cursor => cursor.offset + 1

def remainingLength
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    (cursor : Cursor master) : Nat :=
  cursor.remainingHistory.2.1.length

theorem remainingLength_add_offset :
    {source terminal : State} → {requests : List Request} →
    {master : ExecutedRelationalHistory Run source requests terminal} →
    (cursor : Cursor master) →
      cursor.remainingLength + cursor.offset = requests.length
  | _, _, _, _, .here => rfl
  | _, _, _, _, @Cursor.next _ _ _ _ _ _ _ _ cursor => by
      change cursor.remainingLength + (cursor.offset + 1) = _ + 1
      rw [← Nat.add_assoc, cursor.remainingLength_add_offset]

theorem remainingLength_le
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    (cursor : Cursor master) :
    cursor.remainingLength ≤ requests.length := by
  rw [← cursor.remainingLength_add_offset]
  exact Nat.le_add_right _ _

theorem remainingLength_lt
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    (cursor : Cursor master)
    (strict : cursor.offset ≠ 0) :
    cursor.remainingLength < requests.length := by
  rw [← cursor.remainingLength_add_offset]
  exact Nat.lt_add_of_pos_right (Nat.zero_lt_of_ne_zero strict)

end Cursor

/-- The abstract authority carried by one fixed executed relational history. -/
def authority
    {source terminal : State} {requests : List Request}
    (master : ExecutedRelationalHistory Run source requests terminal) : Authority where
  Node := State
  Formation := fun source target =>
    (request : Request) × Run source request target
  History := Cursor master
  Occurrence := fun cursor => PrefixOccurrence cursor.executedPrefix.history
  located := located
  Reached := fun _ => Unit
  Advance := fun cursor _ => Cursor.Advance cursor
  nextHistory := fun _ advance => advance.nextCursor
  nextReached := fun _ _ => ()
  occurrenceSplit := fun _ advance => advance.occurrenceSplit
  oldLocated := fun {_history} _ advance old =>
    Cursor.Advance.oldLocated advance old

/-- Initial runtime state at the root of the stored master history. -/
def initial
    {source terminal : State} {requests : List Request}
    (master : ExecutedRelationalHistory Run source requests terminal) :
    RuntimeState (authority master) where
  history := by
    change Cursor master
    exact Cursor.here
  reached := by
    change Unit
    exact ()

namespace Cursor

/-- View this exact cursor as the reached state of its stored-history
authority. -/
def runtime
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    (cursor : Cursor master) : RuntimeState (authority master) where
  history := cursor
  reached := ()

@[simp] theorem runtime_exact
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    (cursor : Cursor master) : cursor.runtime.history = cursor :=
  rfl

def Advance.nextAdvance
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    {cursor : Cursor master} (advance : Advance cursor) :
    ExecutedAdvance (authority := authority master) cursor.runtime :=
  advance

@[simp] theorem Advance.nextCursor_runtime
    {source terminal : State} {requests : List Request}
    {master : ExecutedRelationalHistory Run source requests terminal}
    {cursor : Cursor master} (advance : Advance cursor) :
    advance.nextCursor.runtime = advance.nextAdvance.next :=
  rfl

@[simp] theorem terminal_runtime
    {source terminalState : State} {requests : List Request}
    (master : ExecutedRelationalHistory Run source requests terminalState) :
    (terminal master).runtime.history = terminal master :=
  rfl

end Cursor

end RelationalHistoryRuntime
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Prefix
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.PrefixOccurrence
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.located
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.executedPrefix
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.Advance
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.Advance.nextCursor
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.advance?
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.terminal
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.terminal_no_advance
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.Advance.occurrenceSplit
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.Advance.oldLocated
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.remainingHistory
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.offset
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.remainingLength
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.remainingLength_add_offset
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.remainingLength_le
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.remainingLength_lt
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.authority
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.initial
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.runtime
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.runtime_exact
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.Advance.nextAdvance
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.Advance.nextCursor_runtime
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.Cursor.terminal_runtime
/- AXIOM_AUDIT_END -/
