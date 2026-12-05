import ConstitutiveCircularity.Execution.DemandIndexedSemanticHistory
import ConstitutiveCircularity.Runtime.StoredHistory

namespace ConstitutiveSearch
namespace RelationalHistoryRuntime

universe uState uRequest uRun uResource uMemory

variable {State : Type uState} {Request : Type uRequest}
  {Run : State → Request → State → Type uRun}
  {analyzer : OccurrenceDemandAnalyzer (Resource := Nat) Run}
  {ResourceCarrier : Type uResource}
  {Adjacent : Nat → ResourceCarrier → ResourceCarrier → Prop}
  {LevelLaw : Nat → ResourceCarrier → Prop}
  {Memory : State → Type uMemory}
  {producer : DemandIndexedStepProducer analyzer ResourceCarrier Adjacent
    LevelLaw Memory}

/-- The complete dependent head consumed by one produced-memory advance.
This record contains the data already stored by the trace constructor; it
does not call the producer. -/
structure StoredMemoryStep where
  source : State
  occurrence : ExecutedRelationalOccurrence Run source
  localIndices : List Nat
  exact : analyzer occurrence = some localIndices
  access : FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices
  old : Memory source
  next : Memory occurrence.target
  compatible :
    producer.Compatible occurrence localIndices exact old access next

/-- The path into a produced trace.  Its constructors mirror the path into the
executed history, so the two cannot drift to different occurrences. -/
inductive MemoryCursor :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    (trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory) → Type (max uState uRequest (uRun + 1) uResource uMemory)
  | here {source terminal requests}
      {history : ExecutedRelationalHistory Run source requests terminal}
      {initial : Memory source} {terminalMemory : Memory terminal}
      {trace : ProducedRelationalMemoryHistory producer history initial
        terminalMemory} :
      MemoryCursor trace
  | next {source terminal requests}
      {head : ExecutedRelationalOccurrence Run source}
      {tail : ExecutedRelationalHistory Run head.target requests terminal}
      {localIndices : List Nat}
      {exact : analyzer head = some localIndices}
      {access : FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices}
      {old : Memory source} {nextMemory : Memory head.target}
      {last : Memory terminal}
      {compatible : producer.Compatible head localIndices exact old access nextMemory}
      {following : ProducedRelationalMemoryHistory producer tail nextMemory last} :
      MemoryCursor following →
      MemoryCursor (.cons head tail localIndices exact access old nextMemory last
        compatible following)

namespace MemoryCursor

/-- Forget only the memory payload while retaining the identical zipper path. -/
def toHistoryCursor :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory} →
    MemoryCursor trace → Cursor history
  | _, _, _, _, _, _, _, .here => .here
  | _, _, _, _, _, _, _, .next cursor => .next cursor.toHistoryCursor

/-- The memory actually reached at a produced-trace cursor.  The dependent
pair keeps the exact state index together with its memory; no endpoint is
reconstructed from a cursor depth. -/
def currentMemory :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory} →
    MemoryCursor trace → Sigma Memory
  | _, _, _, _, initialMemory, _, _, .here => ⟨_, initialMemory⟩
  | _, _, _, _, _, _, _, .next cursor => cursor.currentMemory

/-- One stored produced edge available at the current cursor. -/
inductive Advance :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory} →
    (cursor : MemoryCursor trace) →
      Type (max uState uRequest (uRun + 1) uResource uMemory)
  | here {source terminal requests}
      {head : ExecutedRelationalOccurrence Run source}
      {tail : ExecutedRelationalHistory Run head.target requests terminal}
      {localIndices : List Nat}
      {exact : analyzer head = some localIndices}
      {access : FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices}
      {old : Memory source} {nextMemory : Memory head.target}
      {last : Memory terminal}
      {compatible : producer.Compatible head localIndices exact old access nextMemory}
      {following : ProducedRelationalMemoryHistory producer tail nextMemory last} :
      Advance (MemoryCursor.here (trace := .cons head tail localIndices exact
        access old nextMemory last compatible following))
  | next {source terminal requests}
      {head : ExecutedRelationalOccurrence Run source}
      {tail : ExecutedRelationalHistory Run head.target requests terminal}
      {localIndices : List Nat}
      {exact : analyzer head = some localIndices}
      {access : FiniteDemandAccess ResourceCarrier Adjacent LevelLaw localIndices}
      {old : Memory source} {nextMemory : Memory head.target}
      {last : Memory terminal}
      {compatible : producer.Compatible head localIndices exact old access nextMemory}
      {following : ProducedRelationalMemoryHistory producer tail nextMemory last}
      {cursor : MemoryCursor following} :
      Advance cursor →
        Advance (MemoryCursor.next
          (head := head) (tail := tail)
          (localIndices := localIndices) (exact := exact) (access := access)
          (old := old) (nextMemory := nextMemory) (last := last)
          (compatible := compatible) (following := following) cursor)

def Advance.nextCursor :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory} →
    {cursor : MemoryCursor trace} → Advance cursor → MemoryCursor trace
  | _, _, _, _, _, _, _, _, .here => .next .here
  | _, _, _, _, _, _, _, _, .next advance => .next advance.nextCursor

/-- Extract the already stored head at the current cursor. -/
def Advance.storedStep :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory} →
    {cursor : MemoryCursor trace} → Advance cursor →
      StoredMemoryStep (analyzer := analyzer) (producer := producer)
  | _, _, _, _, _, _, _, _, @Advance.here _ _ _ _ _ _ _ _ _ _ _ _
      head _ localIndices exact access old nextMemory _ compatible _ =>
      { source := _
        occurrence := head
        localIndices := localIndices
        exact := exact
        access := access
        old := old
        next := nextMemory
        compatible := compatible }
  | _, _, _, _, _, _, _, _, .next advance => advance.storedStep

def advance? :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory} →
    (cursor : MemoryCursor trace) → Option (Advance cursor)
  | _, _, _, _, _, _, trace, cursor =>
      match cursor with
      | .here =>
          match trace with
          | .nil _ => none
          | .cons _ _ _ _ _ _ _ _ _ _ => some .here
      | .next tailCursor => Option.map Advance.next tailCursor.advance?

/-- Consume the stored trace structurally to its terminal cursor. -/
def terminal :
    {source target : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests target} →
    {initial : Memory source} → {terminalMemory : Memory target} →
    (trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory) → MemoryCursor trace
  | _, _, _, _, _, _, .nil _ => .here
  | _, _, _, _, _, _, .cons _ _ _ _ _ _ _ _ _ following =>
      .next (terminal following)

theorem terminal_no_advance :
    {source target : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests target} →
    {initial : Memory source} → {terminalMemory : Memory target} →
    (trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory) → advance? (terminal trace) = none
  | _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, .cons _ _ _ _ _ _ _ _ _ following => by
      change Option.map Advance.next (advance? (terminal following)) = none
      rw [terminal_no_advance following]
      rfl

/-- Forgetting memory from the terminal produced-trace cursor yields exactly
the canonical terminal cursor of the same stored master history. -/
theorem terminal_toHistoryCursor :
    {source target : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests target} →
    {initial : Memory source} → {terminalMemory : Memory target} →
    (trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory) →
    (terminal trace).toHistoryCursor = Cursor.terminal history
  | _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, .cons _ _ _ _ _ _ _ _ _ following => by
      change Cursor.next (terminal following).toHistoryCursor =
        Cursor.next (Cursor.terminal _)
      rw [terminal_toHistoryCursor following]

/-- The terminal zipper reaches exactly the terminal memory stored by the
produced trace. -/
theorem terminal_memory_exact :
    {source target : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests target} →
    {initial : Memory source} → {terminalMemory : Memory target} →
    (trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory) →
    (terminal trace).currentMemory = ⟨target, terminalMemory⟩
  | _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, .cons _ _ _ _ _ _ _ _ _ following => by
      simpa only [terminal, currentMemory] using terminal_memory_exact following

/-- Every produced-memory advance is the identical stored-history advance
after forgetting its dependent memory payload. -/
def Advance.toHistoryAdvance :
    {source terminal : State} → {requests : List Request} →
    {history : ExecutedRelationalHistory Run source requests terminal} →
    {initial : Memory source} → {terminalMemory : Memory terminal} →
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory} →
    {cursor : MemoryCursor trace} → Advance cursor → Cursor.Advance cursor.toHistoryCursor
  | _, _, _, _, _, _, _, _, .here => .here
  | _, _, _, _, _, _, _, _, .next advance => .next advance.toHistoryAdvance

/-- View the identical stored-memory edge through the abstract runtime
authority of its underlying executed history. -/
def Advance.toRuntimeAdvance
    {source terminal : State} {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    {initial : Memory source} {terminalMemory : Memory terminal}
    {trace : ProducedRelationalMemoryHistory producer history initial terminalMemory}
    {cursor : MemoryCursor trace} (advance : Advance cursor) :
    ConstitutiveRuntimeAuthority.ExecutedAdvance
      (authority := authority history) cursor.toHistoryCursor.runtime :=
  advance.toHistoryAdvance.nextAdvance

@[simp] theorem Advance.toRuntimeAdvance_exact
    {source terminal : State} {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    {initial : Memory source} {terminalMemory : Memory terminal}
    {trace : ProducedRelationalMemoryHistory producer history initial terminalMemory}
    {cursor : MemoryCursor trace} (advance : Advance cursor) :
    advance.toRuntimeAdvance = advance.toHistoryAdvance.nextAdvance :=
  rfl

/-- Advancing the produced-memory cursor and then forgetting memory is the
same operation as advancing the corresponding stored-history cursor. -/
theorem Advance.nextCursor_toHistoryCursor
    {source terminal : State} {requests : List Request}
    {history : ExecutedRelationalHistory Run source requests terminal}
    {initial : Memory source} {terminalMemory : Memory terminal}
    {trace : ProducedRelationalMemoryHistory producer history initial
      terminalMemory}
    {cursor : MemoryCursor trace} (advance : Advance cursor) :
    advance.nextCursor.toHistoryCursor = advance.toHistoryAdvance.nextCursor := by
  induction advance with
  | here => rfl
  | next advance ih =>
      change Cursor.next advance.nextCursor.toHistoryCursor =
        Cursor.next advance.toHistoryAdvance.nextCursor
      exact congrArg Cursor.next ih

end MemoryCursor

end RelationalHistoryRuntime
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.StoredMemoryStep
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.toHistoryCursor
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.currentMemory
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.Advance
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.Advance.nextCursor
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.Advance.storedStep
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.advance?
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.terminal
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.terminal_no_advance
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.terminal_toHistoryCursor
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.terminal_memory_exact
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.Advance.toHistoryAdvance
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.Advance.toRuntimeAdvance
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.Advance.toRuntimeAdvance_exact
#print axioms ConstitutiveSearch.RelationalHistoryRuntime.MemoryCursor.Advance.nextCursor_toHistoryCursor
/- AXIOM_AUDIT_END -/
