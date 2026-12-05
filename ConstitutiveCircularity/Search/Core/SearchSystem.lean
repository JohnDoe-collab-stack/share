set_option linter.checkUnivs false

/-!
# Search semantics with explicit acceptance

This module separates structurally legal continuations from the predicate
that accepts some of them.  It assumes neither decidability nor viability.
-/

namespace ConstitutiveSearch

universe uState uContinuation

structure SearchSystem where
  State : Type uState
  Continuation : State → Type uContinuation
  Accept : (state : State) → Continuation state → Prop

namespace SearchSystem

def Viable (system : SearchSystem) (state : system.State) : Prop :=
  ∃ continuation : system.Continuation state,
    system.Accept state continuation

def AcceptedContinuation (system : SearchSystem)
    (state : system.State) : Type uContinuation :=
  { continuation : system.Continuation state //
      system.Accept state continuation }

theorem viable_iff_nonempty_accepted (system : SearchSystem)
    (state : system.State) :
    system.Viable state ↔ Nonempty (system.AcceptedContinuation state) := by
  constructor
  · intro viable
    rcases viable with ⟨continuation, accepted⟩
    exact ⟨⟨continuation, accepted⟩⟩
  · intro inhabited
    cases inhabited with
    | intro accepted => exact ⟨accepted.1, accepted.2⟩

end SearchSystem
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.SearchSystem
#print axioms ConstitutiveSearch.SearchSystem.Viable
#print axioms ConstitutiveSearch.SearchSystem.AcceptedContinuation
#print axioms ConstitutiveSearch.SearchSystem.viable_iff_nonempty_accepted
/- AXIOM_AUDIT_END -/
