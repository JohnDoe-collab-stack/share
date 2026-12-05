import ConstitutiveCircularity.Continuation.FiniteMemoryPresentation
import ConstitutiveCircularity.Continuation.ProducedFiniteFutureSeparation

/-!
# Finite exact obstruction to an indefinitely unresolved execution

This module turns a representation obstruction into an executable discovery
bound.  A search advances through the `next` of its own independently fixed
execution contract.  Each reached search state is then projected to a source
of a second, observational contract.  If failure up to a given bound produces
finite outcome receipts distinguishing every two observed positions, those
receipts reconstruct separators.  Exactness then injects the reached finite
segment into memory, so an exact finite memory cannot contain more unresolved
positions than its complete enumeration.

The two contracts are deliberately distinct.  Search execution produces the
cursor sequence and its admission proofs; exact realization constrains only
the observations selected from those produced cursors.  This prevents a
bounded observational horizon from being mistaken for the execution fuel of
the search itself.

The terminal theorem returns the discovery produced by the bounded execution.
It stores neither a separator nor an injection nor the contradiction: all
three are derived from the retained produced receipts.  It does not assume an
infinite trace, use a classical negation-to-existence conversion, or receive
the discovery independently of the executed scan.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace ContinuationSignatures

universe uSearch uObserved vSearch vObserved w

variable {SearchState SearchInput : Type uSearch}
  {SearchEvent SearchObservation : Type vSearch}
  {ObservedSource ObservedInput : Type uObserved}
  {ObservedEvent ObservedObservation : Type vObserved}
  {Discovery : Type w}

/-- Search state reached after a finite number of executions of one retained
search request. -/
def executedSearchAfter
    (search : FutureContract SearchState SearchInput SearchEvent SearchObservation)
    (request : SearchInput) (initial : SearchState) : Nat → SearchState
  | 0 => initial
  | depth + 1 =>
      search.next (executedSearchAfter search request initial depth) request

/-- Execute inspection at the current source and, only after a negative
result, consume one contract transition.  Fuel `n` inspects exactly `n + 1`
reached sources. -/
def discoverThrough
    (search : FutureContract SearchState SearchInput SearchEvent SearchObservation)
    (request : SearchInput)
    (inspect : SearchState → Option Discovery) :
    Nat → SearchState → Option Discovery
  | 0, state => inspect state
  | fuel + 1, state =>
      match inspect state with
      | some discovery => some discovery
      | none => discoverThrough search request inspect fuel
          (search.next state request)

theorem executedSearchAfter_next
    (search : FutureContract SearchState SearchInput SearchEvent SearchObservation)
    (request : SearchInput) (initial : SearchState) (depth : Nat) :
    executedSearchAfter search request
        (search.next initial request) depth =
      executedSearchAfter search request initial (depth + 1) := by
  induction depth with
  | zero => rfl
  | succ prior inductionHypothesis =>
      change search.next
          (executedSearchAfter search request
            (search.next initial request) prior) request =
        search.next
          (executedSearchAfter search request initial (prior + 1)) request
      exact congrArg (fun state => search.next state request)
        inductionHypothesis

/-- A failed bounded discovery is positive evidence that every inspected
source in that exact execution returned `none`. -/
theorem discoverThrough_none_at
    (search : FutureContract SearchState SearchInput SearchEvent SearchObservation)
    (request : SearchInput)
    (inspect : SearchState → Option Discovery) :
    ∀ (fuel : Nat) (initial : SearchState),
      discoverThrough search request inspect fuel initial = none →
      ∀ index, index < fuel + 1 →
        inspect (executedSearchAfter search request initial index) = none
  | 0, initial, absent, index, within => by
      have indexZero : index = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ within)
      cases indexZero
      exact absent
  | fuel + 1, initial, absent, index, within => by
      unfold discoverThrough at absent
      cases current : inspect initial with
      | some discovery =>
          rw [current] at absent
          contradiction
      | none =>
          rw [current] at absent
          cases index with
          | zero => exact current
          | succ prior =>
              have priorWithin : prior < fuel + 1 :=
                Nat.lt_of_succ_lt_succ within
              have tailAbsent := discoverThrough_none_at search request inspect
                fuel (search.next initial request) absent prior priorWithin
              rw [executedSearchAfter_next] at tailAbsent
              exact tailAbsent

/-- Data sufficient to convert a finite exact-memory obstruction into an
executed discovery.  A failed run must produce one terminal finite transversal
containing all its reached outcome receipts.  That terminal stores neither
separators nor memory injections nor the obstruction. -/
structure FiniteUnresolvedObstruction
    (search : FutureContract SearchState SearchInput SearchEvent SearchObservation)
    (observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation)
    (Discovery : Type w) where
  Memory : Type uObserved
  finite : FiniteMemoryPresentation Memory
  realization : ExactRealization observed Memory
  request : SearchInput
  initial : SearchState
  observedSource : SearchState → ObservedSource
  inspect : SearchState → Option Discovery
  admitted : ∀ index, index < finite.values.length →
    search.Allow
      (executedSearchAfter search request initial index) request
  transversalOfUnresolved :
    (∀ index, index < finite.values.length + 1 →
      inspect (executedSearchAfter search request initial index) = none) →
    ProducedFiniteFutureTransversal observed (finite.values.length + 1)
      (fun index => observedSource
        (executedSearchAfter search request initial index))

namespace FiniteUnresolvedObstruction

/-- Separators are derived uniformly from the receipts retained by the failed
executed scan. -/
def separatorOfUnresolved
    {search : FutureContract SearchState SearchInput SearchEvent SearchObservation}
    {observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    (obstruction : FiniteUnresolvedObstruction search observed Discovery)
    {left right : Nat}
    (allUnresolved : ∀ index,
      index < obstruction.finite.values.length + 1 →
      obstruction.inspect
        (executedSearchAfter search obstruction.request
          obstruction.initial index) = none)
    (leftWithin : left < obstruction.finite.values.length + 1)
    (rightWithin : right < obstruction.finite.values.length + 1)
    (different : left ≠ right) :
    FutureSeparator observed
      (obstruction.observedSource
        (executedSearchAfter search obstruction.request
          obstruction.initial left))
      (obstruction.observedSource
        (executedSearchAfter search obstruction.request
          obstruction.initial right)) :=
  (obstruction.transversalOfUnresolved allUnresolved).futureSeparator
    leftWithin rightWithin different

def fuel
    {search : FutureContract SearchState SearchInput SearchEvent SearchObservation}
    {observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    (obstruction : FiniteUnresolvedObstruction search observed Discovery) : Nat :=
  obstruction.finite.values.length

def run
    {search : FutureContract SearchState SearchInput SearchEvent SearchObservation}
    {observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    (obstruction : FiniteUnresolvedObstruction search observed Discovery) :
    Option Discovery :=
  discoverThrough search obstruction.request obstruction.inspect
    obstruction.fuel obstruction.initial

/-- The exact unresolved cut consumed by the finite-memory argument is
impossible.  No larger family of cuts is required: the presentation itself
fixes the unique bound `|Memory| + 1`. -/
theorem unresolved_impossible
    {search : FutureContract SearchState SearchInput SearchEvent SearchObservation}
    {observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    (obstruction : FiniteUnresolvedObstruction search observed Discovery)
    (allUnresolved : ∀ index, index < obstruction.fuel + 1 →
      obstruction.inspect
        (executedSearchAfter search obstruction.request
          obstruction.initial index) = none) :
    False := by
  have impossible :=
    obstruction.finite.no_injective_below_successor
      (fun index => obstruction.realization.project
        (obstruction.observedSource
          (executedSearchAfter search obstruction.request
            obstruction.initial index)))
      (fun {left right} leftWithin rightWithin sameMemory =>
        ProducedFiniteFutureTransversal.exactMemory_injectiveBelow
          (obstruction.transversalOfUnresolved allUnresolved)
          obstruction.realization leftWithin rightWithin sameMemory)
  exact impossible

/-- The terminal producer is strong enough to rule out a failed run at the
exact computed fuel. -/
theorem run_ne_none
    {search : FutureContract SearchState SearchInput SearchEvent SearchObservation}
    {observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    (obstruction : FiniteUnresolvedObstruction search observed Discovery) :
    obstruction.run ≠ none := by
  intro absent
  exact obstruction.unresolved_impossible
    (discoverThrough_none_at search obstruction.request obstruction.inspect
      obstruction.fuel obstruction.initial absent)

/-- A discovery tied to the bounded run which produced it, together with the
admission proofs for every transition consumed by that run's declared fuel. -/
structure ExecutedDiscovery
    {search : FutureContract SearchState SearchInput SearchEvent SearchObservation}
    {observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    (obstruction : FiniteUnresolvedObstruction search observed Discovery) where
  discovery : Discovery
  runExact : obstruction.run = some discovery
  admittedPrefix : ∀ index, index < obstruction.fuel →
    search.Allow
      (executedSearchAfter search obstruction.request obstruction.initial index)
      obstruction.request

/-- The finite obstruction computes a discovery.  The returned equality ties
the witness to the output of the bounded execution; it is not a bare existence
claim. -/
def producedDiscovery
    {search : FutureContract SearchState SearchInput SearchEvent SearchObservation}
    {observed : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    (obstruction : FiniteUnresolvedObstruction search observed Discovery) :
    ExecutedDiscovery obstruction := by
  cases found : obstruction.run with
  | some discovery => exact ⟨discovery, found, obstruction.admitted⟩
  | none =>
      have allUnresolved :
          ∀ index, index < obstruction.fuel + 1 →
            obstruction.inspect
              (executedSearchAfter search obstruction.request
                obstruction.initial index) = none :=
        discoverThrough_none_at search obstruction.request obstruction.inspect
          obstruction.fuel obstruction.initial found
      exact False.elim (obstruction.unresolved_impossible allUnresolved)

end FiniteUnresolvedObstruction

end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.executedSearchAfter
#print axioms ConstitutiveSearch.ContinuationSignatures.discoverThrough
#print axioms ConstitutiveSearch.ContinuationSignatures.executedSearchAfter_next
#print axioms ConstitutiveSearch.ContinuationSignatures.discoverThrough_none_at
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction.separatorOfUnresolved
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction.fuel
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction.run
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction.unresolved_impossible
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction.run_ne_none
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction.ExecutedDiscovery
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteUnresolvedObstruction.producedDiscovery
/- AXIOM_AUDIT_END -/
