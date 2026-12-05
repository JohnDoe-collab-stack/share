import ConstitutiveCircularity.Continuation.RepresentationNecessity

/-!
# Produced finite future separation

Positive receipts retain the two outcomes produced by one fixed contract on a
finite request list.  Separators are reconstructed from those receipts rather
than stored as additional terminal fields.  A finite transversal retains one
such receipt for every pair of distinct indices in an exact bounded segment.

This module is independent of finite-memory presentations and of the reason a
concrete execution produced the segment.  Cardinal obstructions and bounded
search arguments consume its results downstream.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace ContinuationSignatures

universe u v

variable {ObservedSource ObservedInput : Type u}
  {ObservedEvent ObservedObservation : Type v}

/-- Positive terminal receipt for one finite separating experiment.  The
receipt stores the request list and the two outcomes actually produced by the
same fixed contract.  It does not store a `FutureSeparator`; that object is
reconstructed below from the receipt equalities and the witnessed outcome
difference. -/
structure ProducedFutureSeparationReceipt
    (contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation)
    (left right : ObservedSource) : Type (max u v) where
  requests : List ObservedInput
  leftOutcome : Outcome ObservedEvent ObservedObservation
  rightOutcome : Outcome ObservedEvent ObservedObservation
  leftProduced : contract.outcome left requests = leftOutcome
  rightProduced : contract.outcome right requests = rightOutcome
  outcomesDifferent : leftOutcome ≠ rightOutcome

namespace ProducedFutureSeparationReceipt

/-- Reconstruct the finite separator from the two retained outcome receipts. -/
def futureSeparator
    {contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    {left right : ObservedSource}
    (receipt : ProducedFutureSeparationReceipt contract left right) :
    FutureSeparator contract left right where
  requests := receipt.requests
  different := by
    intro same
    apply receipt.outcomesDifferent
    exact receipt.leftProduced.symm.trans
      (same.trans receipt.rightProduced)

theorem exactRepresentationNecessity
    {contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    {left right : ObservedSource}
    (receipt : ProducedFutureSeparationReceipt contract left right) :
    ExactRepresentationNecessity contract left right :=
  ExactRepresentationNecessity.ofFutureSeparator receipt.futureSeparator

/-- Reverse one produced experiment without changing its request list.  The
two retained outcomes and their production equalities are exchanged; no new
separator is assumed. -/
def reverse
    {contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    {left right : ObservedSource}
    (receipt : ProducedFutureSeparationReceipt contract left right) :
    ProducedFutureSeparationReceipt contract right left where
  requests := receipt.requests
  leftOutcome := receipt.rightOutcome
  rightOutcome := receipt.leftOutcome
  leftProduced := receipt.rightProduced
  rightProduced := receipt.leftProduced
  outcomesDifferent := fun same => receipt.outcomesDifferent same.symm

/-- Canonical receipt view of an already constructed separator.  This helper
is reserved for conditional adapters; a concrete constitutive instance should
instead retain the outcomes produced by its execution. -/
def ofFutureSeparator
    {contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    {left right : ObservedSource}
    (separator : FutureSeparator contract left right) :
    ProducedFutureSeparationReceipt contract left right where
  requests := separator.requests
  leftOutcome := contract.outcome left separator.requests
  rightOutcome := contract.outcome right separator.requests
  leftProduced := rfl
  rightProduced := rfl
  outcomesDifferent := separator.different

end ProducedFutureSeparationReceipt

/-- Terminal finite transversal produced on one exact reached segment.  It
retains a concrete outcome receipt for every pair of distinct indices in the
segment.  Separators and memory injectivity are eliminations of this terminal;
they are not fields of it. -/
structure ProducedFiniteFutureTransversal
    (contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation)
    (bound : Nat)
    (source : Nat → ObservedSource) : Type (max u v) where
  receipt : ∀ {left right : Nat},
    left < bound → right < bound → left ≠ right →
      ProducedFutureSeparationReceipt contract (source left) (source right)

namespace ProducedFiniteFutureTransversal

def futureSeparator
    {contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    {bound : Nat} {source : Nat → ObservedSource}
    (result : ProducedFiniteFutureTransversal contract bound source)
    {left right : Nat}
    (leftWithin : left < bound)
    (rightWithin : right < bound)
    (different : left ≠ right) :
    FutureSeparator contract (source left) (source right) :=
  (result.receipt leftWithin rightWithin different).futureSeparator

theorem exactMemory_injectiveBelow
    {contract : FutureContract ObservedSource ObservedInput
      ObservedEvent ObservedObservation}
    {bound : Nat} {source : Nat → ObservedSource}
    (result : ProducedFiniteFutureTransversal contract bound source)
    {Memory : Type u}
    (realization : ExactRealization contract Memory)
    {left right : Nat}
    (leftWithin : left < bound)
    (rightWithin : right < bound)
    (sameMemory : realization.project (source left) =
      realization.project (source right)) :
    left = right := by
  by_cases sameIndex : left = right
  · exact sameIndex
  · exact False.elim
      ((ProducedFutureSeparationReceipt.exactRepresentationNecessity
        (result.receipt leftWithin rightWithin sameIndex)
        Memory realization) sameMemory)

end ProducedFiniteFutureTransversal

end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFutureSeparationReceipt
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFutureSeparationReceipt.futureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFutureSeparationReceipt.exactRepresentationNecessity
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFutureSeparationReceipt.reverse
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFutureSeparationReceipt.ofFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFiniteFutureTransversal
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFiniteFutureTransversal.futureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedFiniteFutureTransversal.exactMemory_injectiveBelow
/- AXIOM_AUDIT_END -/
