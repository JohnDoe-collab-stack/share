import ConstitutiveCircularity.Foundation.ExactTypeTransport

/-!
# Constitutive runtime authority

This module isolates the proof-relevant runtime protocol shared by Strong
histories and finite executed relational histories.  A state retains its
history and a positive witness that the history was reached.  An advance is
indexed by that exact state; its successor and its old/fresh occurrence split
are projections of the same stored advance.
-/

namespace ConstitutiveSearch
namespace ConstitutiveRuntimeAuthority

universe uNode uFormation uHistory uOccurrence uReached uAdvance

set_option linter.checkUnivs false
/--
The minimal authority consumed by a constitutive runtime.  `Formation` keeps
the executed witness between its dependent source and target.  Instances are
responsible for constructing `Advance`; the common layer never chooses a
successor.
-/
structure Authority where
  Node : Type uNode
  Formation : Node → Node → Type uFormation
  History : Type uHistory
  Occurrence : History → Type uOccurrence
  located : {history : History} → Occurrence history →
    (source : Node) × (target : Node) × Formation source target
  Reached : History → Type uReached
  Advance : (history : History) → Reached history → Type uAdvance
  nextHistory : {history : History} → (reached : Reached history) →
    Advance history reached → History
  nextReached : {history : History} → (reached : Reached history) →
    (advance : Advance history reached) →
      Reached (nextHistory reached advance)
  occurrenceSplit : {history : History} → (reached : Reached history) →
    (advance : Advance history reached) →
      ExactTypeTransport (Occurrence history ⊕ Unit)
        (Occurrence (nextHistory reached advance))
  oldLocated : {history : History} → (reached : Reached history) →
    (advance : Advance history reached) → (old : Occurrence history) →
      located ((occurrenceSplit reached advance).forward (.inl old)) =
        located old
set_option linter.checkUnivs true

/-- One actually reached history. -/
structure RuntimeState (authority : Authority) where
  history : authority.History
  reached : authority.Reached history

/-- The exact advance type available from one reached state. -/
abbrev ExecutedAdvance (authority : Authority)
    (source : RuntimeState authority) : Type uAdvance :=
  authority.Advance source.history source.reached

namespace ExecutedAdvance

variable {authority : Authority} {source : RuntimeState authority}

/-- The successor is projected from the same stored advance. -/
def next (advance : ExecutedAdvance authority source) :
    RuntimeState authority where
  history := authority.nextHistory source.reached advance
  reached := authority.nextReached source.reached advance

/-- Exact old-plus-fresh decomposition supplied by the instance authority. -/
def occurrenceSplit (advance : ExecutedAdvance authority source) :
    ExactTypeTransport
      (authority.Occurrence source.history ⊕ Unit)
      (authority.Occurrence advance.next.history) :=
  authority.occurrenceSplit source.reached advance

/-- Embed an old occurrence in the successor history. -/
def oldOccurrence (advance : ExecutedAdvance authority source)
    (occurrence : authority.Occurrence source.history) :
    authority.Occurrence advance.next.history :=
  advance.occurrenceSplit.forward (.inl occurrence)

/-- The unique occurrence introduced by this advance. -/
def freshOccurrence (advance : ExecutedAdvance authority source) :
    authority.Occurrence advance.next.history :=
  advance.occurrenceSplit.forward (.inr ())

theorem oldOccurrence_injective
    (advance : ExecutedAdvance authority source) :
    Function.Injective advance.oldOccurrence := by
  intro left right same
  have sameSum :
      (Sum.inl left : authority.Occurrence source.history ⊕ Unit) =
        Sum.inl right := by
    calc
      Sum.inl left =
          advance.occurrenceSplit.backward
            (advance.occurrenceSplit.forward (Sum.inl left)) :=
        (advance.occurrenceSplit.forwardBackward _).symm
      _ = advance.occurrenceSplit.backward
            (advance.occurrenceSplit.forward (Sum.inl right)) :=
        congrArg advance.occurrenceSplit.backward same
      _ = Sum.inl right := advance.occurrenceSplit.forwardBackward _
  exact Sum.inl.inj sameSum

theorem oldLocated (advance : ExecutedAdvance authority source)
    (old : authority.Occurrence source.history) :
    authority.located (advance.oldOccurrence old) = authority.located old :=
  authority.oldLocated source.reached advance old

theorem old_fresh_disjoint
    (advance : ExecutedAdvance authority source)
    (old : authority.Occurrence source.history) :
    advance.oldOccurrence old ≠ advance.freshOccurrence := by
  intro same
  have sameSum :
      (Sum.inl old : authority.Occurrence source.history ⊕ Unit) =
        Sum.inr () := by
    calc
      Sum.inl old =
          advance.occurrenceSplit.backward (advance.oldOccurrence old) :=
        (advance.occurrenceSplit.forwardBackward _).symm
      _ = advance.occurrenceSplit.backward advance.freshOccurrence :=
        congrArg advance.occurrenceSplit.backward same
      _ = Sum.inr () := advance.occurrenceSplit.forwardBackward _
  cases sameSum

/-- Classify every successor occurrence as retained or fresh. -/
def classifyOccurrence (advance : ExecutedAdvance authority source)
    (occurrence : authority.Occurrence advance.next.history) :
    authority.Occurrence source.history ⊕ Unit :=
  advance.occurrenceSplit.backward occurrence

theorem classify_old (advance : ExecutedAdvance authority source)
    (occurrence : authority.Occurrence source.history) :
    advance.classifyOccurrence (advance.oldOccurrence occurrence) =
      .inl occurrence :=
  advance.occurrenceSplit.forwardBackward _

theorem classify_fresh (advance : ExecutedAdvance authority source) :
    advance.classifyOccurrence advance.freshOccurrence = .inr () :=
  advance.occurrenceSplit.forwardBackward _

end ExecutedAdvance

/-- An authority with a positively supplied advance at every reached state. -/
structure TotalProducer (authority : Authority) where
  execute : (source : RuntimeState authority) → ExecutedAdvance authority source

end ConstitutiveRuntimeAuthority
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.Authority
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.RuntimeState
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.next
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.occurrenceSplit
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.oldOccurrence
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.freshOccurrence
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.oldOccurrence_injective
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.oldLocated
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.old_fresh_disjoint
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.classifyOccurrence
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.classify_old
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.ExecutedAdvance.classify_fresh
#print axioms ConstitutiveSearch.ConstitutiveRuntimeAuthority.TotalProducer
/- AXIOM_AUDIT_END -/
