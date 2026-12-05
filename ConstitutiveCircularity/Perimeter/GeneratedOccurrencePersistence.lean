import ConstitutiveCircularity.Foundation.FiniteOccurrencePersistence
import ConstitutiveCircularity.Perimeter.Deployment

/-!
# Generated occurrence persistence

This module specializes finite occurrence persistence to the histories
actually generated from a circular presentation. Each successor reuses the
generic exact append transport from the foundation.
-/

namespace StrongPerimetralTurning.GeneratedOccurrencePersistence

open StrongPerimetralTurning.OccurrencePersistence

/-- Iterate the actual free producer from the canonical perimeter. -/
def iteratedGeneratedHistory
    (P : CircularPresentation) : Nat → RootedGeneratedHistory P
  | 0 => perimeterDeployment P
  | n + 1 =>
      let previous := iteratedGeneratedHistory P n
      appendGenerated previous (generate previous.endpoint)

@[simp] theorem iteratedGeneratedHistory_zero
    (P : CircularPresentation) :
    iteratedGeneratedHistory P 0 = perimeterDeployment P :=
  rfl

@[simp] theorem iteratedGeneratedHistory_one
    (P : CircularPresentation) :
    iteratedGeneratedHistory P 1 = oneStepAfterPerimeter P :=
  rfl

def successorContinuationExactlyOne
    (P : CircularPresentation)
    (n : Nat) :
    History.ExactlyOne
      (History.extend History.root
        (generate (iteratedGeneratedHistory P n).endpoint).2) :=
  .single (generate (iteratedGeneratedHistory P n).endpoint).2

/--
The successor occurrence carrier is exactly the old carrier plus the newly
generated occurrence.
-/
def successorOccurrenceSplit
    (P : CircularPresentation)
    (n : Nat) :
    ExactTypeTransport
      (History.Occurrence (iteratedGeneratedHistory P n).history ⊕ Unit)
      (History.Occurrence (iteratedGeneratedHistory P (n + 1)).history) :=
  History.appendExactlyOneOccurrenceTransport
    (iteratedGeneratedHistory P n).history
    (successorContinuationExactlyOne P n)

@[simp] theorem successorOccurrenceSplit_old
    (P : CircularPresentation)
    (n : Nat)
    (occurrence : History.Occurrence (iteratedGeneratedHistory P n).history) :
    (successorOccurrenceSplit P n).forward (.inl occurrence) =
      History.Occurrence.earlier occurrence :=
  rfl

@[simp] theorem successorOccurrenceSplit_fresh
    (P : CircularPresentation)
    (n : Nat) :
    (successorOccurrenceSplit P n).forward (.inr ()) =
      History.Occurrence.last :=
  rfl

abbrev InitialFreeOccurrence (P : CircularPresentation) :=
  History.Occurrence (perimeterHistory P)

abbrev ExtendedFreeOccurrence (P : CircularPresentation) :=
  History.Occurrence (oneStepAfterPerimeter P).history

def freeOccurrenceSplit (P : CircularPresentation) :
    ExactTypeTransport (InitialFreeOccurrence P ⊕ Unit) (ExtendedFreeOccurrence P) :=
  successorOccurrenceSplit P 0

/-- The canonical one-step alignment is built directly from the exact
old/fresh split of the generated free history. -/

def canonicalOneStepAlignment (P : CircularPresentation) :
    ExactOneStepConstitutiveAlignment :=
  { Initial := InitialFreeOccurrence P
    Extended := ExtendedFreeOccurrence P
    extension := freeOccurrenceSplit P }


def iteratedOccurrenceSpoke
    (P : CircularPresentation) :
    (n : Nat) →
      ExactTypeTransport
        (IteratedCarrier (InitialFreeOccurrence P) n)
        (History.Occurrence (iteratedGeneratedHistory P n).history)
  | 0 => ExactTypeTransport.reflexive _
  | n + 1 =>
      (IteratedCarrier.oneStepTransport
        (InitialFreeOccurrence P) n).reverse
        |>.compose ((iteratedOccurrenceSpoke P n).sumUnit)
        |>.compose (successorOccurrenceSplit P n)

@[simp] theorem iteratedOccurrenceSpoke_zero_forward
    (P : CircularPresentation)
    (occurrence : InitialFreeOccurrence P) :
    (iteratedOccurrenceSpoke P 0).forward occurrence = occurrence :=
  rfl

@[simp] theorem iteratedOccurrenceSpoke_previous
    (P : CircularPresentation)
    (n : Nat)
    (identity :
      IteratedCarrier
        (InitialFreeOccurrence P) n) :
    (iteratedOccurrenceSpoke P (n + 1)).forward
        (IteratedCarrier.embedPrevious identity) =
      History.Occurrence.earlier
        ((iteratedOccurrenceSpoke P n).forward identity) :=
  rfl

@[simp] theorem iteratedOccurrenceSpoke_fresh
    (P : CircularPresentation)
    (n : Nat) :
    (iteratedOccurrenceSpoke P (n + 1)).forward
        (IteratedCarrier.freshAtStep n) =
      History.Occurrence.last :=
  rfl

/-- The real free occurrence carrier at one finite circular depth. -/
def iteratedAlignment
    (P : CircularPresentation)
    (n : Nat) :
    FiniteConstitutiveAlignment
      (InitialFreeOccurrence P) n :=
  { Carrier := History.Occurrence (iteratedGeneratedHistory P n).history
    carrierSpoke := iteratedOccurrenceSpoke P n }

/-- The finite construction at depth one is the established canonical split. -/
theorem iteratedAlignment_one_forward
    (P : CircularPresentation)
    (identity :
      InitialFreeOccurrence P ⊕ Unit) :
    (iteratedAlignment P 1).carrierSpoke.forward identity =
      (freeOccurrenceSplit P).forward identity :=
  by
    cases identity with
    | inl occurrence => rfl
    | inr witness => cases witness; rfl

/-- The depth-one finite spoke also agrees backwards with the one-step split. -/
theorem iteratedAlignment_one_backward
    (P : CircularPresentation)
    (occurrence : ExtendedFreeOccurrence P) :
    (iteratedAlignment P 1).carrierSpoke.backward occurrence =
      (freeOccurrenceSplit P).backward occurrence :=
  ExactTypeTransport.backward_eq_of_forward_eq
    (iteratedAlignment P 1).carrierSpoke
    (freeOccurrenceSplit P)
    (iteratedAlignment_one_forward P)
    occurrence

end StrongPerimetralTurning.GeneratedOccurrencePersistence

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedGeneratedHistory
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedGeneratedHistory_zero
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedGeneratedHistory_one
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.successorContinuationExactlyOne
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.successorOccurrenceSplit
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.successorOccurrenceSplit_old
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.successorOccurrenceSplit_fresh
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.InitialFreeOccurrence
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.ExtendedFreeOccurrence
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.freeOccurrenceSplit
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.canonicalOneStepAlignment
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedOccurrenceSpoke
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedOccurrenceSpoke_zero_forward
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedOccurrenceSpoke_previous
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedOccurrenceSpoke_fresh
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedAlignment
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedAlignment_one_forward
#print axioms StrongPerimetralTurning.GeneratedOccurrencePersistence.iteratedAlignment_one_backward
/- AXIOM_AUDIT_END -/
