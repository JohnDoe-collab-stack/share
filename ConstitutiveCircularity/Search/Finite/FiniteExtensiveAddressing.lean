import ConstitutiveCircularity.Foundation.ConstructivePrelude
import ConstitutiveCircularity.Foundation.FinitePresentation

/-!
# Finite extensive addressing

A finite carrier is presented positively by a complete duplicate-free
frontier.  Its canonical first-occurrence addresses give the exact minimum
number of slots required to keep all constituted identities separately
recoverable.
-/

namespace ConstitutiveSearch
namespace Extensive

/-- A finite carrier whose enumeration is complete and duplicate-free. -/
structure FiniteCarrier where
  Identity : Type
  decEq : DecidableEq Identity
  frontier : List Identity
  complete : (identity : Identity) → identity ∈ frontier
  nodup : frontier.Nodup

namespace FiniteCarrier

/-- Width is read from the complete duplicate-free frontier. -/
def width (carrier : FiniteCarrier) : Nat :=
  carrier.frontier.length

end FiniteCarrier

/--
The first index of a value is computed from the list itself.  The empty-list
case is a total default; completeness below proves that this default is never
used for a carrier identity.
-/
def firstIndexOf
    {α : Type} [DecidableEq α]
    (target : α) : List α → Nat
  | [] => 0
  | head :: tail =>
      if target = head then 0 else firstIndexOf target tail + 1

/-- A computed first index is in range whenever the value occurs. -/
theorem firstIndexOf_lt_of_mem
    {α : Type} [DecidableEq α]
    (target : α) :
    ∀ {values : List α}, target ∈ values →
      firstIndexOf target values < values.length
  | head :: tail, member => by
      unfold firstIndexOf
      split
      · exact Nat.zero_lt_succ tail.length
      · next different =>
          have tailMember : target ∈ tail := by
            rcases Constructive.list_mem_cons_cases member with same | prior
            · exact False.elim (different same)
            · exact prior
          exact Nat.succ_lt_succ
            (firstIndexOf_lt_of_mem target tailMember)

/-- Equal computed positions of two members force equality of the members. -/
theorem firstIndexOf_injective_on_members
    {α : Type} [DecidableEq α] :
    ∀ {values : List α} {left right : α},
      left ∈ values →
      right ∈ values →
      firstIndexOf left values = firstIndexOf right values →
      left = right
  | [], _, _, leftMember, _, _ => by
      cases leftMember
  | head :: tail, left, right, leftMember, rightMember, sameIndex => by
      by_cases leftHead : left = head
      · by_cases rightHead : right = head
        · exact Eq.trans leftHead rightHead.symm
        · rw [firstIndexOf, if_pos leftHead, firstIndexOf, if_neg rightHead]
            at sameIndex
          exact False.elim (Nat.noConfusion sameIndex)
      · by_cases rightHead : right = head
        · rw [firstIndexOf, if_neg leftHead, firstIndexOf, if_pos rightHead]
            at sameIndex
          exact False.elim (Nat.noConfusion sameIndex)
        · have leftTail : left ∈ tail := by
            rcases Constructive.list_mem_cons_cases leftMember with same | prior
            · exact False.elim (leftHead same)
            · exact prior
          have rightTail : right ∈ tail := by
            rcases Constructive.list_mem_cons_cases rightMember with same | prior
            · exact False.elim (rightHead same)
            · exact prior
          rw [firstIndexOf, if_neg leftHead, firstIndexOf, if_neg rightHead]
            at sameIndex
          exact firstIndexOf_injective_on_members
            leftTail rightTail (Nat.succ.inj sameIndex)

/-- An address space that keeps all carrier identities separately recoverable. -/
structure SeparateAddressingAt
    (carrier : FiniteCarrier)
    (slotCount : Nat) where
  address : carrier.Identity → Fin slotCount
  injective : Function.Injective address

/-- A width bound constructively produces a separate addressing. -/
def separateAddressingOfWidthLe
    (carrier : FiniteCarrier)
    (slotCount : Nat)
    (bound : carrier.frontier.length ≤ slotCount) :
    SeparateAddressingAt carrier slotCount where
  address identity :=
    letI : DecidableEq carrier.Identity := carrier.decEq
    ⟨firstIndexOf identity carrier.frontier,
      Nat.lt_of_lt_of_le
        (firstIndexOf_lt_of_mem identity (carrier.complete identity))
        bound⟩
  injective := by
    letI : DecidableEq carrier.Identity := carrier.decEq
    intro left right sameAddress
    have indexValues :
        firstIndexOf left carrier.frontier =
          firstIndexOf right carrier.frontier :=
      congrArg (fun index : Fin slotCount => index.val) sameAddress
    exact firstIndexOf_injective_on_members
      (carrier.complete left)
      (carrier.complete right)
      indexValues

/-- Any separate addressing needs at least the complete frontier width. -/
theorem widthLeOfSeparateAddressing
    {carrier : FiniteCarrier}
    {slotCount : Nat}
    (addressing : SeparateAddressingAt carrier slotCount) :
    carrier.frontier.length ≤ slotCount := by
  letI : DecidableEq carrier.Identity := carrier.decEq
  let addressed := carrier.frontier.map (fun identity => (addressing.address identity).val)
  have addressedNodup : addressed.Nodup :=
    Constructive.list_nodup_map
      (fun identity => (addressing.address identity).val)
      (fun {_left _right} same => addressing.injective (Fin.ext same))
      carrier.nodup
  have contained : addressed ⊆ FinitePresentation.naturalsBelow slotCount := by
    intro value member
    rcases Constructive.list_mem_map_preimage
      (fun identity => (addressing.address identity).val) member with
      ⟨identity, _identityMember, valueExact⟩
    rw [← valueExact]
    exact FinitePresentation.naturalsBelow_complete _ (addressing.address identity).isLt
  have bound :=
    FinitePresentation.nodup_length_le_of_subset addressedNodup contained
  rw [FinitePresentation.naturalsBelow_length slotCount] at bound
  rw [Constructive.list_length_map
    (fun identity => (addressing.address identity).val) carrier.frontier] at bound
  exact bound

/-- Exact constructive characterization of finite separate addressing. -/
theorem separateAddressing_iff_widthLe
    (carrier : FiniteCarrier)
    (slotCount : Nat) :
    Nonempty (SeparateAddressingAt carrier slotCount) ↔
      carrier.frontier.length ≤ slotCount :=
  ⟨fun witness =>
      match witness with
      | ⟨addressing⟩ => widthLeOfSeparateAddressing addressing,
    fun bound => ⟨separateAddressingOfWidthLe carrier slotCount bound⟩⟩

/-- Exact minimum capacity with both a witness and its universal lower bound. -/
structure ExactMinimumAddressingCapacity
    (carrier : FiniteCarrier)
    (minimum : Nat) where
  attained : SeparateAddressingAt carrier minimum
  minimal :
    (slotCount : Nat) →
      SeparateAddressingAt carrier slotCount → minimum ≤ slotCount

/-- Every finite carrier is exactly separately addressable at its own width. -/
def exactMinimumAddressingCapacity
    (carrier : FiniteCarrier) :
    ExactMinimumAddressingCapacity carrier carrier.frontier.length :=
  { attained :=
      separateAddressingOfWidthLe carrier carrier.frontier.length
        (Nat.le_refl _)
    minimal := fun _slotCount addressing =>
      widthLeOfSeparateAddressing addressing }

end Extensive
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.Extensive.FiniteCarrier
#print axioms ConstitutiveSearch.Extensive.FiniteCarrier.width
#print axioms ConstitutiveSearch.Extensive.firstIndexOf
#print axioms ConstitutiveSearch.Extensive.firstIndexOf_lt_of_mem
#print axioms ConstitutiveSearch.Extensive.firstIndexOf_injective_on_members
#print axioms ConstitutiveSearch.Extensive.SeparateAddressingAt
#print axioms ConstitutiveSearch.Extensive.separateAddressingOfWidthLe
#print axioms ConstitutiveSearch.Extensive.widthLeOfSeparateAddressing
#print axioms ConstitutiveSearch.Extensive.separateAddressing_iff_widthLe
#print axioms ConstitutiveSearch.Extensive.ExactMinimumAddressingCapacity
#print axioms ConstitutiveSearch.Extensive.exactMinimumAddressingCapacity
/- AXIOM_AUDIT_END -/
