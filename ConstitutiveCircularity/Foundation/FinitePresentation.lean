import ConstitutiveCircularity.Foundation.ConstructivePrelude

/-!
# Constructive finite presentations

This module contains the positive finite enumeration operations shared by
finite carriers and finite memories.  General structural laws for lists remain
in `Foundation.ConstructivePrelude`; this module adds only removal, finite
subset bounds, and the canonical enumeration of natural indices below a bound.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch
namespace FinitePresentation

universe u

/-- Remove the first occurrence of a value using constructive decidable
equality. -/
def removeFirst
    {alpha : Type u}
    [DecidableEq alpha]
    (target : alpha) :
    List alpha → List alpha
  | [] => []
  | head :: tail =>
      if target = head then tail else head :: removeFirst target tail

/-- Every retained occurrence came from the source list. -/
theorem removeFirst_member_original
    {alpha : Type u}
    [DecidableEq alpha]
    (target value : alpha) :
    ∀ {values : List alpha},
      value ∈ removeFirst target values →
      value ∈ values
  | _ :: _, member => by
      unfold removeFirst at member
      split at member
      · exact .tail _ member
      · cases member with
        | head => exact .head _
        | tail _ prior =>
            exact .tail _
              (removeFirst_member_original target value prior)

/-- Removing another value preserves membership. -/
theorem removeFirst_preserves_other
    {alpha : Type u}
    [DecidableEq alpha]
    (target value : alpha)
    (different : value ≠ target) :
    ∀ {values : List alpha},
      value ∈ values →
      value ∈ removeFirst target values
  | _ :: _, .head _ => by
      unfold removeFirst
      split
      next same => exact False.elim (different same.symm)
      next _ => exact .head _
  | head :: _, .tail _ prior => by
      unfold removeFirst
      split
      next same =>
        cases same
        exact prior
      next _ =>
        exact .tail _
          (removeFirst_preserves_other target value different prior)

/-- Removing a value known to occur decreases length by exactly one. -/
theorem removeFirst_length_of_mem
    {alpha : Type u}
    [DecidableEq alpha]
    (target : alpha) :
    ∀ {values : List alpha},
      target ∈ values →
      (removeFirst target values).length + 1 = values.length
  | _ :: _, .head _ => by
      unfold removeFirst
      split
      · rfl
      · contradiction
  | head :: tail, .tail _ prior => by
      unfold removeFirst
      split
      · rfl
      · change
          (removeFirst target tail).length + 1 + 1 =
            tail.length + 1
        exact congrArg
          (fun length => length + 1)
          (removeFirst_length_of_mem target prior)

/-- Removing from a duplicate-free list preserves duplicate-freeness. -/
theorem removeFirst_nodup
    {alpha : Type u}
    [DecidableEq alpha]
    (target : alpha) :
    ∀ {values : List alpha},
      values.Nodup →
      (removeFirst target values).Nodup
  | [], .nil => .nil
  | head :: tail, .cons headFresh tailNodup => by
      unfold removeFirst
      split
      · exact tailNodup
      · exact .cons
          (fun value member =>
            headFresh value
              (removeFirst_member_original target value member))
          (removeFirst_nodup target tailNodup)

/-- Removing the first occurrence of a value from a duplicate-free list leaves
no occurrence of that value. -/
theorem removeFirst_excludes_target
    {alpha : Type u}
    [DecidableEq alpha]
    (target : alpha) :
    ∀ {values : List alpha},
      values.Nodup →
      target ∉ removeFirst target values
  | [], .nil, member => nomatch member
  | head :: tail, .cons headFresh tailNodup, member => by
      unfold removeFirst at member
      split at member
      next same =>
        cases same
        exact headFresh target member rfl
      next different =>
        cases member with
        | head => exact different rfl
        | tail _ prior =>
            exact removeFirst_excludes_target target tailNodup prior

/-- Constructive duplicate-free subset bound for arbitrary decidable
carriers. -/
theorem nodup_length_le_of_subset
    {alpha : Type u}
    [DecidableEq alpha] :
    ∀ {left right : List alpha},
      left.Nodup →
      left ⊆ right →
      left.length ≤ right.length
  | [], _, .nil, _ => Nat.zero_le _
  | head :: tail,
      right,
      .cons headFresh tailNodup,
      contained => by
      have headMember : head ∈ right := contained (.head _)
      have tailContained : tail ⊆ removeFirst head right := by
        intro value valueMember
        exact
          removeFirst_preserves_other
            head
            value
            (fun same =>
              headFresh value valueMember same.symm)
            (contained (.tail _ valueMember))
      have tailBound :
          tail.length ≤ (removeFirst head right).length :=
        nodup_length_le_of_subset tailNodup tailContained
      calc
        tail.length + 1 ≤
            (removeFirst head right).length + 1 :=
          Nat.succ_le_succ tailBound
        _ = right.length :=
          removeFirst_length_of_mem head headMember

/-- Duplicate-free lists with the same represented members have the same
length. -/
theorem nodup_length_eq_of_mutual_subset
    {alpha : Type u}
    [DecidableEq alpha]
    {left right : List alpha}
    (leftNodup : left.Nodup)
    (rightNodup : right.Nodup)
    (leftContained : left ⊆ right)
    (rightContained : right ⊆ left) :
    left.length = right.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset leftNodup leftContained)
    (nodup_length_le_of_subset rightNodup rightContained)

/-- Descending constructive enumeration of naturals strictly below a bound. -/
def naturalsBelow : Nat → List Nat
  | 0 => []
  | Nat.succ bound => bound :: naturalsBelow bound

/-- Every natural strictly below the bound occurs in the enumeration. -/
theorem naturalsBelow_complete
    (value : Nat) :
    ∀ {bound : Nat},
      value < bound →
      value ∈ naturalsBelow bound
  | 0, before => False.elim (Nat.not_lt_zero value before)
  | Nat.succ bound, before =>
      match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with
      | .inl below =>
          .tail _
            (naturalsBelow_complete
              value
              (bound := bound)
              below)
      | .inr same => same.symm ▸ .head _

/-- Membership in the enumeration recovers the strict bound. -/
theorem naturalsBelow_member_lt
    {value bound : Nat}
    (member : value ∈ naturalsBelow bound) :
    value < bound := by
  induction bound generalizing value with
  | zero => exact nomatch member
  | succ prior inductionHypothesis =>
      change value ∈ prior :: naturalsBelow prior at member
      cases member with
      | head _ => exact Nat.lt_succ_self prior
      | tail _ priorMember =>
          exact Nat.lt_trans
            (inductionHypothesis priorMember)
            (Nat.lt_succ_self prior)

/-- The canonical enumeration contains no duplicate. -/
theorem naturalsBelow_nodup :
    ∀ bound : Nat,
      (naturalsBelow bound).Nodup
  | 0 => .nil
  | Nat.succ bound =>
      .cons
        (fun value member same =>
          Nat.ne_of_lt
            (naturalsBelow_member_lt
              (value := value)
              (bound := bound)
              member)
            same.symm)
        (naturalsBelow_nodup bound)

/-- The canonical enumeration has exactly the requested length. -/
theorem naturalsBelow_length :
    ∀ bound : Nat,
      (naturalsBelow bound).length = bound
  | 0 => rfl
  | Nat.succ bound =>
      congrArg Nat.succ (naturalsBelow_length bound)

end FinitePresentation
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.FinitePresentation.removeFirst
#print axioms ConstitutiveSearch.FinitePresentation.removeFirst_member_original
#print axioms ConstitutiveSearch.FinitePresentation.removeFirst_preserves_other
#print axioms ConstitutiveSearch.FinitePresentation.removeFirst_length_of_mem
#print axioms ConstitutiveSearch.FinitePresentation.removeFirst_nodup
#print axioms ConstitutiveSearch.FinitePresentation.removeFirst_excludes_target
#print axioms ConstitutiveSearch.FinitePresentation.nodup_length_le_of_subset
#print axioms ConstitutiveSearch.FinitePresentation.nodup_length_eq_of_mutual_subset
#print axioms ConstitutiveSearch.FinitePresentation.naturalsBelow
#print axioms ConstitutiveSearch.FinitePresentation.naturalsBelow_complete
#print axioms ConstitutiveSearch.FinitePresentation.naturalsBelow_member_lt
#print axioms ConstitutiveSearch.FinitePresentation.naturalsBelow_nodup
#print axioms ConstitutiveSearch.FinitePresentation.naturalsBelow_length
/- AXIOM_AUDIT_END -/
