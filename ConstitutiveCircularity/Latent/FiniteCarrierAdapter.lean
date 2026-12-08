import ConstitutiveCircularity.Continuation.FiniteMemoryPresentation
import ConstitutiveCircularity.Latent.FiniteCarrier

/-! A positive finite enumeration constructively yields an injective finite code. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u

def rankOf
    {Carrier : Type u}
    [DecidableEq Carrier]
    (target : Carrier) : List Carrier → Nat
  | [] => 0
  | head :: tail =>
      if target = head then 0 else rankOf target tail + 1

theorem rankOf_lt_length_of_mem
    {Carrier : Type u}
    [DecidableEq Carrier]
    (target : Carrier) :
    ∀ {values : List Carrier},
      target ∈ values → rankOf target values < values.length
  | [], member => nomatch member
  | head :: tail, member => by
      by_cases same : target = head
      · unfold rankOf
        rw [if_pos same]
        exact Nat.zero_lt_succ tail.length
      · have tailMember : target ∈ tail := by
          cases member with
          | head => exact False.elim (same rfl)
          | tail _ prior => exact prior
        unfold rankOf
        rw [if_neg same]
        exact Nat.succ_lt_succ (rankOf_lt_length_of_mem target tailMember)

theorem rankOf_injective_on_nodup
    {Carrier : Type u}
    [DecidableEq Carrier] :
    ∀ {values : List Carrier},
      values.Nodup →
      ∀ {left right : Carrier},
        left ∈ values →
        right ∈ values →
        rankOf left values = rankOf right values →
        left = right
  | [], .nil, _, _, leftMember, _, _ => nomatch leftMember
  | head :: tail, .cons _ tailNodup, left, right,
      leftMember, rightMember, sameRank => by
      by_cases leftHead : left = head
      · by_cases rightHead : right = head
        · exact leftHead.trans rightHead.symm
        · have rightTail : right ∈ tail := by
            cases rightMember with
            | head => exact False.elim (rightHead rfl)
            | tail _ prior => exact prior
          unfold rankOf at sameRank
          rw [if_pos leftHead, if_neg rightHead] at sameRank
          nomatch sameRank
      · by_cases rightHead : right = head
        · unfold rankOf at sameRank
          rw [if_neg leftHead, if_pos rightHead] at sameRank
          nomatch sameRank
        · have leftTail : left ∈ tail := by
            cases leftMember with
            | head => exact False.elim (leftHead rfl)
            | tail _ prior => exact prior
          have rightTail : right ∈ tail := by
            cases rightMember with
            | head => exact False.elim (rightHead rfl)
            | tail _ prior => exact prior
          unfold rankOf at sameRank
          rw [if_neg leftHead, if_neg rightHead] at sameRank
          exact rankOf_injective_on_nodup tailNodup
            leftTail rightTail (Nat.succ.inj sameRank)

def FiniteLatentCode.ofPresentation
    {Carrier : Type u}
    (finite : FiniteMemoryPresentation Carrier) :
    FiniteLatentCode Carrier := by
  letI : DecidableEq Carrier := finite.decEq
  exact
    { capacity := finite.values.length
      encodeCode := fun value =>
        ⟨rankOf value finite.values,
          rankOf_lt_length_of_mem value (finite.complete value)⟩
      injective := by
        intro left right same
        apply rankOf_injective_on_nodup finite.nodup
          (finite.complete left) (finite.complete right)
        exact congrArg Fin.val same
      decEq := finite.decEq }

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.rankOf
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.rankOf_lt_length_of_mem
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.rankOf_injective_on_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteLatentCode.ofPresentation
/- AXIOM_AUDIT_END -/
