import ConstitutiveCircularity.Foundation.FinitePresentation

/-! Positive finite presentations of continuation memories. -/
set_option autoImplicit false
set_option genInjectivity false
namespace ConstitutiveSearch.ContinuationSignatures

universe u

structure FiniteMemoryPresentation (Memory : Type u) where
  decEq : DecidableEq Memory
  values : List Memory
  complete : (memory : Memory) → memory ∈ values
  nodup : values.Nodup

theorem FiniteMemoryPresentation.no_nat_injection
    {Memory : Type u}
    (finite : FiniteMemoryPresentation Memory)
    (map : Nat → Memory) :
    ¬ Function.Injective map := by
  intro injective
  letI : DecidableEq Memory := finite.decEq
  let represented :=
    (FinitePresentation.naturalsBelow (finite.values.length + 1)).map map
  have representedNodup : represented.Nodup :=
    Constructive.list_nodup_map map injective
      (FinitePresentation.naturalsBelow_nodup _)
  have representedContained : represented ⊆ finite.values := by
    intro memory _member
    exact finite.complete memory
  have bound : represented.length ≤ finite.values.length :=
    FinitePresentation.nodup_length_le_of_subset representedNodup representedContained
  have representedLength : represented.length = finite.values.length + 1 :=
    (Constructive.list_length_map map _).trans
      (FinitePresentation.naturalsBelow_length _)
  have impossible : finite.values.length + 1 ≤ finite.values.length := by
    rw [← representedLength]
    exact bound
  exact Nat.not_succ_le_self finite.values.length impossible

theorem FiniteMemoryPresentation.no_injective_below_successor
    {Memory : Type u}
    (finite : FiniteMemoryPresentation Memory)
    (map : Nat → Memory)
    (injectiveBelow : ∀ {left right},
      left < finite.values.length + 1 →
      right < finite.values.length + 1 →
      map left = map right → left = right) :
    False := by
  letI : DecidableEq Memory := finite.decEq
  let indices := FinitePresentation.naturalsBelow (finite.values.length + 1)
  let represented := indices.map map
  have representedNodup : represented.Nodup := by
    apply Constructive.list_nodup_map_of_injective_on map
      (FinitePresentation.naturalsBelow_nodup _)
    intro left right leftMember rightMember same
    exact injectiveBelow
      (FinitePresentation.naturalsBelow_member_lt leftMember)
      (FinitePresentation.naturalsBelow_member_lt rightMember)
      same
  have representedContained : represented ⊆ finite.values := by
    intro memory _member
    exact finite.complete memory
  have lengthBound : represented.length ≤ finite.values.length :=
    FinitePresentation.nodup_length_le_of_subset representedNodup representedContained
  have representedLength : represented.length = finite.values.length + 1 :=
    (Constructive.list_length_map map indices).trans
      (FinitePresentation.naturalsBelow_length _)
  have impossible : finite.values.length + 1 ≤ finite.values.length := by
    rw [← representedLength]
    exact lengthBound
  exact Nat.not_succ_le_self finite.values.length impossible

def liftFinitePresentation
    {Memory : Type}
    (finite : FiniteMemoryPresentation Memory) :
    FiniteMemoryPresentation (ULift.{2} Memory) where
  decEq := fun left right =>
    match finite.decEq left.down right.down with
    | .isTrue same => .isTrue (by
        cases left
        cases right
        cases same
        rfl)
    | .isFalse different => .isFalse (fun same =>
        different (congrArg ULift.down same))
  values := finite.values.map ULift.up
  complete := fun memory =>
    Constructive.list_mem_map ULift.up (finite.complete memory.down)
  nodup := Constructive.list_nodup_map ULift.up
    (fun left right same => congrArg ULift.down same) finite.nodup

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteMemoryPresentation
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteMemoryPresentation.no_nat_injection
#print axioms ConstitutiveSearch.ContinuationSignatures.FiniteMemoryPresentation.no_injective_below_successor
#print axioms ConstitutiveSearch.ContinuationSignatures.liftFinitePresentation
/- AXIOM_AUDIT_END -/
