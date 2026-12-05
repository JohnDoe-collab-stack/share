import ConstitutiveCircularity.Foundation.ExactFiniteCarrierPresentation

/-!
# Constructive finite cardinality algebra

The carrier presentations are constructed before their cardinalities are read.
No cardinal field is received independently of an exact enumeration.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uLeft uRight

namespace ExactFiniteCarrierPresentation

def empty : ExactFiniteCarrierPresentation Empty where
  decEq := fun left => nomatch left
  values := []
  complete := fun value => nomatch value
  nodup := .nil

def unit : ExactFiniteCarrierPresentation Unit where
  decEq := fun _ _ => isTrue (Subsingleton.elim _ _)
  values := [()]
  complete := fun value => by cases value; exact .head _
  nodup := .cons (fun _ member => nomatch member) .nil

def sum
    {Left : Type uLeft} {Right : Type uRight}
    (left : ExactFiniteCarrierPresentation Left)
    (right : ExactFiniteCarrierPresentation Right) :
    ExactFiniteCarrierPresentation (Left ⊕ Right) where
  decEq := by
    letI : DecidableEq Left := left.decEq
    letI : DecidableEq Right := right.decEq
    exact inferInstance
  values := left.values.map Sum.inl ++ right.values.map Sum.inr
  complete value := by
    cases value with
    | inl source =>
        exact Constructive.list_mem_append_left
          (Constructive.list_mem_map Sum.inl (left.complete source))
    | inr source =>
        exact Constructive.list_mem_append_right _
          (Constructive.list_mem_map Sum.inr (right.complete source))
  nodup :=
    Constructive.list_nodup_append
      (Constructive.list_nodup_map Sum.inl
        (fun _ _ same => Sum.inl.inj same) left.nodup)
      (Constructive.list_nodup_map Sum.inr
        (fun _ _ same => Sum.inr.inj same) right.nodup)
      (by
        intro leftValue leftMember rightValue rightMember same
        let ⟨leftSource, _, leftExact⟩ :=
          Constructive.list_mem_map_preimage Sum.inl leftMember
        let ⟨rightSource, _, rightExact⟩ :=
          Constructive.list_mem_map_preimage Sum.inr rightMember
        have impossible : Sum.inl leftSource = Sum.inr rightSource :=
          leftExact.trans (same.trans rightExact.symm)
        cases impossible)

def productValues
    {Left : Type uLeft} {Right : Type uRight} :
    List Left → List Right → List (Left × Right)
  | [], _ => []
  | left :: rest, right =>
      right.map (fun value => (left, value)) ++ productValues rest right

theorem productValues_member
    {Left : Type uLeft} {Right : Type uRight}
    {left : Left} {right : Right} {leftValues : List Left}
    {rightValues : List Right}
    (leftMember : left ∈ leftValues)
    (rightMember : right ∈ rightValues) :
    (left, right) ∈ productValues leftValues rightValues := by
  induction leftValues with
  | nil => cases leftMember
  | cons head tail inductionHypothesis =>
      cases leftMember with
      | head =>
          exact Constructive.list_mem_append_left
            (Constructive.list_mem_map (fun value => (left, value)) rightMember)
      | tail _ member =>
          exact Constructive.list_mem_append_right _
            (inductionHypothesis member)

theorem productValues_left_member
    {Left : Type uLeft} {Right : Type uRight}
    {value : Left × Right} {leftValues : List Left}
    {rightValues : List Right}
    (member : value ∈ productValues leftValues rightValues) :
    value.1 ∈ leftValues := by
  induction leftValues with
  | nil => cases member
  | cons head tail inductionHypothesis =>
      cases Constructive.list_mem_append_cases member with
      | inl inRow =>
          let ⟨right, _, exactValue⟩ :=
            Constructive.list_mem_map_preimage
              (fun right => (head, right)) inRow
          rw [← exactValue]
          exact .head _
      | inr inTail =>
          exact .tail head (inductionHypothesis inTail)

theorem productValues_nodup
    {Left : Type uLeft} {Right : Type uRight}
    {leftValues : List Left} {rightValues : List Right}
    (leftNodup : leftValues.Nodup)
    (rightNodup : rightValues.Nodup) :
    (productValues leftValues rightValues).Nodup := by
  induction leftValues with
  | nil => exact .nil
  | cons head tail inductionHypothesis =>
      cases leftNodup with
      | cons headFresh tailNodup =>
          apply Constructive.list_nodup_append
          · exact Constructive.list_nodup_map
              (fun right => (head, right))
              (by intro left right same; exact congrArg Prod.snd same)
              rightNodup
          · exact inductionHypothesis tailNodup
          · intro leftValue leftMember rightValue rightMember same
            let ⟨leftRight, _, leftExact⟩ :=
              Constructive.list_mem_map_preimage
                (fun right => (head, right)) leftMember
            have rightLeftMember : rightValue.1 ∈ tail :=
              productValues_left_member rightMember
            exact headFresh rightValue.1 rightLeftMember
              ((congrArg Prod.fst leftExact).trans
                (congrArg Prod.fst same))

theorem productValues_length
    {Left : Type uLeft} {Right : Type uRight} :
    (leftValues : List Left) → (rightValues : List Right) →
      (productValues leftValues rightValues).length =
        leftValues.length * rightValues.length
  | [], rightValues => by
      change 0 = 0 * rightValues.length
      exact (Nat.zero_mul _).symm
  | head :: tail, rightValues => by
      change
        (rightValues.map (fun value => (head, value)) ++
          productValues tail rightValues).length =
            Nat.succ tail.length * rightValues.length
      rw [Constructive.list_length_append,
        Constructive.list_length_map, productValues_length tail rightValues,
        Nat.succ_mul, Nat.add_comm]

def product
    {Left : Type uLeft} {Right : Type uRight}
    (left : ExactFiniteCarrierPresentation Left)
    (right : ExactFiniteCarrierPresentation Right) :
    ExactFiniteCarrierPresentation (Left × Right) where
  decEq := by
    letI : DecidableEq Left := left.decEq
    letI : DecidableEq Right := right.decEq
    exact inferInstance
  values := productValues left.values right.values
  complete := fun value =>
    productValues_member (left.complete value.1) (right.complete value.2)
  nodup := productValues_nodup left.nodup right.nodup

@[simp] theorem cardinality_empty : empty.cardinality = 0 :=
  rfl

@[simp] theorem cardinality_unit : unit.cardinality = 1 :=
  rfl

theorem cardinality_sum
    {Left : Type uLeft} {Right : Type uRight}
    (left : ExactFiniteCarrierPresentation Left)
    (right : ExactFiniteCarrierPresentation Right) :
    (sum left right).cardinality = left.cardinality + right.cardinality := by
  change
    (left.values.map Sum.inl ++ right.values.map Sum.inr).length =
      left.values.length + right.values.length
  rw [Constructive.list_length_append,
    Constructive.list_length_map, Constructive.list_length_map]

theorem cardinality_product
    {Left : Type uLeft} {Right : Type uRight}
    (left : ExactFiniteCarrierPresentation Left)
    (right : ExactFiniteCarrierPresentation Right) :
    (product left right).cardinality = left.cardinality * right.cardinality :=
  productValues_length left.values right.values

end ExactFiniteCarrierPresentation
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.empty
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.unit
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.sum
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.productValues
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.productValues_member
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.productValues_left_member
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.productValues_nodup
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.productValues_length
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.product
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.cardinality_empty
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.cardinality_unit
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.cardinality_sum
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.cardinality_product
/- AXIOM_AUDIT_END -/
