import ConstitutiveCircularity.Measure.Execution.ComparisonBounds

/-!
# Measured list comparison and construction

The comparison short-circuits on the first unequal head.  The constructors
retain their values, exactness proofs and work in the same returned object.
-/

namespace ConstitutiveSearch.ExecutionMeasure

def compareMeasuredList {α : Type}
    (compare : (left right : α) → MeasuredEquality left right) :
    (left right : List α) → MeasuredEquality left right
  | [], [] => ⟨.isTrue rfl, ⟨1, 0⟩⟩
  | [], _ :: _ => ⟨.isFalse (by intro h; cases h), ⟨1, 0⟩⟩
  | _ :: _, [] => ⟨.isFalse (by intro h; cases h), ⟨1, 0⟩⟩
  | left :: leftRest, right :: rightRest =>
    let head := compare left right
    match head.result with
    | .isFalse different =>
      ⟨.isFalse (fun equal => different (List.cons.inj equal).1), head.work.visit⟩
    | .isTrue same =>
      let tail := compareMeasuredList compare leftRest rightRest
      let result := match tail.result with
        | .isTrue restSame => .isTrue (by cases same; cases restSame; rfl)
        | .isFalse restDifferent =>
          .isFalse (fun equal => restDifferent (List.cons.inj equal).2)
      ⟨result, (head.work.add tail.work).visit⟩

def unaryListSize {α : Type} (size : α → Nat) : List α → Nat
  | [] => 1
  | head :: tail => size head + unaryListSize size tail + 1

theorem compareMeasuredList_bound {α : Type}
    (compare : (left right : α) → MeasuredEquality left right)
    (size : α → Nat)
    (bound : ∀ left right, (compare left right).work.total ≤ size left)
    (left right : List α) :
    (compareMeasuredList compare left right).work.total ≤ unaryListSize size left := by
  induction left generalizing right with
  | nil => cases right <;> exact Nat.le_refl 1
  | cons head tail ih =>
    cases right with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons other rest =>
      unfold compareMeasuredList
      dsimp only
      split
      · change (compare head other).work.visit.total ≤ size head + unaryListSize size tail + 1
        rw [ComparisonWork.total_visit]
        exact Nat.add_le_add_right
          (Nat.le_trans (bound head other) (Nat.le_add_right _ _)) 1
      · change ((compare head other).work.add
          (compareMeasuredList compare tail rest).work).visit.total ≤ _
        rw [ComparisonWork.total_visit, ComparisonWork.total_add]
        exact Nat.add_le_add_right (Nat.add_le_add (bound head other) (ih rest)) 1

def measuredEmptyList {α : Type} : MeasuredValue ([] : List α) :=
  ⟨[], rfl, ⟨1, 0⟩⟩

def measuredCons {α : Type} {head : α} {tail : List α}
    (producedHead : MeasuredValue head) (producedTail : MeasuredValue tail) :
    MeasuredValue (head :: tail) :=
  ⟨producedHead.value :: producedTail.value,
    by rw [producedHead.valueExact, producedTail.valueExact],
    (producedHead.work.add producedTail.work).visit⟩

end ConstitutiveSearch.ExecutionMeasure

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ExecutionMeasure.compareMeasuredList
#print axioms ConstitutiveSearch.ExecutionMeasure.unaryListSize
#print axioms ConstitutiveSearch.ExecutionMeasure.compareMeasuredList_bound
#print axioms ConstitutiveSearch.ExecutionMeasure.measuredEmptyList
#print axioms ConstitutiveSearch.ExecutionMeasure.measuredCons
/- AXIOM_AUDIT_END -/
