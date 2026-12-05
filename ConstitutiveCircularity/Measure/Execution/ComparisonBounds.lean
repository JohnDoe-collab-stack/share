import ConstitutiveCircularity.Measure.Execution.MeasuredValue

/-!
# Bounds for executed unary comparisons
-/

namespace ConstitutiveSearch.ExecutionMeasure

theorem compareUnary_steps_le (left right : Nat) :
    (compareUnary left right).work.labelSteps ≤ left + 1 := by
  induction left generalizing right with
  | zero => cases right <;> exact Nat.le_refl 1
  | succ left ih =>
    cases right with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ right => exact Nat.add_le_add_right (ih right) 1

theorem compareUnary_self_steps (value : Nat) :
    (compareUnary value value).work.labelSteps = value + 1 := by
  induction value with
  | zero => rfl
  | succ value ih => exact congrArg (fun n => n + 1) ih

/-- Growing equal unary labels have genuinely growing executed comparison work. -/
theorem measuredComparison_label_work_grows (value : Nat) :
    (compareUnary value value).work.labelSteps <
      (compareUnary (value + 1) (value + 1)).work.labelSteps := by
  rw [compareUnary_self_steps, compareUnary_self_steps]
  exact Nat.lt_succ_self _

theorem compareUnary_nodes (left right : Nat) :
    (compareUnary left right).work.nodes = 0 := by
  cases left <;> cases right <;> rfl

theorem compareUnary_total_le (left right : Nat) :
    (compareUnary left right).work.total ≤ left + 1 := by
  unfold ComparisonWork.total
  rw [compareUnary_nodes, Nat.zero_add]
  exact compareUnary_steps_le left right

end ConstitutiveSearch.ExecutionMeasure

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ExecutionMeasure.compareUnary_steps_le
#print axioms ConstitutiveSearch.ExecutionMeasure.compareUnary_self_steps
#print axioms ConstitutiveSearch.ExecutionMeasure.measuredComparison_label_work_grows
#print axioms ConstitutiveSearch.ExecutionMeasure.compareUnary_nodes
#print axioms ConstitutiveSearch.ExecutionMeasure.compareUnary_total_le
/- AXIOM_AUDIT_END -/
