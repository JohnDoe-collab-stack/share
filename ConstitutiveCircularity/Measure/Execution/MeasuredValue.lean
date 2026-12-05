import ConstitutiveCircularity.Measure.Execution.ComparisonWork

/-!
# Values and equalities measured by one execution

The returned data, correctness evidence and comparison work share one
constructive run.  No instance-specific syntax is required here.
-/

namespace ConstitutiveSearch.ExecutionMeasure

structure MeasuredEquality {α : Type} (left right : α) where
  result : Decidable (left = right)
  work : ComparisonWork

def compareUnary : (left right : Nat) → MeasuredEquality left right
  | 0, 0 => ⟨.isTrue rfl, ⟨0, 1⟩⟩
  | 0, _ + 1 => ⟨.isFalse (by intro h; cases h), ⟨0, 1⟩⟩
  | _ + 1, 0 => ⟨.isFalse (by intro h; cases h), ⟨0, 1⟩⟩
  | left + 1, right + 1 =>
    let prior := compareUnary left right
    let result := match prior.result with
      | .isTrue equal => .isTrue (congrArg Nat.succ equal)
      | .isFalse different => .isFalse (fun equal => different (Nat.succ.inj equal))
    ⟨result, ⟨0, prior.work.labelSteps + 1⟩⟩

def compareMeasuredBool : (left right : Bool) → MeasuredEquality left right
  | false, false => ⟨.isTrue rfl, ⟨1, 0⟩⟩
  | true, true => ⟨.isTrue rfl, ⟨1, 0⟩⟩
  | false, true => ⟨.isFalse (by intro h; cases h), ⟨1, 0⟩⟩
  | true, false => ⟨.isFalse (by intro h; cases h), ⟨1, 0⟩⟩

structure MeasuredValue {α : Type} (expected : α) where
  value : α
  valueExact : value = expected
  work : ComparisonWork

end ConstitutiveSearch.ExecutionMeasure

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ExecutionMeasure.MeasuredEquality
#print axioms ConstitutiveSearch.ExecutionMeasure.compareUnary
#print axioms ConstitutiveSearch.ExecutionMeasure.compareMeasuredBool
#print axioms ConstitutiveSearch.ExecutionMeasure.MeasuredValue
/- AXIOM_AUDIT_END -/
