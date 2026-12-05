/-!
# Executed comparison work

Structural-node visits and unary-label constructor steps are disjoint units.
This module records those units without choosing an instance-specific value
representation.
-/

namespace ConstitutiveSearch.ExecutionMeasure

structure ComparisonWork where
  nodes : Nat
  labelSteps : Nat
  deriving DecidableEq, Repr

def ComparisonWork.zero : ComparisonWork := ⟨0, 0⟩

def ComparisonWork.add (left right : ComparisonWork) : ComparisonWork :=
  ⟨left.nodes + right.nodes, left.labelSteps + right.labelSteps⟩

def ComparisonWork.visit (work : ComparisonWork) : ComparisonWork :=
  ⟨work.nodes + 1, work.labelSteps⟩

def ComparisonWork.total (work : ComparisonWork) : Nat := work.nodes + work.labelSteps

/-- Total work is additive across the semantic composition of two runs. -/
theorem ComparisonWork.total_add (first second : ComparisonWork) :
    (first.add second).total = first.total + second.total :=
  Nat.add_add_add_comm _ _ _ _

/-- Visiting one structural node adds exactly one unit of total work. -/
theorem ComparisonWork.total_visit (work : ComparisonWork) :
    work.visit.total = work.total + 1 := by
  change (work.nodes + 1) + work.labelSteps = (work.nodes + work.labelSteps) + 1
  rw [Nat.add_assoc, Nat.add_comm 1 work.labelSteps, ← Nat.add_assoc]

end ConstitutiveSearch.ExecutionMeasure

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ExecutionMeasure.ComparisonWork
#print axioms ConstitutiveSearch.ExecutionMeasure.ComparisonWork.zero
#print axioms ConstitutiveSearch.ExecutionMeasure.ComparisonWork.add
#print axioms ConstitutiveSearch.ExecutionMeasure.ComparisonWork.visit
#print axioms ConstitutiveSearch.ExecutionMeasure.ComparisonWork.total
#print axioms ConstitutiveSearch.ExecutionMeasure.ComparisonWork.total_add
#print axioms ConstitutiveSearch.ExecutionMeasure.ComparisonWork.total_visit
/- AXIOM_AUDIT_END -/
