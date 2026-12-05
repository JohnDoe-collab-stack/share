import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PrimitiveRecursiveDemandEvaluation
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PrimitiveRecursiveBoolean

set_option autoImplicit false

namespace ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression
open ConstitutiveCircularity.Instances.Godel.HeytingArithmetic

/-- An actual recursive computation, deliberately placed in an unused branch
below. The large input is a value, not a huge constant program tree. -/
def recursiveArgument : PRFunction 1 :=
  .composition PRFunction.add
    (.cons (.projection 1 0 (Nat.zero_lt_succ 0)) (.cons .zero .nil))

def chooseZeroBranch : PRFunction 1 :=
  .composition PRFunction.ifZero
    (.cons .zero (.cons (PRFunction.constant 1 7) (.cons recursiveArgument .nil)))

def choosePositiveBranch : PRFunction 1 :=
  .composition PRFunction.ifZero
    (.cons (PRFunction.constant 1 1)
      (.cons recursiveArgument (.cons (PRFunction.constant 1 9) .nil)))

def rejectingConjunction : PRFunction 1 :=
  .composition PRFunction.andBit (.cons .zero (.cons recursiveArgument .nil))

def acceptingDisjunction : PRFunction 1 :=
  .composition PRFunction.orBit
    (.cons (PRFunction.constant 1 1) (.cons recursiveArgument .nil))

/-- Exercise recursion whose predecessor really is needed, for all inputs. -/
theorem addition_answers_preserved (left right : Nat) :
    PRFunction.add.runDemand (.cons left (.cons right .nil)) = left + right :=
  (PRFunction.add.runDemand_eq_run _).trans
    (PRFunction.add_evaluates left right).symm

/- Counting fixtures consumed by scripts/check-demand-sharing.py. The input
accessor deliberately creates a fresh traced thunk at each lookup; the trace
therefore counts evaluations of an inner projection, not pointer identity.
The label and index prevent the trace thunk becoming a closed constant. -/
@[noinline] def sharingTracedInput (labels : Nat → String) (index : Nat) : Thunk Nat :=
  ⟨fun () => dbgTrace (labels index) (fun () => index - index)⟩

/-- Reads both arguments when the first is zero. -/
def sharingPick : PRFunction 2 :=
  .primitiveRecursion (.projection 1 0 (Nat.zero_lt_succ 0)) .zero

def sharingTwice : PRFunction 1 :=
  .composition sharingPick
    (.cons (.projection 1 0 (Nat.zero_lt_succ 0))
      (.cons (.projection 1 0 (Nat.zero_lt_succ 0)) .nil))

def sharingNested : Nat → PRFunction 1
  | 0 => .projection 1 0 (Nat.zero_lt_succ 0)
  | Nat.succ depth => .composition sharingTwice (.cons (sharingNested depth) .nil)

/-- The same test at index 1 checks traversal of allocated storage. -/
def sharingLateTwice : PRFunction 2 :=
  .composition sharingPick
    (.cons (.projection 2 1 (Nat.lt_succ_self 1))
      (.cons (.projection 2 1 (Nat.lt_succ_self 1)) .nil))

def sharingLate : PRFunction 2 :=
  .composition sharingLateTwice
    (.cons (.projection 2 0 (Nat.zero_lt_succ 1))
      (.cons (.projection 2 1 (Nat.lt_succ_self 1)) .nil))

/-- Equal input values at distinct indices must not be merged. -/
def sharingDistinct : PRFunction 2 :=
  .composition sharingPick
    (.cons (.projection 2 0 (Nat.zero_lt_succ 1))
      (.cons (.projection 2 1 (Nat.lt_succ_self 1)) .nil))

def sharingUnused : PRFunction 1 :=
  .composition (.zero : PRFunction 1)
    (.cons (.projection 1 0 (Nat.zero_lt_succ 0)) .nil)

theorem sharingNested_answers_preserved (depth : Nat) (inputs : NatVector 1) :
    (sharingNested depth).runDemand inputs = (sharingNested depth).run inputs :=
  (sharingNested depth).runDemand_eq_run inputs

/- These compiled checks catch eager evaluation of an unused branch or an
unused predecessor. They check returned values, not a timing threshold. -/
/-- info: 7 -/
#guard_msgs in
#eval chooseZeroBranch.runDemand (.cons 1000000000 .nil)

/-- info: 9 -/
#guard_msgs in
#eval choosePositiveBranch.runDemand (.cons 1000000000 .nil)

/-- info: 0 -/
#guard_msgs in
#eval rejectingConjunction.runDemand (.cons 1000000000 .nil)

/-- info: 1 -/
#guard_msgs in
#eval acceptingDisjunction.runDemand (.cons 1000000000 .nil)

/-- info: 3 -/
#guard_msgs in
#eval recursiveArgument.runDemand (.cons 3 .nil)

/-- info: 7 -/
#guard_msgs in
#eval PRFunction.add.runDemand (.cons 3 (.cons 4 .nil))

end ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.recursiveArgument
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.chooseZeroBranch
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.choosePositiveBranch
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.rejectingConjunction
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.acceptingDisjunction
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.addition_answers_preserved
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingTracedInput
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingPick
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingTwice
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingNested
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingLateTwice
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingLate
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingDistinct
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingUnused
#print axioms ConstitutiveCircularity.Tests.Godel.PrimitiveRecursiveDemandEvaluationRegression.sharingNested_answers_preserved
/- AXIOM_AUDIT_END -/
