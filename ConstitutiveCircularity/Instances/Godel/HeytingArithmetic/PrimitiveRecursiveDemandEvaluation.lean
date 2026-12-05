import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PrimitiveRecursiveEvaluation

/-!
# Demand-driven evaluation of the existing primitive-recursive language

Program trees, numeric codes, and the reference `Evaluates` relation are unchanged.
Composition stores delayed argument values in a finite list before passing its
accessor to the outer program. Repeated lookups return the stored thunk.
Recursion delays both its base and its predecessor result until the selected
program actually reads them. Standard
Lean thunks cache forced values. The pointwise equivalence below is proved for
every program and input, without extensionality or additional axioms.
-/

namespace ConstitutiveCircularity.Instances.Godel.HeytingArithmetic
set_option autoImplicit false
set_option genInjectivity false

/-- Structural recursion with a shared, delayed predecessor result. -/
def demandNatRec (base : Thunk Nat) (step : Nat → Thunk Nat → Nat) : Nat → Nat
  | 0 => base.get
  | Nat.succ count => step count ⟨fun () => demandNatRec base step count⟩

theorem demandNatRec_eq (base : Thunk Nat) (step : Nat → Thunk Nat → Nat)
    (strictBase : Nat) (strictStep : Nat → Nat → Nat)
    (baseSame : base.get = strictBase)
    (stepSame : ∀ count previous strictPrevious, previous.get = strictPrevious →
      step count previous = strictStep count strictPrevious) (count : Nat) :
    demandNatRec base step count = Nat.rec strictBase strictStep count := by
  induction count with
  | zero => exact baseSame
  | succ count ih => exact stepSame count _ _ ih

/-- Read an already allocated component, without rebuilding its delayed computation.
Out-of-range accesses retain the reference evaluator's zero default. -/
def demandInputAt : List (Thunk Nat) → Nat → Thunk Nat
  | [], _ => Thunk.pure 0
  | first :: _, 0 => first
  | _ :: rest, Nat.succ index => demandInputAt rest index

mutual
/-- Evaluate only the argument values requested by the program. -/
def PRFunction.runDemandCore {arity : Nat}
    (program : PRFunction arity) (inputs : Nat → Thunk Nat) : Nat :=
  match program with
  | .zero => 0
  | .successor => Nat.succ (inputs 0).get
  | .projection _ index _ => (inputs index).get
  | .composition outer inner =>
      outer.runDemandCore (demandInputAt (inner.runDemandInputs inputs))
  | .primitiveRecursion base step =>
      demandNatRec
        ⟨fun (_ : Unit) => base.runDemandCore (fun index => inputs (index + 1))⟩
        (fun counter previous =>
          step.runDemandCore (fun index => match index with
            | 0 => Thunk.pure counter
            | 1 => previous
            | Nat.succ (Nat.succ rest) => inputs (rest + 1)))
        (inputs 0).get

/-- Construct the finite storage before any component lookup. This returns data,
not a function whose compiler-generated index argument could move allocation
inside every lookup. Constructing the list does not force its thunks. -/
def PRFunctionVector.runDemandInputs {inputArity outputArity : Nat}
    (programs : PRFunctionVector inputArity outputArity)
    (inputs : Nat → Thunk Nat) : List (Thunk Nat) :=
  match programs with
  | .nil => []
  | .cons head tail =>
      ⟨fun () => head.runDemandCore inputs⟩ :: tail.runDemandInputs inputs
end

theorem demandGetD_eq_get {n : Nat} (values : NatVector n)
    (i : Nat) (bound : i < n) : values.getD i = values.get i bound := by
  induction values generalizing i with
  | nil => exact (Nat.not_lt_zero i bound).elim
  | cons head tail ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ bound)

/-- Equality for pointwise matching inputs; no equality of functions is needed. -/
theorem PRFunction.runDemandCore_eq_run {arity : Nat} (program : PRFunction arity)
    (inputs : Nat → Thunk Nat) (values : NatVector arity)
    (same : ∀ index, (inputs index).get = values.getD index) :
    program.runDemandCore inputs = program.run values := by
  revert inputs values same
  induction program using PRFunction.rec
      (motive_2 := fun inputArity _ programs =>
        ∀ (inputs : Nat → Thunk Nat) (values : NatVector inputArity),
          (∀ index, (inputs index).get = values.getD index) →
          ∀ index, (demandInputAt (programs.runDemandInputs inputs) index).get =
            (programs.run values).getD index) with
  | zero => intro _ _ _; rfl
  | successor => intro inputs values same; exact congrArg Nat.succ (same 0)
  | projection _ index bound =>
      intro inputs values same
      exact (same index).trans (demandGetD_eq_get values index bound)
  | composition outer inner outerIH innerIH =>
      intro inputs values same
      exact outerIH _ _ (fun index => innerIH inputs values same index)
  | primitiveRecursion base step baseIH stepIH =>
      intro inputs values same
      have tailSame (index : Nat) : (inputs (index + 1)).get =
          values.tailD.getD index :=
        (same (index + 1)).trans
          (congrArg (fun vector => vector.getD (index + 1))
            (NatVector.rebuildD values)).symm
      change demandNatRec _ _ (inputs 0).get = Nat.rec _ _ (values.getD 0)
      rw [same 0]
      apply demandNatRec_eq
      · exact baseIH _ _ tailSame
      · intro count previous strictPrevious ih
        apply stepIH
        intro index
        cases index with
        | zero => rfl
        | succ index =>
            cases index with
            | zero => exact ih
            | succ index => exact tailSame index
  | nil => rename_i inputs values same index; cases index <;> rfl
  | cons head tail headIH tailIH =>
      rename_i inputs values same index
      cases index with
      | zero => exact headIH inputs values same
      | succ index => exact tailIH inputs values same index

/-- Public evaluator with the same finite input interface as `run`. -/
def PRFunction.runDemand {arity : Nat} (program : PRFunction arity)
    (inputs : NatVector arity) : Nat :=
  program.runDemandCore (fun index => Thunk.pure (inputs.getD index))

theorem PRFunction.runDemand_eq_run {arity : Nat} (program : PRFunction arity)
    (inputs : NatVector arity) : program.runDemand inputs = program.run inputs :=
  program.runDemandCore_eq_run _ inputs (fun _ => rfl)

/-- The alternative evaluation realizes the original positive semantics. -/
theorem PRFunction.runDemand_evaluates {arity : Nat} (program : PRFunction arity)
    (inputs : NatVector arity) : program.Evaluates inputs (program.runDemand inputs) :=
  program.runDemand_eq_run inputs

end ConstitutiveCircularity.Instances.Godel.HeytingArithmetic
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandNatRec
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandNatRec_eq
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandInputAt
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.demandGetD_eq_get
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PRFunction.runDemandCore
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PRFunctionVector.runDemandInputs
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PRFunction.runDemandCore_eq_run
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PRFunction.runDemand
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PRFunction.runDemand_eq_run
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.PRFunction.runDemand_evaluates
/- AXIOM_AUDIT_END -/
