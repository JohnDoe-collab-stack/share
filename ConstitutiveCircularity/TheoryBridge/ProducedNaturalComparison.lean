import ConstitutiveCircularity.TheoryBridge.ProducedNaturalReadout
import ConstitutiveCircularity.Runtime.ProducedNaturalRecursion

/-!
# Exact comparison with host naturals

The downstream readout and reconstruction form an explicit exact transport.
This establishes quantitative exactness while leaving the prior relational
constitution intact.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

namespace ProducedNatural

/-- One successor clause for induction over produced naturals. -/
abbrev ProducedInductionStep (Motive : ProducedNatural → Prop) : Prop :=
  (source : ProducedNatural) → Motive source → Motive source.succC

/-- The corresponding successor clause after reindexing the motive along the
downstream reconstruction from host naturals. -/
abbrev NatInductionStep (Motive : ProducedNatural → Prop) : Prop :=
  (value : Nat) →
    Motive (constituteNat value) → Motive (constituteNat (Nat.succ value))

/-- Exact two-sided comparison, introduced only after both return laws have
been proved. -/
def exactNatTransport : ExactTypeTransport ProducedNatural Nat where
  forward := readNat
  backward := constituteNat
  forwardBackward := constitute_read
  backwardForward := read_constitute

/-- Internal recursion agrees pointwise with recursion after the exact
quantitative comparison. -/
theorem foldC_agrees_with_constitute
    {Motive : Type}
    (atZero : Motive)
    (atSucc : Motive → Motive) :
    (value : Nat) →
      foldC atZero atSucc (constituteNat value) =
        Nat.rec atZero (fun _ prior => atSucc prior) value
  | 0 => rfl
  | Nat.succ prior => by
      change atSucc (foldC atZero atSucc (constituteNat prior)) =
        atSucc (Nat.rec atZero (fun _ prior => atSucc prior) prior)
      exact congrArg atSucc
        (foldC_agrees_with_constitute atZero atSucc prior)

/-- Every internal successor clause induces the corresponding host-natural
clause after reindexing through `constituteNat`. -/
theorem producedInductionStepToNat
    {Motive : ProducedNatural → Prop}
    (atSucc : ProducedInductionStep Motive) :
    NatInductionStep Motive :=
  fun value prior => atSucc (constituteNat value) prior

/-- Every host-natural successor clause reindexes back to an internal clause.
The two return laws, rather than proof irrelevance, transport the motive. -/
theorem natInductionStepToProduced
    {Motive : ProducedNatural → Prop}
    (atSucc : NatInductionStep Motive) :
    ProducedInductionStep Motive := by
  intro source prior
  have priorAtRead : Motive (constituteNat (readNat source)) := by
    rw [constitute_read source]
    exact prior
  have nextAtRead := atSucc (readNat source) priorAtRead
  rw [constituteNat_succ, constitute_read source] at nextAtRead
  exact nextAtRead

/-- Host induction data yields the internal induction result after its
successor clause has been transported back to produced histories. -/
theorem inductionC_from_nat
    {Motive : ProducedNatural → Prop}
    (atZero : Motive zeroC)
    (atSucc : NatInductionStep Motive)
    (source : ProducedNatural) : Motive source :=
  inductionC atZero (natInductionStepToProduced atSucc) source

/-- Internal induction data yields the host-indexed induction result through
the exact downstream reconstruction. -/
theorem nat_induction_from_inductionC
    {Motive : ProducedNatural → Prop}
    (atZero : Motive zeroC)
    (atSucc : ProducedInductionStep Motive)
    (value : Nat) : Motive (constituteNat value) :=
  inductionC atZero atSucc (constituteNat value)

end ProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.exactNatTransport
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.foldC_agrees_with_constitute
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.ProducedInductionStep
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.NatInductionStep
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.producedInductionStepToNat
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.natInductionStepToProduced
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.inductionC_from_nat
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.nat_induction_from_inductionC
/- AXIOM_AUDIT_END -/
