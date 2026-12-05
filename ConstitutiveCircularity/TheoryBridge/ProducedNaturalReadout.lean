import ConstitutiveCircularity.Runtime.ProducedNaturalOccurrencePresentation

/-!
# Quantitative readout of produced naturals

The host natural is introduced only here, after production, exact relational
realization and finite presentation have been closed.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

namespace ProducedNatural

/-- Downstream numerical determination of a produced globality. -/
def readNat (source : ProducedNatural) : Nat :=
  source.occurrencePresentation.cardinality

@[simp] theorem readNat_zero : readNat zeroC = 0 :=
  occurrence_cardinality_zero

@[simp] theorem readNat_succ (source : ProducedNatural) :
    readNat source.succC = Nat.succ (readNat source) :=
  occurrence_cardinality_succ source

/-- Aval construction used solely to compare the constituted object with the
host natural numbers. -/
def constituteNat : Nat → ProducedNatural
  | 0 => zeroC
  | Nat.succ prior => (constituteNat prior).succC

@[simp] theorem constituteNat_zero : constituteNat 0 = zeroC := rfl

@[simp] theorem constituteNat_succ (value : Nat) :
    constituteNat (Nat.succ value) = (constituteNat value).succC := rfl

theorem read_constitute :
    (value : Nat) → readNat (constituteNat value) = value
  | 0 => readNat_zero
  | Nat.succ prior => by
      rw [constituteNat_succ, readNat_succ, read_constitute prior]

theorem constitute_read :
    (source : ProducedNatural) → constituteNat (readNat source) = source
  | .zeroC => rfl
  | .succC prior => by
      rw [readNat_succ, constituteNat_succ, constitute_read prior]

end ProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.readNat
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.readNat_zero
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.readNat_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.constituteNat
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.read_constitute
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.constitute_read
/- AXIOM_AUDIT_END -/
