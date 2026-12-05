/-!
# Unary levels of the canonical Tarski fragment

Raw levels carry no proof.  The checker decides boundedness and a successful
check is converted into a positive structural receipt in `Type`.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- A stable unary path naming a level of a finite tower. -/
inductive TowerLevel : Type
  | base
  | next (prior : TowerLevel)
  deriving DecidableEq

namespace TowerLevel

/-- Executable boundedness check for a raw level path. -/
def within : TowerLevel → Nat → Bool
  | .base, _ => true
  | .next _, 0 => false
  | .next prior, height + 1 => prior.within height

/-- The numerical observation of an already constituted unary path. -/
def toNat : TowerLevel → Nat
  | .base => 0
  | .next prior => prior.toNat + 1

/-- The top path of a tower whose extension height is already supplied. -/
def top : Nat → TowerLevel
  | 0 => .base
  | height + 1 => .next (top height)

@[simp] theorem toNat_base : TowerLevel.base.toNat = 0 := rfl

@[simp] theorem toNat_next (level : TowerLevel) :
    (TowerLevel.next level).toNat = level.toNat + 1 := rfl

@[simp] theorem toNat_top : (height : Nat) → (top height).toNat = height
  | 0 => rfl
  | height + 1 => by
      change (top height).toNat + 1 = height + 1
      rw [toNat_top height]

end TowerLevel

/-- Positive evidence that a checked level occurs within the received tower
height. -/
inductive TowerLevelWithin : TowerLevel → Nat → Type
  | base {height : Nat} : TowerLevelWithin .base height
  | next {level : TowerLevel} {height : Nat} :
      TowerLevelWithin level height →
      TowerLevelWithin (.next level) (height + 1)

namespace TowerLevelWithin

/-- Convert a successful executable check into its structural receipt. -/
def ofCheck :
    {level : TowerLevel} → {height : Nat} →
      level.within height = true → TowerLevelWithin level height
  | .base, _, _ => .base
  | .next _, 0, exact => by contradiction
  | .next level, height + 1, exact => .next (ofCheck exact)

/-- Every structural receipt bounds the numerical observation of its path. -/
theorem toNat_le
    {level : TowerLevel} {height : Nat}
    (receipt : TowerLevelWithin level height) : level.toNat ≤ height := by
  cases receipt with
  | base => exact Nat.zero_le _
  | next prior =>
      exact Nat.succ_le_succ (toNat_le prior)

end TowerLevelWithin

namespace TowerLevel

@[simp] theorem top_within_check :
    (height : Nat) → (top height).within height = true
  | 0 => rfl
  | height + 1 => top_within_check height

/-- The top path always carries the positive receipt corresponding to its
construction. -/
def topWithin (height : Nat) : TowerLevelWithin (top height) height :=
  TowerLevelWithin.ofCheck (top_within_check height)

@[simp] theorem successor_toNat (level : TowerLevel) :
    (TowerLevel.next level).toNat = Nat.succ level.toNat := by
  rw [toNat_next, Nat.succ_eq_add_one]

end TowerLevel

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevel
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevel.within
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevel.toNat
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevel.top
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevel.toNat_top
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevelWithin
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevelWithin.ofCheck
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevelWithin.toNat_le
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevel.topWithin
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevel.successor_toNat
/- AXIOM_AUDIT_END -/
