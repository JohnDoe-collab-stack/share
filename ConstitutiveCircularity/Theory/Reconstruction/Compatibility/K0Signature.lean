import ConstitutiveCircularity.Theory.Class.FinitaryContextualTheory
import ConstitutiveCircularity.Theory.Reconstruction.BindingSignature

/-!
# Canonical `K₁ᵖ` signature of a contextual `K₀` signature

Base types and dependent families occupy disjoint, calculated regions of one
finite relation carrier.  The construction stores neither a caller-supplied
injection nor a repaired arity.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The base-type region of the canonical relation carrier. -/
def k0BaseRelation
    (source : ContextualSignature) :
    Fin source.baseTypeCount →
      Fin (source.baseTypeCount + source.typeFamilyCount) :=
  Fin.castAdd source.typeFamilyCount

/-- The family region of the canonical relation carrier. -/
def k0FamilyRelation
    (source : ContextualSignature) :
    Fin source.typeFamilyCount →
      Fin (source.baseTypeCount + source.typeFamilyCount) :=
  fun family =>
    (Fin.addNat family source.baseTypeCount).cast
      (Nat.add_comm source.typeFamilyCount source.baseTypeCount)

/-- Remove a calculated base-type prefix from a bounded natural position.
`none` records that the position belongs to the prefix; `some family` records
the exact residual family symbol. -/
def k0DropBase (familyCount : Nat) :
    (baseCount position : Nat) →
      position < baseCount + familyCount → Option (Fin familyCount)
  | 0, position, bound =>
      some ⟨position, Nat.zero_add familyCount ▸ bound⟩
  | _ + 1, 0, _ => none
  | baseCount + 1, position + 1, bound =>
      k0DropBase familyCount baseCount position
        (Nat.lt_of_succ_lt_succ (Nat.succ_add baseCount familyCount ▸ bound))

/-- Calculate the arity of the disjoint finite carrier through its natural
position, without quotient elimination or a classical finite decomposition. -/
def k0TargetRelationArityAux
    (baseCount : Nat)
    (familyCount : Nat)
    (familyArity : Fin familyCount → Nat)
    (symbol : Fin (baseCount + familyCount)) : Nat :=
  match k0DropBase familyCount baseCount symbol.val symbol.isLt with
  | none => 0
  | some family => familyArity family

/-- The arity calculator specialized to a received contextual signature. -/
def k0TargetRelationArity
    (source : ContextualSignature)
    (symbol : Fin (source.baseTypeCount + source.typeFamilyCount)) : Nat :=
  k0TargetRelationArityAux source.baseTypeCount
    source.typeFamilyCount source.typeFamilyArity symbol

theorem k0TargetRelationArityAux_base
    (familyCount : Nat)
    (familyArity : Fin familyCount → Nat) :
    (baseCount : Nat) → (base : Fin baseCount) →
      k0TargetRelationArityAux baseCount familyCount familyArity
          (Fin.castAdd familyCount base) = 0
  | 0, base => Fin.elim0 base
  | _ + 1, ⟨0, _⟩ => rfl
  | baseCount + 1, ⟨position + 1, bound⟩ =>
      k0TargetRelationArityAux_base familyCount familyArity baseCount
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem k0DropBase_family
    (familyCount : Nat) :
    (baseCount : Nat) → (family : Fin familyCount) →
      (bound : family.val + baseCount < baseCount + familyCount) →
      k0DropBase familyCount baseCount
          (family.val + baseCount) bound = some family
  | 0, family, bound => by
      change some ⟨family.val, _⟩ = some family
      exact congrArg some (Fin.ext rfl)
  | baseCount + 1, family, bound =>
      k0DropBase_family familyCount baseCount family _

theorem k0TargetRelationArityAux_family
    (familyCount : Nat)
    (familyArity : Fin familyCount → Nat)
    (baseCount : Nat)
    (family : Fin familyCount) :
      k0TargetRelationArityAux baseCount familyCount familyArity
          ((Fin.addNat family baseCount).cast
            (Nat.add_comm familyCount baseCount)) = familyArity family := by
  unfold k0TargetRelationArityAux
  change (match k0DropBase familyCount baseCount
      (family.val + baseCount) _ with
    | none => 0
    | some current => familyArity current) = familyArity family
  rw [k0DropBase_family familyCount baseCount family]

theorem k0NatAddLeftCancel :
    (fixed left right : Nat) → fixed + left = fixed + right → left = right
  | 0, _, _, same => by
      rw [Nat.zero_add, Nat.zero_add] at same
      exact same
  | fixed + 1, left, right, same => by
      rw [Nat.succ_add, Nat.succ_add] at same
      exact k0NatAddLeftCancel fixed left right (Nat.succ.inj same)

/-- The canonical `K₁ᵖ` signature calculated from a `K₀` signature. -/
def k0TargetSignature (source : ContextualSignature) :
    K1pBindingSignature where
  relationCount := source.baseTypeCount + source.typeFamilyCount
  relationArity := k0TargetRelationArity source

@[simp] theorem k0TargetSignature_relationCount
    (source : ContextualSignature) :
    (k0TargetSignature source).relationCount =
      source.baseTypeCount + source.typeFamilyCount :=
  rfl

@[simp] theorem k0TargetSignature_baseArity
    (source : ContextualSignature)
    (base : Fin source.baseTypeCount) :
    (k0TargetSignature source).relationArity
        (k0BaseRelation source base) = 0 :=
  k0TargetRelationArityAux_base source.typeFamilyCount
    source.typeFamilyArity source.baseTypeCount base

@[simp] theorem k0TargetSignature_familyArity
    (source : ContextualSignature)
    (family : Fin source.typeFamilyCount) :
    (k0TargetSignature source).relationArity
        (k0FamilyRelation source family) =
      source.typeFamilyArity family :=
  k0TargetRelationArityAux_family source.typeFamilyCount
    source.typeFamilyArity source.baseTypeCount family

theorem k0BaseRelation_injective
    (source : ContextualSignature) :
    Function.Injective (k0BaseRelation source) := by
  intro left right same
  apply Fin.ext
  exact congrArg (fun value => value.val) same

theorem k0FamilyRelation_injective
    (source : ContextualSignature) :
    Function.Injective (k0FamilyRelation source) := by
  intro left right same
  apply Fin.ext
  have valuesExact := congrArg (fun value => value.val) same
  change left.val + source.baseTypeCount =
    right.val + source.baseTypeCount at valuesExact
  rw [Nat.add_comm left.val source.baseTypeCount,
    Nat.add_comm right.val source.baseTypeCount] at valuesExact
  exact k0NatAddLeftCancel source.baseTypeCount left.val right.val valuesExact

theorem k0BaseRelation_ne_familyRelation
    (source : ContextualSignature)
    (base : Fin source.baseTypeCount)
    (family : Fin source.typeFamilyCount) :
    k0BaseRelation source base ≠ k0FamilyRelation source family := by
  intro same
  have valuesExact := congrArg (fun value => value.val) same
  change base.val = family.val + source.baseTypeCount at valuesExact
  have impossible : source.baseTypeCount ≤ base.val := by
    rw [valuesExact]
    exact Nat.le_add_left source.baseTypeCount family.val
  exact (Nat.not_lt_of_ge impossible) base.isLt

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k0BaseRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.k0FamilyRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.k0DropBase
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetRelationArityAux
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetRelationArity
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetRelationArityAux_base
#print axioms ConstitutiveSearch.TheoryReconstruction.k0DropBase_family
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetRelationArityAux_family
#print axioms ConstitutiveSearch.TheoryReconstruction.k0NatAddLeftCancel
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetSignature_relationCount
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetSignature_baseArity
#print axioms ConstitutiveSearch.TheoryReconstruction.k0TargetSignature_familyArity
#print axioms ConstitutiveSearch.TheoryReconstruction.k0BaseRelation_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k0FamilyRelation_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k0BaseRelation_ne_familyRelation
/- AXIOM_AUDIT_END -/
