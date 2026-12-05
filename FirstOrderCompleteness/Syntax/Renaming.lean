import FirstOrderCompleteness.Syntax.Formula

/-!
# Renaming of scoped syntax

Renamings are ordinary functions between finite variable scopes.  Their lift
fixes the freshly bound variable and renames every older variable underneath
the binder.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation

/-- A renaming from one finite de Bruijn scope to another. -/
abbrev BoundRenaming (source target : Nat) := Fin source → Fin target

namespace BoundRenaming

/-- Lift a renaming under one binder. -/
def lift
    {source target : Nat}
    (rho : BoundRenaming source target) :
    BoundRenaming (Nat.succ source) (Nat.succ target)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ target⟩
  | ⟨Nat.succ value, isLt⟩ =>
      Fin.succ (rho ⟨value, Nat.lt_of_succ_lt_succ isLt⟩)

/-- The identity renaming. -/
def identity (bound : Nat) : BoundRenaming bound bound :=
  fun index => index

/-- Composition in the order in which syntax traverses the renamings. -/
def comp
    {first second third : Nat}
    (later : BoundRenaming second third)
    (earlier : BoundRenaming first second) :
    BoundRenaming first third :=
  fun index => later (earlier index)

theorem lift_identity_apply
    {bound : Nat}
    (index : Fin (Nat.succ bound)) :
    lift (identity bound) index = identity (Nat.succ bound) index := by
  cases index with
  | mk value isLt =>
      cases value <;> rfl

theorem lift_comp_apply
    {first second third : Nat}
    (later : BoundRenaming second third)
    (earlier : BoundRenaming first second)
    (index : Fin (Nat.succ first)) :
    lift (comp later earlier) index =
      comp (lift later) (lift earlier) index := by
  cases index with
  | mk value isLt =>
      cases value <;> rfl

end BoundRenaming

mutual

  /-- Rename every free variable in a term. -/
  def Term.rename
      {L : Signature.{uFunction, uRelation}}
      {source target : Nat}
      (rho : BoundRenaming source target) :
      Term L source → Term L target
    | .variable index => .variable (rho index)
    | .function symbol arguments =>
        .function symbol (TermVector.rename rho arguments)

  /-- Rename every term in an arity-indexed argument vector. -/
  def TermVector.rename
      {L : Signature.{uFunction, uRelation}}
      {source target arity : Nat}
      (rho : BoundRenaming source target) :
      TermVector L source arity → TermVector L target arity
    | .nil => .nil
    | .cons head tail =>
        .cons (Term.rename rho head) (TermVector.rename rho tail)

end

namespace Formula

/-- Rename every free variable in a formula. -/
def rename
    {L : Signature.{uFunction, uRelation}}
    {source target : Nat}
    (rho : BoundRenaming source target) :
    Formula L source → Formula L target
  | .falsum => .falsum
  | .equal left right =>
      .equal (left.rename rho) (right.rename rho)
  | .relation symbol arguments =>
      .relation symbol (arguments.rename rho)
  | .conjunction left right =>
      .conjunction (rename rho left) (rename rho right)
  | .disjunction left right =>
      .disjunction (rename rho left) (rename rho right)
  | .implication left right =>
      .implication (rename rho left) (rename rho right)
  | .universal body =>
      .universal (rename (BoundRenaming.lift rho) body)
  | .existential body =>
      .existential (rename (BoundRenaming.lift rho) body)

/-- A closed formula may be transported into any larger free-variable scope;
    there is no source variable to choose. -/
def weakenClosed
    {L : Signature.{uFunction, uRelation}}
    {target : Nat}
    (sentence : Sentence L) : Formula L target :=
  rename Fin.elim0 sentence

end Formula

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.BoundRenaming.lift
#print axioms FirstOrderCompleteness.BoundRenaming.identity
#print axioms FirstOrderCompleteness.BoundRenaming.comp
#print axioms FirstOrderCompleteness.BoundRenaming.lift_identity_apply
#print axioms FirstOrderCompleteness.BoundRenaming.lift_comp_apply
#print axioms FirstOrderCompleteness.Term.rename
#print axioms FirstOrderCompleteness.TermVector.rename
#print axioms FirstOrderCompleteness.Formula.rename
#print axioms FirstOrderCompleteness.Formula.weakenClosed
/- AXIOM_AUDIT_END -/
