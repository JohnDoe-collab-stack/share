import FirstOrderCompleteness.Syntax.Renaming

/-!
# Simultaneous substitution

A substitution replaces every variable in a source scope by a term in a target
scope.  Lifting and one-variable instantiation are defined directly by pattern
matching on finite indices, so the autonomous layer remains free of classical
extensionality principles.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation

/-- A simultaneous substitution from `source` variables to terms over
    `target` variables. -/
abbrev BoundSubstitution
    (L : Signature.{uFunction, uRelation})
    (source target : Nat) :=
  Fin source → Term L target

namespace BoundSubstitution

/-- The substitution which sends every variable to itself. -/
def identity
    (L : Signature.{uFunction, uRelation})
    (bound : Nat) : BoundSubstitution L bound bound :=
  fun index => .variable index

/-- Regard a renaming as a substitution by variables. -/
def ofRenaming
    {L : Signature.{uFunction, uRelation}}
    {source target : Nat}
    (rho : BoundRenaming source target) :
    BoundSubstitution L source target :=
  fun index => .variable (rho index)

/-- Lift a substitution under one binder. -/
def lift
    {L : Signature.{uFunction, uRelation}}
    {source target : Nat}
    (sigma : BoundSubstitution L source target) :
    BoundSubstitution L (Nat.succ source) (Nat.succ target)
  | ⟨0, _⟩ => .variable ⟨0, Nat.zero_lt_succ target⟩
  | ⟨Nat.succ value, isLt⟩ =>
      (sigma ⟨value, Nat.lt_of_succ_lt_succ isLt⟩).rename Fin.succ

/-- Substitute one term for the most recently bound variable and retain all
    older variables. -/
def instantiate
    {L : Signature.{uFunction, uRelation}}
    {bound : Nat}
    (term : Term L bound) :
    BoundSubstitution L (Nat.succ bound) bound
  | ⟨0, _⟩ => term
  | ⟨Nat.succ value, isLt⟩ =>
      .variable ⟨value, Nat.lt_of_succ_lt_succ isLt⟩

end BoundSubstitution

mutual

  /-- Apply a simultaneous substitution to a term. -/
  def Term.substitute
      {L : Signature.{uFunction, uRelation}}
      {source target : Nat}
      (sigma : BoundSubstitution L source target) :
      Term L source → Term L target
    | .variable index => sigma index
    | .function symbol arguments =>
        .function symbol (TermVector.substitute sigma arguments)

  /-- Apply a simultaneous substitution to an argument vector. -/
  def TermVector.substitute
      {L : Signature.{uFunction, uRelation}}
      {source target arity : Nat}
      (sigma : BoundSubstitution L source target) :
      TermVector L source arity → TermVector L target arity
    | .nil => .nil
    | .cons head tail =>
        .cons
          (Term.substitute sigma head)
          (TermVector.substitute sigma tail)

end

namespace Formula

/-- Apply a simultaneous substitution to a formula. -/
def substitute
    {L : Signature.{uFunction, uRelation}}
    {source target : Nat}
    (sigma : BoundSubstitution L source target) :
    Formula L source → Formula L target
  | .falsum => .falsum
  | .equal left right =>
      .equal (left.substitute sigma) (right.substitute sigma)
  | .relation symbol arguments =>
      .relation symbol (arguments.substitute sigma)
  | .conjunction left right =>
      .conjunction (substitute sigma left) (substitute sigma right)
  | .disjunction left right =>
      .disjunction (substitute sigma left) (substitute sigma right)
  | .implication left right =>
      .implication (substitute sigma left) (substitute sigma right)
  | .universal body =>
      .universal (substitute (BoundSubstitution.lift sigma) body)
  | .existential body =>
      .existential (substitute (BoundSubstitution.lift sigma) body)

/-- Open the newest binder with a term from the surrounding scope. -/
def instantiate
    {L : Signature.{uFunction, uRelation}}
    {bound : Nat}
    (body : Formula L (Nat.succ bound))
    (term : Term L bound) : Formula L bound :=
  substitute (BoundSubstitution.instantiate term) body

end Formula

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.BoundSubstitution.identity
#print axioms FirstOrderCompleteness.BoundSubstitution.ofRenaming
#print axioms FirstOrderCompleteness.BoundSubstitution.lift
#print axioms FirstOrderCompleteness.BoundSubstitution.instantiate
#print axioms FirstOrderCompleteness.Term.substitute
#print axioms FirstOrderCompleteness.TermVector.substitute
#print axioms FirstOrderCompleteness.Formula.substitute
#print axioms FirstOrderCompleteness.Formula.instantiate
/- AXIOM_AUDIT_END -/
