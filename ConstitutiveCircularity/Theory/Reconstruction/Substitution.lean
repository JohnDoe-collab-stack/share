import ConstitutiveCircularity.Theory.Reconstruction.Context

/-!
# Renaming, weakening and substitution for `K1p`

Every operation is calculated structurally on the received formation.  The
lifting operations expose exactly how a binder preserves the new variable and
transports the previous variables.  Context lookup is then calculated from
the retained context and these same weakening operations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- A scope-respecting renaming. -/
abbrev K1pRenaming (source target : Nat) : Type :=
  Fin source → Fin target

/-- A simultaneous substitution into a target scope. -/
abbrev K1pSubstitution
    (signature : K1pBindingSignature) (source target : Nat) : Type :=
  Fin source → K1pRawTerm signature target

/-- Identity renaming. -/
def K1pRenaming.identity (scope : Nat) : K1pRenaming scope scope :=
  fun index => index

/-- Composition in the actual direction of variable transport. -/
def K1pRenaming.compose
    {first middle last : Nat}
    (left : K1pRenaming first middle)
    (right : K1pRenaming middle last) : K1pRenaming first last :=
  fun index => right (left index)

/-- Weakening transports every old variable beyond one new head variable. -/
def K1pRenaming.weaken (scope : Nat) : K1pRenaming scope (scope + 1) :=
  fun index => index.succ

/-- Lift a renaming through one binder. -/
def K1pRenaming.lift
    {source target : Nat}
    (rho : K1pRenaming source target) :
    K1pRenaming (source + 1) (target + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (rho ⟨position, Nat.lt_of_succ_lt_succ bound⟩).succ

mutual
  /-- Rename a type formation. -/
  def K1pRawType.rename
      {signature : K1pBindingSignature} {source target : Nat}
      (rho : K1pRenaming source target) :
      K1pRawType signature source → K1pRawType signature target
    | .empty => .empty
    | .unit => .unit
    | .pi domain codomain =>
        .pi (domain.rename rho) (codomain.rename rho.lift)
    | .sigma domain codomain =>
        .sigma (domain.rename rho) (codomain.rename rho.lift)
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .identity type left right =>
        .identity (type.rename rho)
          (left.rename rho) (right.rename rho)
    | .relation symbol arguments =>
        .relation symbol (arguments.rename rho)
    | .w code => .w (code.rename rho)

  /-- Rename a term formation. -/
  def K1pRawTerm.rename
      {signature : K1pBindingSignature} {source target : Nat}
      (rho : K1pRenaming source target) :
      K1pRawTerm signature source → K1pRawTerm signature target
    | .variable index => .variable (rho index)
    | .emptyElim motive absurd =>
        .emptyElim (motive.rename rho) (absurd.rename rho)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (result.rename rho) (case.rename rho)
          (scrutinee.rename rho)
    | .abstraction domain body =>
        .abstraction (domain.rename rho) (body.rename rho.lift)
    | .application function argument =>
        .application (function.rename rho) (argument.rename rho)
    | .pair first second => .pair (first.rename rho) (second.rename rho)
    | .first pair => .first (pair.rename rho)
    | .second pair => .second (pair.rename rho)
    | .left rightType value =>
        .left (rightType.rename rho) (value.rename rho)
    | .right leftType value =>
        .right (leftType.rename rho) (value.rename rho)
    | .sumElim result scrutinee leftCase rightCase =>
        .sumElim (result.rename rho) (scrutinee.rename rho)
          (leftCase.rename rho.lift) (rightCase.rename rho.lift)
    | .refl value => .refl (value.rename rho)
    | .identityElim motive reflexiveCase left right proof =>
        .identityElim (motive.rename rho.lift.lift)
          (reflexiveCase.rename rho)
          (left.rename rho) (right.rename rho) (proof.rename rho)
    | .wSup code layer =>
        .wSup (code.rename rho) (layer.rename rho)
    | .polynomialMap code sourceType targetType function layer =>
        .polynomialMap (code.rename rho) (sourceType.rename rho)
          (targetType.rename rho) (function.rename rho) (layer.rename rho)
    | .wRec code motive step tree =>
        .wRec (code.rename rho) (motive.rename rho) (step.rename rho)
          (tree.rename rho)

  /-- Rename every typed relation argument. -/
  def K1pRelationArguments.rename
      {signature : K1pBindingSignature} {source target arity : Nat}
      (rho : K1pRenaming source target) :
      K1pRelationArguments signature source arity →
        K1pRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.rename rho) (term.rename rho)
          (tail.rename rho)

  /-- Rename a strictly-positive polynomial code. -/
  def K1pPolynomialCode.rename
      {signature : K1pBindingSignature} {source target : Nat}
      (rho : K1pRenaming source target) :
      K1pPolynomialCode signature source →
        K1pPolynomialCode signature target
    | .constant type => .constant (type.rename rho)
    | .recursive => .recursive
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .product domain body =>
        .product (domain.rename rho) (body.rename rho.lift)
end

/-- The type-level action of a strictly-positive polynomial on a received
recursive carrier.  Dependent products weaken the carrier under their bound
index before recursively interpreting the body. -/
def K1pPolynomialCode.action
    {signature : K1pBindingSignature} {scope : Nat}
    (code : K1pPolynomialCode signature scope)
    (recursiveCarrier : K1pRawType signature scope) :
    K1pRawType signature scope :=
  match code with
  | .constant type => type
  | .recursive => recursiveCarrier
  | .sum left right =>
      .sum (left.action recursiveCarrier) (right.action recursiveCarrier)
  | .product domain body =>
      .pi domain
        (body.action
          (recursiveCarrier.rename (K1pRenaming.weaken scope)))

/-- Regard a renaming as the substitution made only of variables. -/
def K1pRenaming.toSubstitution
    {signature : K1pBindingSignature} {source target : Nat}
    (rho : K1pRenaming source target) :
    K1pSubstitution signature source target :=
  fun index => .variable (rho index)

/-- Identity substitution. -/
def K1pSubstitution.identity
    (signature : K1pBindingSignature) (scope : Nat) :
    K1pSubstitution signature scope scope :=
  (K1pRenaming.identity scope).toSubstitution

/-- Lift a substitution through one binder, preserving the new head variable
and weakening every received image. -/
def K1pSubstitution.lift
    {signature : K1pBindingSignature} {source target : Nat}
    (substitution : K1pSubstitution signature source target) :
    K1pSubstitution signature (source + 1) (target + 1)
  | ⟨0, _⟩ => .variable ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (substitution ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1pRenaming.weaken target)

mutual
  /-- Substitute simultaneously in a type formation. -/
  def K1pRawType.substitute
      {signature : K1pBindingSignature} {source target : Nat}
      (substitution : K1pSubstitution signature source target) :
      K1pRawType signature source → K1pRawType signature target
    | .empty => .empty
    | .unit => .unit
    | .pi domain codomain =>
        .pi (domain.substitute substitution)
          (codomain.substitute substitution.lift)
    | .sigma domain codomain =>
        .sigma (domain.substitute substitution)
          (codomain.substitute substitution.lift)
    | .sum left right =>
        .sum (left.substitute substitution) (right.substitute substitution)
    | .identity type left right =>
        .identity (type.substitute substitution)
          (left.substitute substitution) (right.substitute substitution)
    | .relation symbol arguments =>
        .relation symbol (arguments.substitute substitution)
    | .w code => .w (code.substitute substitution)

  /-- Substitute simultaneously in a term formation. -/
  def K1pRawTerm.substitute
      {signature : K1pBindingSignature} {source target : Nat}
      (substitution : K1pSubstitution signature source target) :
      K1pRawTerm signature source → K1pRawTerm signature target
    | .variable index => substitution index
    | .emptyElim motive absurd =>
        .emptyElim (motive.substitute substitution)
          (absurd.substitute substitution)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (result.substitute substitution)
          (case.substitute substitution)
          (scrutinee.substitute substitution)
    | .abstraction domain body =>
        .abstraction (domain.substitute substitution)
          (body.substitute substitution.lift)
    | .application function argument =>
        .application (function.substitute substitution)
          (argument.substitute substitution)
    | .pair first second =>
        .pair (first.substitute substitution) (second.substitute substitution)
    | .first pair => .first (pair.substitute substitution)
    | .second pair => .second (pair.substitute substitution)
    | .left rightType value =>
        .left (rightType.substitute substitution) (value.substitute substitution)
    | .right leftType value =>
        .right (leftType.substitute substitution) (value.substitute substitution)
    | .sumElim result scrutinee leftCase rightCase =>
        .sumElim (result.substitute substitution)
          (scrutinee.substitute substitution)
          (leftCase.substitute substitution.lift)
          (rightCase.substitute substitution.lift)
    | .refl value => .refl (value.substitute substitution)
    | .identityElim motive reflexiveCase left right proof =>
        .identityElim (motive.substitute substitution.lift.lift)
          (reflexiveCase.substitute substitution)
          (left.substitute substitution) (right.substitute substitution)
          (proof.substitute substitution)
    | .wSup code layer =>
        .wSup (code.substitute substitution) (layer.substitute substitution)
    | .polynomialMap code sourceType targetType function layer =>
        .polynomialMap (code.substitute substitution)
          (sourceType.substitute substitution) (targetType.substitute substitution)
          (function.substitute substitution) (layer.substitute substitution)
    | .wRec code motive step tree =>
        .wRec (code.substitute substitution) (motive.substitute substitution)
          (step.substitute substitution) (tree.substitute substitution)

  /-- Substitute in every typed relation argument. -/
  def K1pRelationArguments.substitute
      {signature : K1pBindingSignature} {source target arity : Nat}
      (substitution : K1pSubstitution signature source target) :
      K1pRelationArguments signature source arity →
        K1pRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.substitute substitution) (term.substitute substitution)
          (tail.substitute substitution)

  /-- Substitute in a polynomial code. -/
  def K1pPolynomialCode.substitute
      {signature : K1pBindingSignature} {source target : Nat}
      (substitution : K1pSubstitution signature source target) :
      K1pPolynomialCode signature source →
        K1pPolynomialCode signature target
    | .constant type => .constant (type.substitute substitution)
    | .recursive => .recursive
    | .sum left right =>
        .sum (left.substitute substitution) (right.substitute substitution)
    | .product domain body =>
        .product (domain.substitute substitution)
          (body.substitute substitution.lift)
end

/-- The one-place substitution that replaces the head variable by a received
term and returns every older variable unchanged. -/
def K1pSubstitution.instantiate
    {signature : K1pBindingSignature} {scope : Nat}
    (value : K1pRawTerm signature scope) :
    K1pSubstitution signature (scope + 1) scope
  | ⟨0, _⟩ => value
  | ⟨position + 1, bound⟩ =>
      .variable ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- Simultaneously instantiate the two newest variables.  `newest` replaces
de Bruijn index zero and `previous` replaces index one. -/
def K1pSubstitution.instantiateTwo
    {signature : K1pBindingSignature} {scope : Nat}
    (previous newest : K1pRawTerm signature scope) :
    K1pSubstitution signature (scope + 2) scope
  | ⟨0, _⟩ => newest
  | ⟨1, _⟩ => previous
  | ⟨position + 2, bound⟩ =>
      .variable ⟨position,
        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)⟩

/-- Instantiate the head variable of a type. -/
def K1pRawType.instantiate
    {signature : K1pBindingSignature} {scope : Nat}
    (body : K1pRawType signature (scope + 1))
    (value : K1pRawTerm signature scope) : K1pRawType signature scope :=
  body.substitute (K1pSubstitution.instantiate value)

/-- Instantiate the head variable of a term. -/
def K1pRawTerm.instantiate
    {signature : K1pBindingSignature} {scope : Nat}
    (body : K1pRawTerm signature (scope + 1))
    (value : K1pRawTerm signature scope) : K1pRawTerm signature scope :=
  body.substitute (K1pSubstitution.instantiate value)

/-- Instantiate the two newest variables of a type in their exact de Bruijn
order. -/
def K1pRawType.instantiateTwo
    {signature : K1pBindingSignature} {scope : Nat}
    (body : K1pRawType signature (scope + 2))
    (previous newest : K1pRawTerm signature scope) :
    K1pRawType signature scope :=
  body.substitute (K1pSubstitution.instantiateTwo previous newest)

namespace K1pContext

/-- Lookup is calculated from the retained context.  Every older declaration
is weakened by the same structural renaming used by syntax. -/
def lookup
    {signature : K1pBindingSignature} :
    {scope : Nat} → K1pContext signature scope →
      Fin scope → K1pRawType signature scope
  | _, .extend _prior latest, ⟨0, _⟩ =>
      latest.rename (K1pRenaming.weaken _)
  | _, .extend prior _, ⟨position + 1, bound⟩ =>
      (lookup prior ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1pRenaming.weaken _)

end K1pContext

@[simp] theorem K1pRawTerm.rename_variable
    {signature : K1pBindingSignature} {source target : Nat}
    (rho : K1pRenaming source target) (index : Fin source) :
    (K1pRawTerm.variable (signature := signature) index).rename rho =
      .variable (rho index) :=
  rfl

@[simp] theorem K1pRawTerm.substitute_variable
    {signature : K1pBindingSignature} {source target : Nat}
    (substitution : K1pSubstitution signature source target)
    (index : Fin source) :
    (K1pRawTerm.variable (signature := signature) index).substitute substitution =
      substitution index :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRenaming.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawType.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pPolynomialCode.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pPolynomialCode.action
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitution.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawType.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pPolynomialCode.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitution.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitution.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawType.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawType.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContext.lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm.rename_variable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm.substitute_variable
/- AXIOM_AUDIT_END -/
