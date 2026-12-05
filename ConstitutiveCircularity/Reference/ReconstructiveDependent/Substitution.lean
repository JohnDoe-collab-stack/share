import ConstitutiveCircularity.Reference.ReconstructiveDependent.Context

/-!
# Renaming, weakening and substitution for the independent reference

Every operation is calculated structurally on the received formation.  The
lifting operations expose exactly how a binder preserves the new variable and
transports the previous variables.  Context lookup is then calculated from
the retained context and these same weakening operations.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

/-- A scope-respecting renaming. -/
abbrev ReferenceRenaming (source target : Nat) : Type :=
  Fin source → Fin target

/-- A simultaneous substitution into a target scope. -/
abbrev ReferenceSubstitution
    (signature : ReferenceSignature) (source target : Nat) : Type :=
  Fin source → ReferenceTerm signature target

/-- Identity renaming. -/
def ReferenceRenaming.identity (scope : Nat) : ReferenceRenaming scope scope :=
  fun index => index

/-- Composition in the actual direction of variable transport. -/
def ReferenceRenaming.compose
    {first middle last : Nat}
    (left : ReferenceRenaming first middle)
    (right : ReferenceRenaming middle last) : ReferenceRenaming first last :=
  fun index => right (left index)

/-- Weakening transports every old variable beyond one new head variable. -/
def ReferenceRenaming.weaken (scope : Nat) : ReferenceRenaming scope (scope + 1) :=
  fun index => index.succ

/-- Lift a renaming through one binder. -/
def ReferenceRenaming.lift
    {source target : Nat}
    (rho : ReferenceRenaming source target) :
    ReferenceRenaming (source + 1) (target + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (rho ⟨position, Nat.lt_of_succ_lt_succ bound⟩).succ

mutual
  /-- Rename a type formation. -/
  def ReferenceType.rename
      {signature : ReferenceSignature} {source target : Nat}
      (rho : ReferenceRenaming source target) :
      ReferenceType signature source → ReferenceType signature target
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
  def ReferenceTerm.rename
      {signature : ReferenceSignature} {source target : Nat}
      (rho : ReferenceRenaming source target) :
      ReferenceTerm signature source → ReferenceTerm signature target
    | .variable index => .variable (rho index)
    | .emptyElim motive absurd =>
        .emptyElim (motive.rename rho) (absurd.rename rho)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (result.rename rho) (case.rename rho) (scrutinee.rename rho)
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
  def ReferenceRelationArguments.rename
      {signature : ReferenceSignature} {source target arity : Nat}
      (rho : ReferenceRenaming source target) :
      ReferenceRelationArguments signature source arity →
        ReferenceRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.rename rho) (term.rename rho)
          (tail.rename rho)

  /-- Rename a strictly-positive polynomial code. -/
  def ReferencePolynomial.rename
      {signature : ReferenceSignature} {source target : Nat}
      (rho : ReferenceRenaming source target) :
      ReferencePolynomial signature source →
        ReferencePolynomial signature target
    | .constant type => .constant (type.rename rho)
    | .recursive => .recursive
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .product domain body =>
        .product (domain.rename rho) (body.rename rho.lift)
end

/-- The type-level action of a strictly-positive polynomial on a received
recursive carrier.  Dependent products weaken the carrier under their bound
index before recursively interpreting the body. -/
def ReferencePolynomial.action
    {signature : ReferenceSignature} {scope : Nat}
    (code : ReferencePolynomial signature scope)
    (recursiveCarrier : ReferenceType signature scope) :
    ReferenceType signature scope :=
  match code with
  | .constant type => type
  | .recursive => recursiveCarrier
  | .sum left right =>
      .sum (left.action recursiveCarrier) (right.action recursiveCarrier)
  | .product domain body =>
      .pi domain
        (body.action
          (recursiveCarrier.rename (ReferenceRenaming.weaken scope)))

/-- Regard a renaming as the substitution made only of variables. -/
def ReferenceRenaming.toSubstitution
    {signature : ReferenceSignature} {source target : Nat}
    (rho : ReferenceRenaming source target) :
    ReferenceSubstitution signature source target :=
  fun index => .variable (rho index)

/-- Identity substitution. -/
def ReferenceSubstitution.identity
    (signature : ReferenceSignature) (scope : Nat) :
    ReferenceSubstitution signature scope scope :=
  (ReferenceRenaming.identity scope).toSubstitution

/-- Lift a substitution through one binder, preserving the new head variable
and weakening every received image. -/
def ReferenceSubstitution.lift
    {signature : ReferenceSignature} {source target : Nat}
    (substitution : ReferenceSubstitution signature source target) :
    ReferenceSubstitution signature (source + 1) (target + 1)
  | ⟨0, _⟩ => .variable ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (substitution ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (ReferenceRenaming.weaken target)

mutual
  /-- Substitute simultaneously in a type formation. -/
  def ReferenceType.substitute
      {signature : ReferenceSignature} {source target : Nat}
      (substitution : ReferenceSubstitution signature source target) :
      ReferenceType signature source → ReferenceType signature target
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
  def ReferenceTerm.substitute
      {signature : ReferenceSignature} {source target : Nat}
      (substitution : ReferenceSubstitution signature source target) :
      ReferenceTerm signature source → ReferenceTerm signature target
    | .variable index => substitution index
    | .emptyElim motive absurd =>
        .emptyElim (motive.substitute substitution)
          (absurd.substitute substitution)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (result.substitute substitution)
          (case.substitute substitution) (scrutinee.substitute substitution)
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
  def ReferenceRelationArguments.substitute
      {signature : ReferenceSignature} {source target arity : Nat}
      (substitution : ReferenceSubstitution signature source target) :
      ReferenceRelationArguments signature source arity →
        ReferenceRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.substitute substitution) (term.substitute substitution)
          (tail.substitute substitution)

  /-- Substitute in a polynomial code. -/
  def ReferencePolynomial.substitute
      {signature : ReferenceSignature} {source target : Nat}
      (substitution : ReferenceSubstitution signature source target) :
      ReferencePolynomial signature source →
        ReferencePolynomial signature target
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
def ReferenceSubstitution.instantiate
    {signature : ReferenceSignature} {scope : Nat}
    (value : ReferenceTerm signature scope) :
    ReferenceSubstitution signature (scope + 1) scope
  | ⟨0, _⟩ => value
  | ⟨position + 1, bound⟩ =>
      .variable ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- Simultaneously instantiate the two newest variables.  `newest` replaces
de Bruijn index zero and `previous` replaces index one. -/
def ReferenceSubstitution.instantiateTwo
    {signature : ReferenceSignature} {scope : Nat}
    (previous newest : ReferenceTerm signature scope) :
    ReferenceSubstitution signature (scope + 2) scope
  | ⟨0, _⟩ => newest
  | ⟨1, _⟩ => previous
  | ⟨position + 2, bound⟩ =>
      .variable ⟨position,
        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)⟩

/-- Instantiate the head variable of a type. -/
def ReferenceType.instantiate
    {signature : ReferenceSignature} {scope : Nat}
    (body : ReferenceType signature (scope + 1))
    (value : ReferenceTerm signature scope) : ReferenceType signature scope :=
  body.substitute (ReferenceSubstitution.instantiate value)

/-- Instantiate the head variable of a term. -/
def ReferenceTerm.instantiate
    {signature : ReferenceSignature} {scope : Nat}
    (body : ReferenceTerm signature (scope + 1))
    (value : ReferenceTerm signature scope) : ReferenceTerm signature scope :=
  body.substitute (ReferenceSubstitution.instantiate value)

/-- Instantiate the two newest variables of a type in their exact de Bruijn
order. -/
def ReferenceType.instantiateTwo
    {signature : ReferenceSignature} {scope : Nat}
    (body : ReferenceType signature (scope + 2))
    (previous newest : ReferenceTerm signature scope) :
    ReferenceType signature scope :=
  body.substitute (ReferenceSubstitution.instantiateTwo previous newest)

namespace ReferenceContext

/-- Lookup is calculated from the retained context.  Every older declaration
is weakened by the same structural renaming used by syntax. -/
def lookup
    {signature : ReferenceSignature} :
    {scope : Nat} → ReferenceContext signature scope →
      Fin scope → ReferenceType signature scope
  | _, .extend _prior latest, ⟨0, _⟩ =>
      latest.rename (ReferenceRenaming.weaken _)
  | _, .extend prior _, ⟨position + 1, bound⟩ =>
      (lookup prior ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (ReferenceRenaming.weaken _)

end ReferenceContext

@[simp] theorem ReferenceTerm.rename_variable
    {signature : ReferenceSignature} {source target : Nat}
    (rho : ReferenceRenaming source target) (index : Fin source) :
    (ReferenceTerm.variable (signature := signature) index).rename rho =
      .variable (rho index) :=
  rfl

@[simp] theorem ReferenceTerm.substitute_variable
    {signature : ReferenceSignature} {source target : Nat}
    (substitution : ReferenceSubstitution signature source target)
    (index : Fin source) :
    (ReferenceTerm.variable (signature := signature) index).substitute substitution =
      substitution index :=
  rfl

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceRenaming
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceSubstitution
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceRenaming.lift
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceType.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceTerm.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceRelationArguments.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferencePolynomial.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferencePolynomial.action
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceSubstitution.lift
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceType.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceTerm.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceRelationArguments.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferencePolynomial.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceSubstitution.instantiate
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceSubstitution.instantiateTwo
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceType.instantiate
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceTerm.instantiate
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceType.instantiateTwo
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceContext.lookup
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceTerm.rename_variable
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceTerm.substitute_variable
/- AXIOM_AUDIT_END -/
