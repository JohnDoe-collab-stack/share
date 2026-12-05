import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Context

/-!
# Renaming, weakening and substitution for `K1q`

All operations recurse over the whole extended syntax.  Quotient symbols are
stable atoms; every type and term argument of a quotient constructor is
transported structurally.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Scope-respecting renamings are independent of the object language. -/
abbrev K1qRenaming (source target : Nat) : Type :=
  Fin source → Fin target

/-- Simultaneous substitution by quotient terms. -/
abbrev K1qSubstitution
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (source target : Nat) : Type :=
  Fin source → K1qRawTerm signature target

def K1qRenaming.identity (scope : Nat) : K1qRenaming scope scope :=
  fun index => index

def K1qRenaming.compose
    {first middle last : Nat}
    (left : K1qRenaming first middle)
    (right : K1qRenaming middle last) : K1qRenaming first last :=
  fun index => right (left index)

def K1qRenaming.weaken (scope : Nat) : K1qRenaming scope (scope + 1) :=
  fun index => index.succ

abbrev K1qRenaming.lift
    {source target : Nat}
    (rho : K1qRenaming source target) :
    K1qRenaming (source + 1) (target + 1) :=
  K1pRenaming.lift rho

mutual
  /-- Rename a quotient type. -/
  def K1qRawType.rename
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target : Nat}
      (rho : K1qRenaming source target) :
      K1qRawType signature source → K1qRawType signature target
    | .empty => .empty
    | .unit => .unit
    | .pi domain codomain =>
        .pi (domain.rename rho) (codomain.rename rho.lift)
    | .sigma domain codomain =>
        .sigma (domain.rename rho) (codomain.rename rho.lift)
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .identity type left right =>
        .identity (type.rename rho) (left.rename rho) (right.rename rho)
    | .relation symbol arguments =>
        .relation symbol (arguments.rename rho)
    | .w code => .w (code.rename rho)
    | .quotient symbol => .quotient symbol

  /-- Rename a quotient term. -/
  def K1qRawTerm.rename
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target : Nat}
      (rho : K1qRenaming source target) :
      K1qRawTerm signature source → K1qRawTerm signature target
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
    | .wSup code layer => .wSup (code.rename rho) (layer.rename rho)
    | .polynomialMap code sourceType targetType function layer =>
        .polynomialMap (code.rename rho) (sourceType.rename rho)
          (targetType.rename rho) (function.rename rho) (layer.rename rho)
    | .wRec code motive step tree =>
        .wRec (code.rename rho) (motive.rename rho) (step.rename rho)
          (tree.rename rho)
    | .quotientClass symbol source =>
        .quotientClass symbol (source.rename rho)
    | .quotientLift symbol normal =>
        .quotientLift symbol (normal.rename rho)
    | .quotientRead symbol quotient =>
        .quotientRead symbol (quotient.rename rho)
    | .quotientElim symbol result map respects quotient =>
        .quotientElim symbol (result.rename rho) (map.rename rho)
          (respects.rename rho) (quotient.rename rho)
    | .quotientRelated symbol left right witness =>
        .quotientRelated symbol (left.rename rho) (right.rename rho)
          (witness.rename rho)

  /-- Rename typed relation arguments in exact order. -/
  def K1qRelationArguments.rename
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target arity : Nat}
      (rho : K1qRenaming source target) :
      K1qRelationArguments signature source arity →
        K1qRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.rename rho) (term.rename rho) (tail.rename rho)

  /-- Rename a polynomial code. -/
  def K1qPolynomialCode.rename
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target : Nat}
      (rho : K1qRenaming source target) :
      K1qPolynomialCode signature source →
        K1qPolynomialCode signature target
    | .constant type => .constant (type.rename rho)
    | .recursive => .recursive
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .product domain body =>
        .product (domain.rename rho) (body.rename rho.lift)
end

/-- Type-level action of an extended polynomial code. -/
def K1qPolynomialCode.action
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (code : K1qPolynomialCode signature scope)
    (recursiveCarrier : K1qRawType signature scope) :
    K1qRawType signature scope :=
  match code with
  | .constant type => type
  | .recursive => recursiveCarrier
  | .sum left right =>
      .sum (left.action recursiveCarrier) (right.action recursiveCarrier)
  | .product domain body =>
      .pi domain
        (body.action
          (recursiveCarrier.rename (K1qRenaming.weaken scope)))

/-- Regard a renaming as a substitution of variables. -/
def K1qRenaming.toSubstitution
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {source target : Nat}
    (rho : K1qRenaming source target) :
    K1qSubstitution signature source target :=
  fun index => .variable (rho index)

def K1qSubstitution.identity
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    (scope : Nat) : K1qSubstitution signature scope scope :=
  (K1qRenaming.identity scope).toSubstitution

def K1qSubstitution.lift
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {source target : Nat}
    (substitution : K1qSubstitution signature source target) :
    K1qSubstitution signature (source + 1) (target + 1)
  | ⟨0, _⟩ => .variable ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (substitution ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1qRenaming.weaken target)

mutual
  /-- Substitute in a quotient type. -/
  def K1qRawType.substitute
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target : Nat}
      (substitution : K1qSubstitution signature source target) :
      K1qRawType signature source → K1qRawType signature target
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
    | .quotient symbol => .quotient symbol

  /-- Substitute in a quotient term. -/
  def K1qRawTerm.substitute
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target : Nat}
      (substitution : K1qSubstitution signature source target) :
      K1qRawTerm signature source → K1qRawTerm signature target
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
    | .quotientClass symbol source =>
        .quotientClass symbol (source.substitute substitution)
    | .quotientLift symbol normal =>
        .quotientLift symbol (normal.substitute substitution)
    | .quotientRead symbol quotient =>
        .quotientRead symbol (quotient.substitute substitution)
    | .quotientElim symbol result map respects quotient =>
        .quotientElim symbol (result.substitute substitution)
          (map.substitute substitution) (respects.substitute substitution)
          (quotient.substitute substitution)
    | .quotientRelated symbol left right witness =>
        .quotientRelated symbol (left.substitute substitution)
          (right.substitute substitution) (witness.substitute substitution)

  /-- Substitute in relation arguments. -/
  def K1qRelationArguments.substitute
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target arity : Nat}
      (substitution : K1qSubstitution signature source target) :
      K1qRelationArguments signature source arity →
        K1qRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.substitute substitution) (term.substitute substitution)
          (tail.substitute substitution)

  /-- Substitute in a polynomial code. -/
  def K1qPolynomialCode.substitute
      {base : ReconstructibleTheory}
      {signature : K1qSignature base}
      {source target : Nat}
      (substitution : K1qSubstitution signature source target) :
      K1qPolynomialCode signature source →
        K1qPolynomialCode signature target
    | .constant type => .constant (type.substitute substitution)
    | .recursive => .recursive
    | .sum left right =>
        .sum (left.substitute substitution) (right.substitute substitution)
    | .product domain body =>
        .product (domain.substitute substitution)
          (body.substitute substitution.lift)
end

def K1qSubstitution.instantiate
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (value : K1qRawTerm signature scope) :
    K1qSubstitution signature (scope + 1) scope
  | ⟨0, _⟩ => value
  | ⟨position + 1, bound⟩ =>
      .variable ⟨position, Nat.lt_of_succ_lt_succ bound⟩

def K1qSubstitution.instantiateTwo
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (previous newest : K1qRawTerm signature scope) :
    K1qSubstitution signature (scope + 2) scope
  | ⟨0, _⟩ => newest
  | ⟨1, _⟩ => previous
  | ⟨position + 2, bound⟩ =>
      .variable ⟨position,
        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)⟩

def K1qRawType.instantiate
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (body : K1qRawType signature (scope + 1))
    (value : K1qRawTerm signature scope) : K1qRawType signature scope :=
  body.substitute (K1qSubstitution.instantiate value)

def K1qRawTerm.instantiate
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (body : K1qRawTerm signature (scope + 1))
    (value : K1qRawTerm signature scope) : K1qRawTerm signature scope :=
  body.substitute (K1qSubstitution.instantiate value)

def K1qRawType.instantiateTwo
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {scope : Nat}
    (body : K1qRawType signature (scope + 2))
    (previous newest : K1qRawTerm signature scope) :
    K1qRawType signature scope :=
  body.substitute (K1qSubstitution.instantiateTwo previous newest)

namespace K1qContext

/-- Lookup is calculated from the retained context. -/
def lookup
    {base : ReconstructibleTheory}
    {signature : K1qSignature base} :
    {scope : Nat} → K1qContext signature scope →
      Fin scope → K1qRawType signature scope
  | _, .extend _prior latest, ⟨0, _⟩ =>
      latest.rename (K1qRenaming.weaken _)
  | _, .extend prior _, ⟨position + 1, bound⟩ =>
      (lookup prior ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1qRenaming.weaken _)

end K1qContext

@[simp] theorem K1qRawTerm.rename_variable
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {source target : Nat}
    (rho : K1qRenaming source target)
    (index : Fin source) :
    (K1qRawTerm.variable (signature := signature) index).rename rho =
      .variable (rho index) :=
  rfl

@[simp] theorem K1qRawTerm.substitute_variable
    {base : ReconstructibleTheory}
    {signature : K1qSignature base}
    {source target : Nat}
    (substitution : K1qSubstitution signature source target)
    (index : Fin source) :
    (K1qRawTerm.variable (signature := signature) index).substitute substitution =
      substitution index :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRenaming.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.action
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qContext.lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.rename_variable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.substitute_variable
/- AXIOM_AUDIT_END -/
