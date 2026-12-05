import ConstitutiveCircularity.Theory.Reconstruction.Universe.Context

/-!
# Renaming, weakening and substitution for `K1u`

All operations recurse over the whole extended syntax.  Universe symbols are
stable atoms; every type and term argument of a universe constructor is
transported structurally.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Scope-respecting renamings are independent of the object language. -/
abbrev K1uRenaming (source target : Nat) : Type :=
  Fin source → Fin target

/-- Simultaneous substitution by universe terms. -/
abbrev K1uSubstitution
    {base : ReconstructibleTheory}
    (signature : K1uSignature base)
    (source target : Nat) : Type :=
  Fin source → K1uRawTerm signature target

def K1uRenaming.identity (scope : Nat) : K1uRenaming scope scope :=
  fun index => index

def K1uRenaming.compose
    {first middle last : Nat}
    (left : K1uRenaming first middle)
    (right : K1uRenaming middle last) : K1uRenaming first last :=
  fun index => right (left index)

def K1uRenaming.weaken (scope : Nat) : K1uRenaming scope (scope + 1) :=
  fun index => index.succ

abbrev K1uRenaming.lift
    {source target : Nat}
    (rho : K1uRenaming source target) :
    K1uRenaming (source + 1) (target + 1) :=
  K1pRenaming.lift rho

mutual
  /-- Rename a universe type. -/
  def K1uRawType.rename
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat}
      (rho : K1uRenaming source target) :
      K1uRawType signature source → K1uRawType signature target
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
    | .universe level => .universe level
    | .el code => .el (code.rename rho)

  /-- Rename a universe term. -/
  def K1uRawTerm.rename
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat}
      (rho : K1uRenaming source target) :
      K1uRawTerm signature source → K1uRawTerm signature target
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
    | .quote code => .quote (code.rename rho)

  /-- Rename typed relation arguments in exact order. -/
  def K1uRelationArguments.rename
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target arity : Nat}
      (rho : K1uRenaming source target) :
      K1uRelationArguments signature source arity →
        K1uRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.rename rho) (term.rename rho) (tail.rename rho)

  /-- Rename a polynomial code. -/
  def K1uPolynomialCode.rename
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat}
      (rho : K1uRenaming source target) :
      K1uPolynomialCode signature source →
        K1uPolynomialCode signature target
    | .constant type => .constant (type.rename rho)
    | .recursive => .recursive
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .product domain body =>
        .product (domain.rename rho) (body.rename rho.lift)

  /-- Rename a canonical code without changing its tower path. -/
  def K1uCanonicalCode.rename
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat} {level : TowerLevel}
      (rho : K1uRenaming source target) :
      K1uCanonicalCode signature source level →
        K1uCanonicalCode signature target level
    | .empty => .empty
    | .unit => .unit
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .pi domain codomain => .pi (domain.rename rho) (codomain.rename rho.lift)
    | .sigma domain codomain =>
        .sigma (domain.rename rho) (codomain.rename rho.lift)
    | .identity domain left right =>
        .identity (domain.rename rho) (left.rename rho) (right.rename rho)
    | .lift lower code => .lift lower (code.rename rho)
    | .lowerUniverse lower => .lowerUniverse lower
end

/-- Type-level action of an extended polynomial code. -/
def K1uPolynomialCode.action
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {scope : Nat}
    (code : K1uPolynomialCode signature scope)
    (recursiveCarrier : K1uRawType signature scope) :
    K1uRawType signature scope :=
  match code with
  | .constant type => type
  | .recursive => recursiveCarrier
  | .sum left right =>
      .sum (left.action recursiveCarrier) (right.action recursiveCarrier)
  | .product domain body =>
      .pi domain
        (body.action
          (recursiveCarrier.rename (K1uRenaming.weaken scope)))

/-- Regard a renaming as a substitution of variables. -/
def K1uRenaming.toSubstitution
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {source target : Nat}
    (rho : K1uRenaming source target) :
    K1uSubstitution signature source target :=
  fun index => .variable (rho index)

def K1uSubstitution.identity
    {base : ReconstructibleTheory}
    (signature : K1uSignature base)
    (scope : Nat) : K1uSubstitution signature scope scope :=
  (K1uRenaming.identity scope).toSubstitution

def K1uSubstitution.lift
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {source target : Nat}
    (substitution : K1uSubstitution signature source target) :
    K1uSubstitution signature (source + 1) (target + 1)
  | ⟨0, _⟩ => .variable ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (substitution ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1uRenaming.weaken target)

mutual
  /-- Substitute in a universe type. -/
  def K1uRawType.substitute
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat}
      (substitution : K1uSubstitution signature source target) :
      K1uRawType signature source → K1uRawType signature target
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
    | .universe level => .universe level
    | .el code => .el (code.substitute substitution)

  /-- Substitute in a universe term. -/
  def K1uRawTerm.substitute
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat}
      (substitution : K1uSubstitution signature source target) :
      K1uRawTerm signature source → K1uRawTerm signature target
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
    | .quote code => .quote (code.substitute substitution)

  /-- Substitute in relation arguments. -/
  def K1uRelationArguments.substitute
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target arity : Nat}
      (substitution : K1uSubstitution signature source target) :
      K1uRelationArguments signature source arity →
        K1uRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.substitute substitution) (term.substitute substitution)
          (tail.substitute substitution)

  /-- Substitute in a polynomial code. -/
  def K1uPolynomialCode.substitute
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat}
      (substitution : K1uSubstitution signature source target) :
      K1uPolynomialCode signature source →
        K1uPolynomialCode signature target
    | .constant type => .constant (type.substitute substitution)
    | .recursive => .recursive
    | .sum left right =>
        .sum (left.substitute substitution) (right.substitute substitution)
    | .product domain body =>
        .product (domain.substitute substitution)
          (body.substitute substitution.lift)

  /-- Substitute in a canonical code without changing its tower path. -/
  def K1uCanonicalCode.substitute
      {base : ReconstructibleTheory}
      {signature : K1uSignature base}
      {source target : Nat} {level : TowerLevel}
      (substitution : K1uSubstitution signature source target) :
      K1uCanonicalCode signature source level →
        K1uCanonicalCode signature target level
    | .empty => .empty
    | .unit => .unit
    | .sum left right =>
        .sum (left.substitute substitution) (right.substitute substitution)
    | .pi domain codomain =>
        .pi (domain.substitute substitution)
          (codomain.substitute substitution.lift)
    | .sigma domain codomain =>
        .sigma (domain.substitute substitution)
          (codomain.substitute substitution.lift)
    | .identity domain left right =>
        .identity (domain.substitute substitution)
          (left.substitute substitution) (right.substitute substitution)
    | .lift lower code => .lift lower (code.substitute substitution)
    | .lowerUniverse lower => .lowerUniverse lower
end

def K1uSubstitution.instantiate
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {scope : Nat}
    (value : K1uRawTerm signature scope) :
    K1uSubstitution signature (scope + 1) scope
  | ⟨0, _⟩ => value
  | ⟨position + 1, bound⟩ =>
      .variable ⟨position, Nat.lt_of_succ_lt_succ bound⟩

def K1uSubstitution.instantiateTwo
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {scope : Nat}
    (previous newest : K1uRawTerm signature scope) :
    K1uSubstitution signature (scope + 2) scope
  | ⟨0, _⟩ => newest
  | ⟨1, _⟩ => previous
  | ⟨position + 2, bound⟩ =>
      .variable ⟨position,
        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)⟩

def K1uRawType.instantiate
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {scope : Nat}
    (body : K1uRawType signature (scope + 1))
    (value : K1uRawTerm signature scope) : K1uRawType signature scope :=
  body.substitute (K1uSubstitution.instantiate value)

def K1uRawTerm.instantiate
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {scope : Nat}
    (body : K1uRawTerm signature (scope + 1))
    (value : K1uRawTerm signature scope) : K1uRawTerm signature scope :=
  body.substitute (K1uSubstitution.instantiate value)

def K1uCanonicalCode.instantiate
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {scope : Nat} {level : TowerLevel}
    (body : K1uCanonicalCode signature (scope + 1) level)
    (value : K1uRawTerm signature scope) :
    K1uCanonicalCode signature scope level :=
  body.substitute (K1uSubstitution.instantiate value)

def K1uRawType.instantiateTwo
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {scope : Nat}
    (body : K1uRawType signature (scope + 2))
    (previous newest : K1uRawTerm signature scope) :
    K1uRawType signature scope :=
  body.substitute (K1uSubstitution.instantiateTwo previous newest)

namespace K1uContext

/-- Lookup is calculated from the retained context. -/
def lookup
    {base : ReconstructibleTheory}
    {signature : K1uSignature base} :
    {scope : Nat} → K1uContext signature scope →
      Fin scope → K1uRawType signature scope
  | _, .extend _prior latest, ⟨0, _⟩ =>
      latest.rename (K1uRenaming.weaken _)
  | _, .extend prior _, ⟨position + 1, bound⟩ =>
      (lookup prior ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1uRenaming.weaken _)

end K1uContext

@[simp] theorem K1uRawTerm.rename_variable
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {source target : Nat}
    (rho : K1uRenaming source target)
    (index : Fin source) :
    (K1uRawTerm.variable (signature := signature) index).rename rho =
      .variable (rho index) :=
  rfl

@[simp] theorem K1uRawTerm.substitute_variable
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    {source target : Nat}
    (substitution : K1uSubstitution signature source target)
    (index : Fin source) :
    (K1uRawTerm.variable (signature := signature) index).substitute substitution =
      substitution index :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRenaming.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawType.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawTerm.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRelationArguments.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uPolynomialCode.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCanonicalCode.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uPolynomialCode.action
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSubstitution.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawType.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawTerm.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRelationArguments.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uPolynomialCode.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCanonicalCode.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSubstitution.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSubstitution.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawType.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawTerm.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uCanonicalCode.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawType.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uContext.lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawTerm.rename_variable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRawTerm.substitute_variable
/- AXIOM_AUDIT_END -/
