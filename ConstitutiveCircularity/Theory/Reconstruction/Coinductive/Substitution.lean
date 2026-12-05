import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Context

/-!
# Renaming and substitution for `K₁∞`

Every operation traverses the whole extended syntax.  Coinductive symbols are
stable atoms; their carrier, step, seed and observed value are transported
structurally.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

abbrev K1InfinityRenaming (source target : Nat) : Type :=
  Fin source → Fin target

abbrev K1InfinitySubstitution
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base)
    (source target : Nat) : Type :=
  Fin source → K1InfinityRawTerm signature target

def K1InfinityRenaming.identity (scope : Nat) :
    K1InfinityRenaming scope scope :=
  fun index => index

def K1InfinityRenaming.compose
    {first middle last : Nat}
    (left : K1InfinityRenaming first middle)
    (right : K1InfinityRenaming middle last) :
    K1InfinityRenaming first last :=
  fun index => right (left index)

def K1InfinityRenaming.weaken (scope : Nat) :
    K1InfinityRenaming scope (scope + 1) :=
  fun index => index.succ

abbrev K1InfinityRenaming.lift
    {source target : Nat}
    (rho : K1InfinityRenaming source target) :
    K1InfinityRenaming (source + 1) (target + 1) :=
  K1pRenaming.lift rho

mutual
  def K1InfinityRawType.rename
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target : Nat}
      (rho : K1InfinityRenaming source target) :
      K1InfinityRawType signature source →
        K1InfinityRawType signature target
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
    | .nu symbol => .nu symbol

  def K1InfinityRawTerm.rename
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target : Nat}
      (rho : K1InfinityRenaming source target) :
      K1InfinityRawTerm signature source →
        K1InfinityRawTerm signature target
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
    | .wSup code layer => .wSup (code.rename rho) (layer.rename rho)
    | .polynomialMap code sourceType targetType function layer =>
        .polynomialMap (code.rename rho) (sourceType.rename rho)
          (targetType.rename rho) (function.rename rho) (layer.rename rho)
    | .wRec code motive step tree =>
        .wRec (code.rename rho) (motive.rename rho) (step.rename rho)
          (tree.rename rho)
    | .out symbol value => .out symbol (value.rename rho)
    | .coiter symbol carrier step seed =>
        .coiter symbol (carrier.rename rho) (step.rename rho) (seed.rename rho)

  def K1InfinityRelationArguments.rename
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target arity : Nat}
      (rho : K1InfinityRenaming source target) :
      K1InfinityRelationArguments signature source arity →
        K1InfinityRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.rename rho) (term.rename rho) (tail.rename rho)

  def K1InfinityPolynomialCode.rename
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target : Nat}
      (rho : K1InfinityRenaming source target) :
      K1InfinityPolynomialCode signature source →
        K1InfinityPolynomialCode signature target
    | .constant type => .constant (type.rename rho)
    | .recursive => .recursive
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .product domain body =>
        .product (domain.rename rho) (body.rename rho.lift)
end

def K1InfinityPolynomialCode.action
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (code : K1InfinityPolynomialCode signature scope)
    (recursiveCarrier : K1InfinityRawType signature scope) :
    K1InfinityRawType signature scope :=
  match code with
  | .constant type => type
  | .recursive => recursiveCarrier
  | .sum left right =>
      .sum (left.action recursiveCarrier) (right.action recursiveCarrier)
  | .product domain body =>
      .pi domain
        (body.action
          (recursiveCarrier.rename (K1InfinityRenaming.weaken scope)))

def K1InfinityRenaming.toSubstitution
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base}
    {source target : Nat}
    (rho : K1InfinityRenaming source target) :
    K1InfinitySubstitution signature source target :=
  fun index => .variable (rho index)

def K1InfinitySubstitution.identity
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) (scope : Nat) :
    K1InfinitySubstitution signature scope scope :=
  (K1InfinityRenaming.identity scope).toSubstitution

def K1InfinitySubstitution.lift
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base}
    {source target : Nat}
    (substitution : K1InfinitySubstitution signature source target) :
    K1InfinitySubstitution signature (source + 1) (target + 1)
  | ⟨0, _⟩ => .variable ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (substitution ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1InfinityRenaming.weaken target)

mutual
  def K1InfinityRawType.substitute
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target : Nat}
      (substitution : K1InfinitySubstitution signature source target) :
      K1InfinityRawType signature source →
        K1InfinityRawType signature target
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
    | .nu symbol => .nu symbol

  def K1InfinityRawTerm.substitute
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target : Nat}
      (substitution : K1InfinitySubstitution signature source target) :
      K1InfinityRawTerm signature source →
        K1InfinityRawTerm signature target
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
    | .out symbol value => .out symbol (value.substitute substitution)
    | .coiter symbol carrier step seed =>
        .coiter symbol (carrier.substitute substitution)
          (step.substitute substitution) (seed.substitute substitution)

  def K1InfinityRelationArguments.substitute
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target arity : Nat}
      (substitution : K1InfinitySubstitution signature source target) :
      K1InfinityRelationArguments signature source arity →
        K1InfinityRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.substitute substitution) (term.substitute substitution)
          (tail.substitute substitution)

  def K1InfinityPolynomialCode.substitute
      {base : ReconstructibleTheory}
      {signature : K1InfinitySignature base}
      {source target : Nat}
      (substitution : K1InfinitySubstitution signature source target) :
      K1InfinityPolynomialCode signature source →
        K1InfinityPolynomialCode signature target
    | .constant type => .constant (type.substitute substitution)
    | .recursive => .recursive
    | .sum left right =>
        .sum (left.substitute substitution) (right.substitute substitution)
    | .product domain body =>
        .product (domain.substitute substitution)
          (body.substitute substitution.lift)
end

def K1InfinitySubstitution.instantiate
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (value : K1InfinityRawTerm signature scope) :
    K1InfinitySubstitution signature (scope + 1) scope
  | ⟨0, _⟩ => value
  | ⟨position + 1, bound⟩ =>
      .variable ⟨position, Nat.lt_of_succ_lt_succ bound⟩

def K1InfinitySubstitution.instantiateTwo
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (previous newest : K1InfinityRawTerm signature scope) :
    K1InfinitySubstitution signature (scope + 2) scope
  | ⟨0, _⟩ => newest
  | ⟨1, _⟩ => previous
  | ⟨position + 2, bound⟩ =>
      .variable ⟨position,
        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)⟩

def K1InfinityRawType.instantiate
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (body : K1InfinityRawType signature (scope + 1))
    (value : K1InfinityRawTerm signature scope) :
    K1InfinityRawType signature scope :=
  body.substitute (K1InfinitySubstitution.instantiate value)

def K1InfinityRawTerm.instantiate
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (body : K1InfinityRawTerm signature (scope + 1))
    (value : K1InfinityRawTerm signature scope) :
    K1InfinityRawTerm signature scope :=
  body.substitute (K1InfinitySubstitution.instantiate value)

def K1InfinityRawType.instantiateTwo
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (body : K1InfinityRawType signature (scope + 2))
    (previous newest : K1InfinityRawTerm signature scope) :
    K1InfinityRawType signature scope :=
  body.substitute (K1InfinitySubstitution.instantiateTwo previous newest)

namespace K1InfinityContext

def lookup
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} :
    {scope : Nat} → K1InfinityContext signature scope →
      Fin scope → K1InfinityRawType signature scope
  | _, .extend _prior latest, ⟨0, _⟩ =>
      latest.rename (K1InfinityRenaming.weaken _)
  | _, .extend prior _, ⟨position + 1, bound⟩ =>
      (lookup prior ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (K1InfinityRenaming.weaken _)

end K1InfinityContext

@[simp] theorem K1InfinityRawTerm.rename_variable
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base}
    {source target : Nat}
    (rho : K1InfinityRenaming source target) (index : Fin source) :
    (K1InfinityRawTerm.variable (signature := signature) index).rename rho =
      .variable (rho index) :=
  rfl

@[simp] theorem K1InfinityRawTerm.substitute_variable
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base}
    {source target : Nat}
    (substitution : K1InfinitySubstitution signature source target)
    (index : Fin source) :
    (K1InfinityRawTerm.variable (signature := signature) index).substitute
      substitution = substitution index :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRenaming.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArguments.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.action
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArguments.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContext.lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.rename_variable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.substitute_variable
/- AXIOM_AUDIT_END -/
