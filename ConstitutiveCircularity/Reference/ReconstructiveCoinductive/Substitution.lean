import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.Context

/-!
# Renaming and substitution for `K₁∞`

Every operation traverses the whole extended syntax.  Coinductive symbols are
stable atoms; their carrier, step, seed and observed value are transported
structurally.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

abbrev ReferenceCoinductiveRenaming (source target : Nat) : Type :=
  Fin source → Fin target

abbrev ReferenceCoinductiveSubstitution
        (signature : ReferenceCoinductiveSignature)
    (source target : Nat) : Type :=
  Fin source → ReferenceCoinductiveTerm signature target

def ReferenceCoinductiveRenaming.identity (scope : Nat) :
    ReferenceCoinductiveRenaming scope scope :=
  fun index => index

def ReferenceCoinductiveRenaming.compose
    {first middle last : Nat}
    (left : ReferenceCoinductiveRenaming first middle)
    (right : ReferenceCoinductiveRenaming middle last) :
    ReferenceCoinductiveRenaming first last :=
  fun index => right (left index)

def ReferenceCoinductiveRenaming.weaken (scope : Nat) :
    ReferenceCoinductiveRenaming scope (scope + 1) :=
  fun index => index.succ

def ReferenceCoinductiveRenaming.lift
    {source target : Nat}
    (rho : ReferenceCoinductiveRenaming source target) :
    ReferenceCoinductiveRenaming (source + 1) (target + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (rho ⟨position, Nat.lt_of_succ_lt_succ bound⟩).succ

mutual
  def ReferenceCoinductiveType.rename
            {signature : ReferenceCoinductiveSignature}
      {source target : Nat}
      (rho : ReferenceCoinductiveRenaming source target) :
      ReferenceCoinductiveType signature source →
        ReferenceCoinductiveType signature target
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

  def ReferenceCoinductiveTerm.rename
            {signature : ReferenceCoinductiveSignature}
      {source target : Nat}
      (rho : ReferenceCoinductiveRenaming source target) :
      ReferenceCoinductiveTerm signature source →
        ReferenceCoinductiveTerm signature target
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

  def ReferenceCoinductiveRelationArguments.rename
            {signature : ReferenceCoinductiveSignature}
      {source target arity : Nat}
      (rho : ReferenceCoinductiveRenaming source target) :
      ReferenceCoinductiveRelationArguments signature source arity →
        ReferenceCoinductiveRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.rename rho) (term.rename rho) (tail.rename rho)

  def ReferenceCoinductivePolynomial.rename
            {signature : ReferenceCoinductiveSignature}
      {source target : Nat}
      (rho : ReferenceCoinductiveRenaming source target) :
      ReferenceCoinductivePolynomial signature source →
        ReferenceCoinductivePolynomial signature target
    | .constant type => .constant (type.rename rho)
    | .recursive => .recursive
    | .sum left right => .sum (left.rename rho) (right.rename rho)
    | .product domain body =>
        .product (domain.rename rho) (body.rename rho.lift)
end

def ReferenceCoinductivePolynomial.action
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (code : ReferenceCoinductivePolynomial signature scope)
    (recursiveCarrier : ReferenceCoinductiveType signature scope) :
    ReferenceCoinductiveType signature scope :=
  match code with
  | .constant type => type
  | .recursive => recursiveCarrier
  | .sum left right =>
      .sum (left.action recursiveCarrier) (right.action recursiveCarrier)
  | .product domain body =>
      .pi domain
        (body.action
          (recursiveCarrier.rename (ReferenceCoinductiveRenaming.weaken scope)))

def ReferenceCoinductiveRenaming.toSubstitution
        {signature : ReferenceCoinductiveSignature}
    {source target : Nat}
    (rho : ReferenceCoinductiveRenaming source target) :
    ReferenceCoinductiveSubstitution signature source target :=
  fun index => .variable (rho index)

def ReferenceCoinductiveSubstitution.identity
        (signature : ReferenceCoinductiveSignature) (scope : Nat) :
    ReferenceCoinductiveSubstitution signature scope scope :=
  (ReferenceCoinductiveRenaming.identity scope).toSubstitution

def ReferenceCoinductiveSubstitution.lift
        {signature : ReferenceCoinductiveSignature}
    {source target : Nat}
    (substitution : ReferenceCoinductiveSubstitution signature source target) :
    ReferenceCoinductiveSubstitution signature (source + 1) (target + 1)
  | ⟨0, _⟩ => .variable ⟨0, Nat.zero_lt_succ _⟩
  | ⟨position + 1, bound⟩ =>
      (substitution ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (ReferenceCoinductiveRenaming.weaken target)

mutual
  def ReferenceCoinductiveType.substitute
            {signature : ReferenceCoinductiveSignature}
      {source target : Nat}
      (substitution : ReferenceCoinductiveSubstitution signature source target) :
      ReferenceCoinductiveType signature source →
        ReferenceCoinductiveType signature target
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

  def ReferenceCoinductiveTerm.substitute
            {signature : ReferenceCoinductiveSignature}
      {source target : Nat}
      (substitution : ReferenceCoinductiveSubstitution signature source target) :
      ReferenceCoinductiveTerm signature source →
        ReferenceCoinductiveTerm signature target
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

  def ReferenceCoinductiveRelationArguments.substitute
            {signature : ReferenceCoinductiveSignature}
      {source target arity : Nat}
      (substitution : ReferenceCoinductiveSubstitution signature source target) :
      ReferenceCoinductiveRelationArguments signature source arity →
        ReferenceCoinductiveRelationArguments signature target arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (type.substitute substitution) (term.substitute substitution)
          (tail.substitute substitution)

  def ReferenceCoinductivePolynomial.substitute
            {signature : ReferenceCoinductiveSignature}
      {source target : Nat}
      (substitution : ReferenceCoinductiveSubstitution signature source target) :
      ReferenceCoinductivePolynomial signature source →
        ReferenceCoinductivePolynomial signature target
    | .constant type => .constant (type.substitute substitution)
    | .recursive => .recursive
    | .sum left right =>
        .sum (left.substitute substitution) (right.substitute substitution)
    | .product domain body =>
        .product (domain.substitute substitution)
          (body.substitute substitution.lift)
end

def ReferenceCoinductiveSubstitution.instantiate
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (value : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveSubstitution signature (scope + 1) scope
  | ⟨0, _⟩ => value
  | ⟨position + 1, bound⟩ =>
      .variable ⟨position, Nat.lt_of_succ_lt_succ bound⟩

def ReferenceCoinductiveSubstitution.instantiateTwo
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (previous newest : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveSubstitution signature (scope + 2) scope
  | ⟨0, _⟩ => newest
  | ⟨1, _⟩ => previous
  | ⟨position + 2, bound⟩ =>
      .variable ⟨position,
        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)⟩

def ReferenceCoinductiveType.instantiate
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (body : ReferenceCoinductiveType signature (scope + 1))
    (value : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveType signature scope :=
  body.substitute (ReferenceCoinductiveSubstitution.instantiate value)

def ReferenceCoinductiveTerm.instantiate
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (body : ReferenceCoinductiveTerm signature (scope + 1))
    (value : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveTerm signature scope :=
  body.substitute (ReferenceCoinductiveSubstitution.instantiate value)

def ReferenceCoinductiveType.instantiateTwo
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (body : ReferenceCoinductiveType signature (scope + 2))
    (previous newest : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveType signature scope :=
  body.substitute (ReferenceCoinductiveSubstitution.instantiateTwo previous newest)

namespace ReferenceCoinductiveContext

def lookup
        {signature : ReferenceCoinductiveSignature} :
    {scope : Nat} → ReferenceCoinductiveContext signature scope →
      Fin scope → ReferenceCoinductiveType signature scope
  | _, .extend _prior latest, ⟨0, _⟩ =>
      latest.rename (ReferenceCoinductiveRenaming.weaken _)
  | _, .extend prior _, ⟨position + 1, bound⟩ =>
      (lookup prior ⟨position, Nat.lt_of_succ_lt_succ bound⟩).rename
        (ReferenceCoinductiveRenaming.weaken _)

end ReferenceCoinductiveContext

@[simp] theorem ReferenceCoinductiveTerm.rename_variable
        {signature : ReferenceCoinductiveSignature}
    {source target : Nat}
    (rho : ReferenceCoinductiveRenaming source target) (index : Fin source) :
    (ReferenceCoinductiveTerm.variable (signature := signature) index).rename rho =
      .variable (rho index) :=
  rfl

@[simp] theorem ReferenceCoinductiveTerm.substitute_variable
        {signature : ReferenceCoinductiveSignature}
    {source target : Nat}
    (substitution : ReferenceCoinductiveSubstitution signature source target)
    (index : Fin source) :
    (ReferenceCoinductiveTerm.variable (signature := signature) index).substitute
      substitution = substitution index :=
  rfl

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRenaming
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveSubstitution
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRenaming.lift
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveType.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveTerm.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRelationArguments.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductivePolynomial.rename
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductivePolynomial.action
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveSubstitution.lift
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveType.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveTerm.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRelationArguments.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductivePolynomial.substitute
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveSubstitution.instantiate
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveSubstitution.instantiateTwo
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveType.instantiate
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveTerm.instantiate
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveType.instantiateTwo
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveContext.lookup
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveTerm.rename_variable
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveTerm.substitute_variable
/- AXIOM_AUDIT_END -/
