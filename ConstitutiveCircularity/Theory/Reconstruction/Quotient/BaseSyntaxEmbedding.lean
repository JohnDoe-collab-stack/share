import ConstitutiveCircularity.Theory.Reconstruction.Quotient.StructuralLaws

/-!
# Structural embedding of `K1p` syntax into `K1q`

The embedding traverses all four mutually generated source families.  It does
not use an opaque source wrapper, so an embedded object can occur under every
old constructor and alongside the new quotient constructors.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

set_option linter.defProp false in
mutual
  /-- Embed every base type constructor structurally. -/
  def embedK1pType
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {scope : Nat} :
      K1pRawType base.signature scope → K1qRawType signature scope
    | .empty => .empty
    | .unit => .unit
    | .pi domain codomain =>
        .pi (embedK1pType signature domain)
          (embedK1pType signature codomain)
    | .sigma domain codomain =>
        .sigma (embedK1pType signature domain)
          (embedK1pType signature codomain)
    | .sum left right =>
        .sum (embedK1pType signature left) (embedK1pType signature right)
    | .identity type left right =>
        .identity (embedK1pType signature type)
          (embedK1pTerm signature left) (embedK1pTerm signature right)
    | .relation symbol arguments =>
        .relation symbol (embedK1pRelationArguments signature arguments)
    | .w code => .w (embedK1pPolynomial signature code)

  /-- Embed every base term constructor structurally. -/
  def embedK1pTerm
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {scope : Nat} :
      K1pRawTerm base.signature scope → K1qRawTerm signature scope
    | .variable index => .variable index
    | .emptyElim motive absurd =>
        .emptyElim (embedK1pType signature motive)
          (embedK1pTerm signature absurd)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (embedK1pType signature result)
          (embedK1pTerm signature case) (embedK1pTerm signature scrutinee)
    | .abstraction domain body =>
        .abstraction (embedK1pType signature domain)
          (embedK1pTerm signature body)
    | .application function argument =>
        .application (embedK1pTerm signature function)
          (embedK1pTerm signature argument)
    | .pair first second =>
        .pair (embedK1pTerm signature first) (embedK1pTerm signature second)
    | .first pair => .first (embedK1pTerm signature pair)
    | .second pair => .second (embedK1pTerm signature pair)
    | .left rightType value =>
        .left (embedK1pType signature rightType)
          (embedK1pTerm signature value)
    | .right leftType value =>
        .right (embedK1pType signature leftType)
          (embedK1pTerm signature value)
    | .sumElim result scrutinee leftCase rightCase =>
        .sumElim (embedK1pType signature result)
          (embedK1pTerm signature scrutinee)
          (embedK1pTerm signature leftCase)
          (embedK1pTerm signature rightCase)
    | .refl value => .refl (embedK1pTerm signature value)
    | .identityElim motive reflexiveCase left right proof =>
        .identityElim (embedK1pType signature motive)
          (embedK1pTerm signature reflexiveCase)
          (embedK1pTerm signature left) (embedK1pTerm signature right)
          (embedK1pTerm signature proof)
    | .wSup code layer =>
        .wSup (embedK1pPolynomial signature code)
          (embedK1pTerm signature layer)
    | .polynomialMap code sourceType targetType function layer =>
        .polynomialMap (embedK1pPolynomial signature code)
          (embedK1pType signature sourceType)
          (embedK1pType signature targetType)
          (embedK1pTerm signature function) (embedK1pTerm signature layer)
    | .wRec code motive step tree =>
        .wRec (embedK1pPolynomial signature code)
          (embedK1pType signature motive) (embedK1pTerm signature step)
          (embedK1pTerm signature tree)

  /-- Embed exact relation arity and argument order. -/
  def embedK1pRelationArguments
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {scope arity : Nat} :
      K1pRelationArguments base.signature scope arity →
        K1qRelationArguments signature scope arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (embedK1pType signature type) (embedK1pTerm signature term)
          (embedK1pRelationArguments signature tail)

  /-- Embed strictly positive polynomial codes structurally. -/
  def embedK1pPolynomial
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {scope : Nat} :
      K1pPolynomialCode base.signature scope →
        K1qPolynomialCode signature scope
    | .constant type => .constant (embedK1pType signature type)
    | .recursive => .recursive
    | .sum left right =>
        .sum (embedK1pPolynomial signature left)
          (embedK1pPolynomial signature right)
    | .product domain body =>
        .product (embedK1pType signature domain)
          (embedK1pPolynomial signature body)
end

/-- Embed a context without changing its structural scope. -/
def embedK1pContext
    {base : ReconstructibleTheory}
    (signature : K1qSignature base) :
    {scope : Nat} → K1pContext base.signature scope → K1qContext signature scope
  | _, .empty => .empty
  | _, .extend context type =>
      .extend (embedK1pContext signature context) (embedK1pType signature type)

/-- Embed every image of a simultaneous source substitution. -/
def embedK1pSubstitution
    {base : ReconstructibleTheory}
    (signature : K1qSignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target) :
    K1qSubstitution signature source target :=
  fun index => embedK1pTerm signature (substitution index)

/-- The source and target weakenings are the same scope map.  This equation
keeps the provenance of the two object-language operations explicit instead
of relying on elaboration through their common function type. -/
theorem k1pRenaming_weaken_eq_k1qRenaming_weaken (scope : Nat) :
    K1pRenaming.weaken scope = K1qRenaming.weaken scope :=
  rfl

set_option linter.unusedSimpArgs false in
set_option linter.defProp false in
mutual
  /-- Embedding commutes with every renaming on types. -/
  def embedK1pType_rename
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (type : K1pRawType base.signature source) :
      embedK1pType signature (type.rename rho) =
        (embedK1pType signature type).rename rho :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain | .sigma domain codomain => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho domain]
        rw [embedK1pType_rename signature rho.lift codomain]
    | .sum left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho left]
        rw [embedK1pType_rename signature rho right]
    | .identity type left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho type]
        rw [embedK1pTerm_rename signature rho left]
        rw [embedK1pTerm_rename signature rho right]
    | .relation _ arguments => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pRelationArguments_rename signature rho arguments]
    | .w code => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pPolynomial_rename signature rho code]

  /-- Embedding commutes with every renaming on terms. -/
  def embedK1pTerm_rename
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (term : K1pRawTerm base.signature source) :
      embedK1pTerm signature (term.rename rho) =
        (embedK1pTerm signature term).rename rho :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho motive]
        rw [embedK1pTerm_rename signature rho absurd]
    | .unitElim result case scrutinee => by
        simp only [K1pRawTerm.rename, embedK1pTerm, K1qRawTerm.rename]
        rw [embedK1pType_rename signature rho result]
        rw [embedK1pTerm_rename signature rho case]
        rw [embedK1pTerm_rename signature rho scrutinee]
    | .abstraction domain body => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho domain]
        rw [embedK1pTerm_rename signature rho.lift body]
    | .application function argument | .pair function argument => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pTerm_rename signature rho function]
        rw [embedK1pTerm_rename signature rho argument]
    | .first pair | .second pair | .refl pair => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pTerm_rename signature rho pair]
    | .left type value | .right type value => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho type]
        rw [embedK1pTerm_rename signature rho value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho result]
        rw [embedK1pTerm_rename signature rho scrutinee]
        rw [embedK1pTerm_rename signature rho.lift leftCase]
        rw [embedK1pTerm_rename signature rho.lift rightCase]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho.lift.lift motive]
        rw [embedK1pTerm_rename signature rho reflexiveCase]
        rw [embedK1pTerm_rename signature rho left]
        rw [embedK1pTerm_rename signature rho right]
        rw [embedK1pTerm_rename signature rho proof]
    | .wSup code layer => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pPolynomial_rename signature rho code]
        rw [embedK1pTerm_rename signature rho layer]
    | .polynomialMap code sourceType targetType function layer => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pPolynomial_rename signature rho code]
        rw [embedK1pType_rename signature rho sourceType]
        rw [embedK1pType_rename signature rho targetType]
        rw [embedK1pTerm_rename signature rho function]
        rw [embedK1pTerm_rename signature rho layer]
    | .wRec code motive step tree => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pPolynomial_rename signature rho code]
        rw [embedK1pType_rename signature rho motive]
        rw [embedK1pTerm_rename signature rho step]
        rw [embedK1pTerm_rename signature rho tree]

  /-- Embedding commutes with renaming of relation arguments. -/
  def embedK1pRelationArguments_rename
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {source target arity : Nat}
      (rho : K1pRenaming source target)
      (arguments : K1pRelationArguments base.signature source arity) :
      embedK1pRelationArguments signature (arguments.rename rho) =
        (embedK1pRelationArguments signature arguments).rename rho :=
    match arguments with
    | .nil => rfl
    | .cons type term tail => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho type]
        rw [embedK1pTerm_rename signature rho term]
        rw [embedK1pRelationArguments_rename signature rho tail]

  /-- Embedding commutes with renaming of polynomial codes. -/
  def embedK1pPolynomial_rename
      {base : ReconstructibleTheory}
      (signature : K1qSignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (code : K1pPolynomialCode base.signature source) :
      embedK1pPolynomial signature (code.rename rho) =
        (embedK1pPolynomial signature code).rename rho :=
    match code with
    | .constant type => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho type]
    | .recursive => rfl
    | .sum left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pPolynomial_rename signature rho left]
        rw [embedK1pPolynomial_rename signature rho right]
    | .product domain body => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pType, embedK1pTerm, embedK1pRelationArguments, embedK1pPolynomial, K1qRawType.rename, K1qRawTerm.rename, K1qRelationArguments.rename, K1qPolynomialCode.rename]
        rw [embedK1pType_rename signature rho domain]
        rw [embedK1pPolynomial_rename signature rho.lift body]
end

theorem embedK1pSubstitution_lift_pointwise
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target)
    (index : Fin (source + 1)) :
    embedK1pSubstitution signature substitution.lift index =
      (embedK1pSubstitution signature substitution).lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact embedK1pTerm_rename signature (K1pRenaming.weaken target)
        (substitution ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

theorem embedK1pSubstitution_lift_lift_pointwise
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target)
    (index : Fin (source + 2)) :
    embedK1pSubstitution signature substitution.lift.lift index =
      (embedK1pSubstitution signature substitution).lift.lift index :=
  (embedK1pSubstitution_lift_pointwise signature substitution.lift index).trans
    (K1qSubstitution.lift_pointwise
      (embedK1pSubstitution signature substitution.lift)
      (embedK1pSubstitution signature substitution).lift
      (embedK1pSubstitution_lift_pointwise signature substitution) index)

set_option linter.defProp false in
mutual
  /-- Structural embedding commutes with simultaneous substitution on types. -/
  def embedK1pType_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (type : K1pRawType base.signature source) :
      embedK1pType signature (type.substitute substitution) =
        (embedK1pType signature type).substitute
          (embedK1pSubstitution signature substitution) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain | .sigma domain codomain => by
        simp only [K1pRawType.substitute, K1qRawType.substitute,
          embedK1pType]
        rw [embedK1pType_substitute signature substitution domain]
        rw [embedK1pType_substitute signature substitution.lift codomain]
        apply congrArg _
        exact K1qRawType.substitute_congr _ _
          (embedK1pSubstitution_lift_pointwise signature substitution) _
    | .sum left right => by
        simp only [K1pRawType.substitute, K1qRawType.substitute,
          embedK1pType]
        rw [embedK1pType_substitute signature substitution left]
        rw [embedK1pType_substitute signature substitution right]
    | .identity type left right => by
        simp only [K1pRawType.substitute, K1qRawType.substitute,
          embedK1pType]
        rw [embedK1pType_substitute signature substitution type]
        rw [embedK1pTerm_substitute signature substitution left]
        rw [embedK1pTerm_substitute signature substitution right]
    | .relation symbol arguments => by
        simp only [K1pRawType.substitute, K1qRawType.substitute,
          embedK1pType]
        rw [embedK1pRelationArguments_substitute signature substitution
          arguments]
    | .w code => by
        simp only [K1pRawType.substitute, K1qRawType.substitute,
          embedK1pType]
        rw [embedK1pPolynomial_substitute signature substitution code]

  /-- Structural embedding commutes with simultaneous substitution on terms. -/
  def embedK1pTerm_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (term : K1pRawTerm base.signature source) :
      embedK1pTerm signature (term.substitute substitution) =
        (embedK1pTerm signature term).substitute
          (embedK1pSubstitution signature substitution) :=
    match term with
    | .variable index => rfl
    | .emptyElim result absurd => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pType_substitute signature substitution result]
        rw [embedK1pTerm_substitute signature substitution absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pType_substitute signature substitution result]
        rw [embedK1pTerm_substitute signature substitution case]
        rw [embedK1pTerm_substitute signature substitution scrutinee]
    | .abstraction domain body => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pType_substitute signature substitution domain]
        rw [embedK1pTerm_substitute signature substitution.lift body]
        apply congrArg _
        exact K1qRawTerm.substitute_congr _ _
          (embedK1pSubstitution_lift_pointwise signature substitution) _
    | .application function argument | .pair function argument => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pTerm_substitute signature substitution function]
        rw [embedK1pTerm_substitute signature substitution argument]
    | .first pair | .second pair | .refl pair => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pTerm_substitute signature substitution pair]
    | .left other value | .right other value => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pType_substitute signature substitution other]
        rw [embedK1pTerm_substitute signature substitution value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pType_substitute signature substitution result]
        rw [embedK1pTerm_substitute signature substitution scrutinee]
        rw [embedK1pTerm_substitute signature substitution.lift leftCase]
        rw [embedK1pTerm_substitute signature substitution.lift rightCase]
        rw [K1qRawTerm.substitute_congr _ _
          (embedK1pSubstitution_lift_pointwise signature substitution)
          (embedK1pTerm signature leftCase)]
        rw [K1qRawTerm.substitute_congr _ _
          (embedK1pSubstitution_lift_pointwise signature substitution)
          (embedK1pTerm signature rightCase)]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pType_substitute signature substitution.lift.lift motive]
        rw [embedK1pTerm_substitute signature substitution reflexiveCase]
        rw [embedK1pTerm_substitute signature substitution left]
        rw [embedK1pTerm_substitute signature substitution right]
        rw [embedK1pTerm_substitute signature substitution proof]
        rw [K1qRawType.substitute_congr _ _
          (embedK1pSubstitution_lift_lift_pointwise signature substitution)
          (embedK1pType signature motive)]
    | .wSup code layer => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pPolynomial_substitute signature substitution code]
        rw [embedK1pTerm_substitute signature substitution layer]
    | .polynomialMap code sourceType targetType function layer => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pPolynomial_substitute signature substitution code]
        rw [embedK1pType_substitute signature substitution sourceType]
        rw [embedK1pType_substitute signature substitution targetType]
        rw [embedK1pTerm_substitute signature substitution function]
        rw [embedK1pTerm_substitute signature substitution layer]
    | .wRec code result step tree => by
        simp only [K1pRawTerm.substitute, K1qRawTerm.substitute,
          embedK1pTerm]
        rw [embedK1pPolynomial_substitute signature substitution code]
        rw [embedK1pType_substitute signature substitution result]
        rw [embedK1pTerm_substitute signature substitution step]
        rw [embedK1pTerm_substitute signature substitution tree]

  /-- Structural embedding commutes with substitution of relation arguments. -/
  def embedK1pRelationArguments_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target arity : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (arguments : K1pRelationArguments base.signature source arity) :
      embedK1pRelationArguments signature
          (arguments.substitute substitution) =
        (embedK1pRelationArguments signature arguments).substitute
          (embedK1pSubstitution signature substitution) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail => by
        simp only [K1pRelationArguments.substitute,
          K1qRelationArguments.substitute, embedK1pRelationArguments]
        rw [embedK1pType_substitute signature substitution type]
        rw [embedK1pTerm_substitute signature substitution term]
        rw [embedK1pRelationArguments_substitute signature substitution tail]

  /-- Structural embedding commutes with substitution of polynomial codes. -/
  def embedK1pPolynomial_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (code : K1pPolynomialCode base.signature source) :
      embedK1pPolynomial signature (code.substitute substitution) =
        (embedK1pPolynomial signature code).substitute
          (embedK1pSubstitution signature substitution) :=
    match code with
    | .constant type => by
        simp only [K1pPolynomialCode.substitute,
          K1qPolynomialCode.substitute, embedK1pPolynomial]
        rw [embedK1pType_substitute signature substitution type]
    | .recursive => rfl
    | .sum left right => by
        simp only [K1pPolynomialCode.substitute,
          K1qPolynomialCode.substitute, embedK1pPolynomial]
        rw [embedK1pPolynomial_substitute signature substitution left]
        rw [embedK1pPolynomial_substitute signature substitution right]
    | .product domain body => by
        simp only [K1pPolynomialCode.substitute,
          K1qPolynomialCode.substitute, embedK1pPolynomial]
        rw [embedK1pType_substitute signature substitution domain]
        rw [embedK1pPolynomial_substitute signature substitution.lift body]
        apply congrArg _
        exact K1qPolynomialCode.substitute_congr _ _
          (embedK1pSubstitution_lift_pointwise signature substitution) _
end

/-- Embedding preserves one-step context extension definitionally. -/
theorem embedK1pContext_append
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (type : K1pRawType base.signature scope) :
    embedK1pContext signature (context.append type) =
      (embedK1pContext signature context).append (embedK1pType signature type) :=
  rfl

/-- Embedding preserves the exact type found at every context position. -/
theorem embedK1pContext_lookup
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (index : Fin scope) :
    embedK1pType signature (context.lookup index) =
      (embedK1pContext signature context).lookup index := by
  induction context with
  | empty => exact Fin.elim0 index
  | @extend scope initial type inductionHypothesis =>
      rcases index with ⟨value, bound⟩
      cases value with
      | zero =>
          exact embedK1pType_rename signature
            (K1pRenaming.weaken scope) type
      | succ value =>
          let previous : Fin scope :=
            ⟨value, Nat.lt_of_succ_lt_succ bound⟩
          exact
            (embedK1pType_rename signature (K1pRenaming.weaken scope)
              (initial.lookup previous)).trans
              (congrArg
                (fun found => found.rename (K1qRenaming.weaken scope))
                (inductionHypothesis previous))

theorem embedK1pSubstitution_instantiate_pointwise
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (term : K1pRawTerm base.signature scope)
    (index : Fin (scope + 1)) :
    embedK1pSubstitution signature (K1pSubstitution.instantiate term) index =
      K1qSubstitution.instantiate (embedK1pTerm signature term) index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

theorem embedK1pSubstitution_instantiateTwo_pointwise
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (previous newest : K1pRawTerm base.signature scope)
    (index : Fin (scope + 2)) :
    embedK1pSubstitution signature
        (K1pSubstitution.instantiateTwo previous newest) index =
      K1qSubstitution.instantiateTwo (embedK1pTerm signature previous)
        (embedK1pTerm signature newest) index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value => cases value <;> rfl

/-- Embedding preserves instantiation by one received term. -/
theorem embedK1pType_instantiate
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (type : K1pRawType base.signature (scope + 1))
    (term : K1pRawTerm base.signature scope) :
    embedK1pType signature (type.instantiate term) =
      (embedK1pType signature type).instantiate (embedK1pTerm signature term) :=
  (embedK1pType_substitute signature
    (K1pSubstitution.instantiate term) type).trans
      (K1qRawType.substitute_congr _ _
        (embedK1pSubstitution_instantiate_pointwise signature term) _)

theorem embedK1pTerm_instantiate
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (body : K1pRawTerm base.signature (scope + 1))
    (term : K1pRawTerm base.signature scope) :
    embedK1pTerm signature (body.instantiate term) =
      (embedK1pTerm signature body).instantiate (embedK1pTerm signature term) :=
  (embedK1pTerm_substitute signature
    (K1pSubstitution.instantiate term) body).trans
      (K1qRawTerm.substitute_congr _ _
        (embedK1pSubstitution_instantiate_pointwise signature term) _)

theorem embedK1pType_instantiateTwo
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (type : K1pRawType base.signature (scope + 2))
    (previous newest : K1pRawTerm base.signature scope) :
    embedK1pType signature (type.instantiateTwo previous newest) =
      (embedK1pType signature type).instantiateTwo
        (embedK1pTerm signature previous) (embedK1pTerm signature newest) :=
  (embedK1pType_substitute signature
    (K1pSubstitution.instantiateTwo previous newest) type).trans
      (K1qRawType.substitute_congr _ _
        (embedK1pSubstitution_instantiateTwo_pointwise signature
          previous newest) _)

/-- Embedding preserves the action calculated by every polynomial code. -/
theorem embedK1pPolynomial_action
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (code : K1pPolynomialCode base.signature scope)
    (type : K1pRawType base.signature scope) :
    embedK1pType signature (code.action type) =
      (embedK1pPolynomial signature code).action (embedK1pType signature type) :=
  match code with
  | .constant constant => rfl
  | .recursive => rfl
  | .sum left right => by
      simp only [K1pPolynomialCode.action, K1qPolynomialCode.action,
        embedK1pType, embedK1pPolynomial]
      rw [embedK1pPolynomial_action signature left type]
      rw [embedK1pPolynomial_action signature right type]
  | .product domain body => by
      simp only [K1pPolynomialCode.action, K1qPolynomialCode.action,
        embedK1pType, embedK1pPolynomial]
      rw [embedK1pPolynomial_action signature body
        (type.rename (K1pRenaming.weaken scope))]
      rw [embedK1pType_rename signature (K1pRenaming.weaken scope) type]
      rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pContext
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pTerm_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pRelationArguments_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pPolynomial_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pRenaming_weaken_eq_k1qRenaming_weaken
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pSubstitution_lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pSubstitution_lift_lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pTerm_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pRelationArguments_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pPolynomial_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pContext_append
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pContext_lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pSubstitution_instantiate_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pSubstitution_instantiateTwo_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pType_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pTerm_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pType_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pPolynomial_action
/- AXIOM_AUDIT_END -/
