import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.StructuralLaws

/-!
# Structural embedding of `K1p` syntax into `K1Infinity`

The embedding traverses all four mutually generated source families.  It does
not use an opaque source wrapper, so an embedded object can occur under every
old constructor and alongside the new canonical-universe constructors.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

set_option linter.defProp false in
mutual
  /-- Embed every base type constructor structurally. -/
  def embedK1pInK1InfinityType
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {scope : Nat} :
      K1pRawType base.signature scope → K1InfinityRawType signature scope
    | .empty => .empty
    | .unit => .unit
    | .pi domain codomain =>
        .pi (embedK1pInK1InfinityType signature domain)
          (embedK1pInK1InfinityType signature codomain)
    | .sigma domain codomain =>
        .sigma (embedK1pInK1InfinityType signature domain)
          (embedK1pInK1InfinityType signature codomain)
    | .sum left right =>
        .sum (embedK1pInK1InfinityType signature left) (embedK1pInK1InfinityType signature right)
    | .identity type left right =>
        .identity (embedK1pInK1InfinityType signature type)
          (embedK1pInK1InfinityTerm signature left) (embedK1pInK1InfinityTerm signature right)
    | .relation symbol arguments =>
        .relation symbol (embedK1pInK1InfinityRelationArguments signature arguments)
    | .w code => .w (embedK1pInK1InfinityPolynomial signature code)

  /-- Embed every base term constructor structurally. -/
  def embedK1pInK1InfinityTerm
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {scope : Nat} :
      K1pRawTerm base.signature scope → K1InfinityRawTerm signature scope
    | .variable index => .variable index
    | .emptyElim motive absurd =>
        .emptyElim (embedK1pInK1InfinityType signature motive)
          (embedK1pInK1InfinityTerm signature absurd)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (embedK1pInK1InfinityType signature result)
          (embedK1pInK1InfinityTerm signature case)
          (embedK1pInK1InfinityTerm signature scrutinee)
    | .abstraction domain body =>
        .abstraction (embedK1pInK1InfinityType signature domain)
          (embedK1pInK1InfinityTerm signature body)
    | .application function argument =>
        .application (embedK1pInK1InfinityTerm signature function)
          (embedK1pInK1InfinityTerm signature argument)
    | .pair first second =>
        .pair (embedK1pInK1InfinityTerm signature first) (embedK1pInK1InfinityTerm signature second)
    | .first pair => .first (embedK1pInK1InfinityTerm signature pair)
    | .second pair => .second (embedK1pInK1InfinityTerm signature pair)
    | .left rightType value =>
        .left (embedK1pInK1InfinityType signature rightType)
          (embedK1pInK1InfinityTerm signature value)
    | .right leftType value =>
        .right (embedK1pInK1InfinityType signature leftType)
          (embedK1pInK1InfinityTerm signature value)
    | .sumElim result scrutinee leftCase rightCase =>
        .sumElim (embedK1pInK1InfinityType signature result)
          (embedK1pInK1InfinityTerm signature scrutinee)
          (embedK1pInK1InfinityTerm signature leftCase)
          (embedK1pInK1InfinityTerm signature rightCase)
    | .refl value => .refl (embedK1pInK1InfinityTerm signature value)
    | .identityElim motive reflexiveCase left right proof =>
        .identityElim (embedK1pInK1InfinityType signature motive)
          (embedK1pInK1InfinityTerm signature reflexiveCase)
          (embedK1pInK1InfinityTerm signature left) (embedK1pInK1InfinityTerm signature right)
          (embedK1pInK1InfinityTerm signature proof)
    | .wSup code layer =>
        .wSup (embedK1pInK1InfinityPolynomial signature code)
          (embedK1pInK1InfinityTerm signature layer)
    | .polynomialMap code sourceType targetType function layer =>
        .polynomialMap (embedK1pInK1InfinityPolynomial signature code)
          (embedK1pInK1InfinityType signature sourceType)
          (embedK1pInK1InfinityType signature targetType)
          (embedK1pInK1InfinityTerm signature function) (embedK1pInK1InfinityTerm signature layer)
    | .wRec code motive step tree =>
        .wRec (embedK1pInK1InfinityPolynomial signature code)
          (embedK1pInK1InfinityType signature motive) (embedK1pInK1InfinityTerm signature step)
          (embedK1pInK1InfinityTerm signature tree)

  /-- Embed exact relation arity and argument order. -/
  def embedK1pInK1InfinityRelationArguments
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {scope arity : Nat} :
      K1pRelationArguments base.signature scope arity →
        K1InfinityRelationArguments signature scope arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (embedK1pInK1InfinityType signature type) (embedK1pInK1InfinityTerm signature term)
          (embedK1pInK1InfinityRelationArguments signature tail)

  /-- Embed strictly positive polynomial codes structurally. -/
  def embedK1pInK1InfinityPolynomial
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {scope : Nat} :
      K1pPolynomialCode base.signature scope →
        K1InfinityPolynomialCode signature scope
    | .constant type => .constant (embedK1pInK1InfinityType signature type)
    | .recursive => .recursive
    | .sum left right =>
        .sum (embedK1pInK1InfinityPolynomial signature left)
          (embedK1pInK1InfinityPolynomial signature right)
    | .product domain body =>
        .product (embedK1pInK1InfinityType signature domain)
          (embedK1pInK1InfinityPolynomial signature body)
end

/-- Embed a context without changing its structural scope. -/
def embedK1pInK1InfinityContext
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) :
    {scope : Nat} → K1pContext base.signature scope → K1InfinityContext signature scope
  | _, .empty => .empty
  | _, .extend context type =>
      .extend (embedK1pInK1InfinityContext signature context) (embedK1pInK1InfinityType signature type)

/-- Embed every image of a simultaneous source substitution. -/
def embedK1pInK1InfinitySubstitution
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target) :
    K1InfinitySubstitution signature source target :=
  fun index => embedK1pInK1InfinityTerm signature (substitution index)

/-- The source and target weakenings are the same scope map.  This equation
keeps the provenance of the two object-language operations explicit instead
of relying on elaboration through their common function type. -/
theorem k1pRenaming_weaken_eq_k1InfinityRenaming_weaken (scope : Nat) :
    K1pRenaming.weaken scope = K1InfinityRenaming.weaken scope :=
  rfl

set_option linter.unusedSimpArgs false in
set_option linter.defProp false in
mutual
  /-- Embedding commutes with every renaming on types. -/
  def embedK1pInK1InfinityType_rename
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (type : K1pRawType base.signature source) :
      embedK1pInK1InfinityType signature (type.rename rho) =
        (embedK1pInK1InfinityType signature type).rename rho :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain | .sigma domain codomain => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho domain]
        rw [embedK1pInK1InfinityType_rename signature rho.lift codomain]
    | .sum left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho left]
        rw [embedK1pInK1InfinityType_rename signature rho right]
    | .identity type left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho type]
        rw [embedK1pInK1InfinityTerm_rename signature rho left]
        rw [embedK1pInK1InfinityTerm_rename signature rho right]
    | .relation _ arguments => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityRelationArguments_rename signature rho arguments]
    | .w code => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityPolynomial_rename signature rho code]

  /-- Embedding commutes with every renaming on terms. -/
  def embedK1pInK1InfinityTerm_rename
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (term : K1pRawTerm base.signature source) :
      embedK1pInK1InfinityTerm signature (term.rename rho) =
        (embedK1pInK1InfinityTerm signature term).rename rho :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho motive]
        rw [embedK1pInK1InfinityTerm_rename signature rho absurd]
    | .unitElim result case scrutinee => by
        simp only [K1pRawTerm.rename, embedK1pInK1InfinityTerm,
          K1InfinityRawTerm.rename]
        rw [embedK1pInK1InfinityType_rename signature rho result]
        rw [embedK1pInK1InfinityTerm_rename signature rho case]
        rw [embedK1pInK1InfinityTerm_rename signature rho scrutinee]
    | .abstraction domain body => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho domain]
        rw [embedK1pInK1InfinityTerm_rename signature rho.lift body]
    | .application function argument | .pair function argument => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityTerm_rename signature rho function]
        rw [embedK1pInK1InfinityTerm_rename signature rho argument]
    | .first pair | .second pair | .refl pair => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityTerm_rename signature rho pair]
    | .left type value | .right type value => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho type]
        rw [embedK1pInK1InfinityTerm_rename signature rho value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho result]
        rw [embedK1pInK1InfinityTerm_rename signature rho scrutinee]
        rw [embedK1pInK1InfinityTerm_rename signature rho.lift leftCase]
        rw [embedK1pInK1InfinityTerm_rename signature rho.lift rightCase]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho.lift.lift motive]
        rw [embedK1pInK1InfinityTerm_rename signature rho reflexiveCase]
        rw [embedK1pInK1InfinityTerm_rename signature rho left]
        rw [embedK1pInK1InfinityTerm_rename signature rho right]
        rw [embedK1pInK1InfinityTerm_rename signature rho proof]
    | .wSup code layer => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityPolynomial_rename signature rho code]
        rw [embedK1pInK1InfinityTerm_rename signature rho layer]
    | .polynomialMap code sourceType targetType function layer => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityPolynomial_rename signature rho code]
        rw [embedK1pInK1InfinityType_rename signature rho sourceType]
        rw [embedK1pInK1InfinityType_rename signature rho targetType]
        rw [embedK1pInK1InfinityTerm_rename signature rho function]
        rw [embedK1pInK1InfinityTerm_rename signature rho layer]
    | .wRec code motive step tree => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityPolynomial_rename signature rho code]
        rw [embedK1pInK1InfinityType_rename signature rho motive]
        rw [embedK1pInK1InfinityTerm_rename signature rho step]
        rw [embedK1pInK1InfinityTerm_rename signature rho tree]

  /-- Embedding commutes with renaming of relation arguments. -/
  def embedK1pInK1InfinityRelationArguments_rename
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {source target arity : Nat}
      (rho : K1pRenaming source target)
      (arguments : K1pRelationArguments base.signature source arity) :
      embedK1pInK1InfinityRelationArguments signature (arguments.rename rho) =
        (embedK1pInK1InfinityRelationArguments signature arguments).rename rho :=
    match arguments with
    | .nil => rfl
    | .cons type term tail => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho type]
        rw [embedK1pInK1InfinityTerm_rename signature rho term]
        rw [embedK1pInK1InfinityRelationArguments_rename signature rho tail]

  /-- Embedding commutes with renaming of polynomial codes. -/
  def embedK1pInK1InfinityPolynomial_rename
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (code : K1pPolynomialCode base.signature source) :
      embedK1pInK1InfinityPolynomial signature (code.rename rho) =
        (embedK1pInK1InfinityPolynomial signature code).rename rho :=
    match code with
    | .constant type => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho type]
    | .recursive => rfl
    | .sum left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityPolynomial_rename signature rho left]
        rw [embedK1pInK1InfinityPolynomial_rename signature rho right]
    | .product domain body => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1InfinityType, embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments, embedK1pInK1InfinityPolynomial, K1InfinityRawType.rename, K1InfinityRawTerm.rename, K1InfinityRelationArguments.rename, K1InfinityPolynomialCode.rename]
        rw [embedK1pInK1InfinityType_rename signature rho domain]
        rw [embedK1pInK1InfinityPolynomial_rename signature rho.lift body]
end

theorem embedK1pInK1InfinitySubstitution_lift_pointwise
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target)
    (index : Fin (source + 1)) :
    embedK1pInK1InfinitySubstitution signature substitution.lift index =
      (embedK1pInK1InfinitySubstitution signature substitution).lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact embedK1pInK1InfinityTerm_rename signature (K1pRenaming.weaken target)
        (substitution ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

theorem embedK1pInK1InfinitySubstitution_lift_lift_pointwise
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target)
    (index : Fin (source + 2)) :
    embedK1pInK1InfinitySubstitution signature substitution.lift.lift index =
      (embedK1pInK1InfinitySubstitution signature substitution).lift.lift index :=
  (embedK1pInK1InfinitySubstitution_lift_pointwise signature substitution.lift index).trans
    (K1InfinitySubstitution.lift_pointwise
      (embedK1pInK1InfinitySubstitution signature substitution.lift)
      (embedK1pInK1InfinitySubstitution signature substitution).lift
      (embedK1pInK1InfinitySubstitution_lift_pointwise signature substitution) index)

set_option linter.defProp false in
mutual
  /-- Structural embedding commutes with simultaneous substitution on types. -/
  def embedK1pInK1InfinityType_substitute
      {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (type : K1pRawType base.signature source) :
      embedK1pInK1InfinityType signature (type.substitute substitution) =
        (embedK1pInK1InfinityType signature type).substitute
          (embedK1pInK1InfinitySubstitution signature substitution) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain | .sigma domain codomain => by
        simp only [K1pRawType.substitute, K1InfinityRawType.substitute,
          embedK1pInK1InfinityType]
        rw [embedK1pInK1InfinityType_substitute signature substitution domain]
        rw [embedK1pInK1InfinityType_substitute signature substitution.lift codomain]
        apply congrArg _
        exact K1InfinityRawType.substitute_congr _ _
          (embedK1pInK1InfinitySubstitution_lift_pointwise signature substitution) _
    | .sum left right => by
        simp only [K1pRawType.substitute, K1InfinityRawType.substitute,
          embedK1pInK1InfinityType]
        rw [embedK1pInK1InfinityType_substitute signature substitution left]
        rw [embedK1pInK1InfinityType_substitute signature substitution right]
    | .identity type left right => by
        simp only [K1pRawType.substitute, K1InfinityRawType.substitute,
          embedK1pInK1InfinityType]
        rw [embedK1pInK1InfinityType_substitute signature substitution type]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution left]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution right]
    | .relation symbol arguments => by
        simp only [K1pRawType.substitute, K1InfinityRawType.substitute,
          embedK1pInK1InfinityType]
        rw [embedK1pInK1InfinityRelationArguments_substitute signature substitution
          arguments]
    | .w code => by
        simp only [K1pRawType.substitute, K1InfinityRawType.substitute,
          embedK1pInK1InfinityType]
        rw [embedK1pInK1InfinityPolynomial_substitute signature substitution code]

  /-- Structural embedding commutes with simultaneous substitution on terms. -/
  def embedK1pInK1InfinityTerm_substitute
      {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (term : K1pRawTerm base.signature source) :
      embedK1pInK1InfinityTerm signature (term.substitute substitution) =
        (embedK1pInK1InfinityTerm signature term).substitute
          (embedK1pInK1InfinitySubstitution signature substitution) :=
    match term with
    | .variable index => rfl
    | .emptyElim result absurd => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityType_substitute signature substitution result]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityType_substitute signature substitution result]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution case]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution scrutinee]
    | .abstraction domain body => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityType_substitute signature substitution domain]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution.lift body]
        apply congrArg _
        exact K1InfinityRawTerm.substitute_congr _ _
          (embedK1pInK1InfinitySubstitution_lift_pointwise signature substitution) _
    | .application function argument | .pair function argument => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution function]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution argument]
    | .first pair | .second pair | .refl pair => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution pair]
    | .left other value | .right other value => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityType_substitute signature substitution other]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityType_substitute signature substitution result]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution scrutinee]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution.lift leftCase]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution.lift rightCase]
        rw [K1InfinityRawTerm.substitute_congr _ _
          (embedK1pInK1InfinitySubstitution_lift_pointwise signature substitution)
          (embedK1pInK1InfinityTerm signature leftCase)]
        rw [K1InfinityRawTerm.substitute_congr _ _
          (embedK1pInK1InfinitySubstitution_lift_pointwise signature substitution)
          (embedK1pInK1InfinityTerm signature rightCase)]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityType_substitute signature substitution.lift.lift motive]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution reflexiveCase]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution left]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution right]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution proof]
        rw [K1InfinityRawType.substitute_congr _ _
          (embedK1pInK1InfinitySubstitution_lift_lift_pointwise signature substitution)
          (embedK1pInK1InfinityType signature motive)]
    | .wSup code layer => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityPolynomial_substitute signature substitution code]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution layer]
    | .polynomialMap code sourceType targetType function layer => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityPolynomial_substitute signature substitution code]
        rw [embedK1pInK1InfinityType_substitute signature substitution sourceType]
        rw [embedK1pInK1InfinityType_substitute signature substitution targetType]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution function]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution layer]
    | .wRec code result step tree => by
        simp only [K1pRawTerm.substitute, K1InfinityRawTerm.substitute,
          embedK1pInK1InfinityTerm]
        rw [embedK1pInK1InfinityPolynomial_substitute signature substitution code]
        rw [embedK1pInK1InfinityType_substitute signature substitution result]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution step]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution tree]

  /-- Structural embedding commutes with substitution of relation arguments. -/
  def embedK1pInK1InfinityRelationArguments_substitute
      {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
      {source target arity : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (arguments : K1pRelationArguments base.signature source arity) :
      embedK1pInK1InfinityRelationArguments signature
          (arguments.substitute substitution) =
        (embedK1pInK1InfinityRelationArguments signature arguments).substitute
          (embedK1pInK1InfinitySubstitution signature substitution) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail => by
        simp only [K1pRelationArguments.substitute,
          K1InfinityRelationArguments.substitute, embedK1pInK1InfinityRelationArguments]
        rw [embedK1pInK1InfinityType_substitute signature substitution type]
        rw [embedK1pInK1InfinityTerm_substitute signature substitution term]
        rw [embedK1pInK1InfinityRelationArguments_substitute signature substitution tail]

  /-- Structural embedding commutes with substitution of polynomial codes. -/
  def embedK1pInK1InfinityPolynomial_substitute
      {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (code : K1pPolynomialCode base.signature source) :
      embedK1pInK1InfinityPolynomial signature (code.substitute substitution) =
        (embedK1pInK1InfinityPolynomial signature code).substitute
          (embedK1pInK1InfinitySubstitution signature substitution) :=
    match code with
    | .constant type => by
        simp only [K1pPolynomialCode.substitute,
          K1InfinityPolynomialCode.substitute, embedK1pInK1InfinityPolynomial]
        rw [embedK1pInK1InfinityType_substitute signature substitution type]
    | .recursive => rfl
    | .sum left right => by
        simp only [K1pPolynomialCode.substitute,
          K1InfinityPolynomialCode.substitute, embedK1pInK1InfinityPolynomial]
        rw [embedK1pInK1InfinityPolynomial_substitute signature substitution left]
        rw [embedK1pInK1InfinityPolynomial_substitute signature substitution right]
    | .product domain body => by
        simp only [K1pPolynomialCode.substitute,
          K1InfinityPolynomialCode.substitute, embedK1pInK1InfinityPolynomial]
        rw [embedK1pInK1InfinityType_substitute signature substitution domain]
        rw [embedK1pInK1InfinityPolynomial_substitute signature substitution.lift body]
        apply congrArg _
        exact K1InfinityPolynomialCode.substitute_congr _ _
          (embedK1pInK1InfinitySubstitution_lift_pointwise signature substitution) _
end

/-- Embedding preserves one-step context extension definitionally. -/
theorem embedK1pInK1InfinityContext_append
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (type : K1pRawType base.signature scope) :
    embedK1pInK1InfinityContext signature (context.append type) =
      (embedK1pInK1InfinityContext signature context).append (embedK1pInK1InfinityType signature type) :=
  rfl

/-- Embedding preserves the exact type found at every context position. -/
theorem embedK1pInK1InfinityContext_lookup
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (index : Fin scope) :
    embedK1pInK1InfinityType signature (context.lookup index) =
      (embedK1pInK1InfinityContext signature context).lookup index := by
  induction context with
  | empty => exact Fin.elim0 index
  | @extend scope initial type inductionHypothesis =>
      rcases index with ⟨value, bound⟩
      cases value with
      | zero =>
          exact embedK1pInK1InfinityType_rename signature
            (K1pRenaming.weaken scope) type
      | succ value =>
          let previous : Fin scope :=
            ⟨value, Nat.lt_of_succ_lt_succ bound⟩
          exact
            (embedK1pInK1InfinityType_rename signature (K1pRenaming.weaken scope)
              (initial.lookup previous)).trans
              (congrArg
                (fun found => found.rename (K1InfinityRenaming.weaken scope))
                (inductionHypothesis previous))

theorem embedK1pInK1InfinitySubstitution_instantiate_pointwise
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (term : K1pRawTerm base.signature scope)
    (index : Fin (scope + 1)) :
    embedK1pInK1InfinitySubstitution signature (K1pSubstitution.instantiate term) index =
      K1InfinitySubstitution.instantiate (embedK1pInK1InfinityTerm signature term) index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

theorem embedK1pInK1InfinitySubstitution_instantiateTwo_pointwise
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (previous newest : K1pRawTerm base.signature scope)
    (index : Fin (scope + 2)) :
    embedK1pInK1InfinitySubstitution signature
        (K1pSubstitution.instantiateTwo previous newest) index =
      K1InfinitySubstitution.instantiateTwo (embedK1pInK1InfinityTerm signature previous)
        (embedK1pInK1InfinityTerm signature newest) index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value => cases value <;> rfl

/-- Embedding preserves instantiation by one received term. -/
theorem embedK1pInK1InfinityType_instantiate
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (type : K1pRawType base.signature (scope + 1))
    (term : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityType signature (type.instantiate term) =
      (embedK1pInK1InfinityType signature type).instantiate (embedK1pInK1InfinityTerm signature term) :=
  (embedK1pInK1InfinityType_substitute signature
    (K1pSubstitution.instantiate term) type).trans
      (K1InfinityRawType.substitute_congr _ _
        (embedK1pInK1InfinitySubstitution_instantiate_pointwise signature term) _)

theorem embedK1pInK1InfinityTerm_instantiate
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (body : K1pRawTerm base.signature (scope + 1))
    (term : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityTerm signature (body.instantiate term) =
      (embedK1pInK1InfinityTerm signature body).instantiate (embedK1pInK1InfinityTerm signature term) :=
  (embedK1pInK1InfinityTerm_substitute signature
    (K1pSubstitution.instantiate term) body).trans
      (K1InfinityRawTerm.substitute_congr _ _
        (embedK1pInK1InfinitySubstitution_instantiate_pointwise signature term) _)

theorem embedK1pInK1InfinityType_instantiateTwo
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (type : K1pRawType base.signature (scope + 2))
    (previous newest : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityType signature (type.instantiateTwo previous newest) =
      (embedK1pInK1InfinityType signature type).instantiateTwo
        (embedK1pInK1InfinityTerm signature previous) (embedK1pInK1InfinityTerm signature newest) :=
  (embedK1pInK1InfinityType_substitute signature
    (K1pSubstitution.instantiateTwo previous newest) type).trans
      (K1InfinityRawType.substitute_congr _ _
        (embedK1pInK1InfinitySubstitution_instantiateTwo_pointwise signature
          previous newest) _)

/-- Embedding preserves the action calculated by every polynomial code. -/
theorem embedK1pInK1InfinityPolynomial_action
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (code : K1pPolynomialCode base.signature scope)
    (type : K1pRawType base.signature scope) :
    embedK1pInK1InfinityType signature (code.action type) =
      (embedK1pInK1InfinityPolynomial signature code).action (embedK1pInK1InfinityType signature type) :=
  match code with
  | .constant constant => rfl
  | .recursive => rfl
  | .sum left right => by
      simp only [K1pPolynomialCode.action, K1InfinityPolynomialCode.action,
        embedK1pInK1InfinityType, embedK1pInK1InfinityPolynomial]
      rw [embedK1pInK1InfinityPolynomial_action signature left type]
      rw [embedK1pInK1InfinityPolynomial_action signature right type]
  | .product domain body => by
      simp only [K1pPolynomialCode.action, K1InfinityPolynomialCode.action,
        embedK1pInK1InfinityType, embedK1pInK1InfinityPolynomial]
      rw [embedK1pInK1InfinityPolynomial_action signature body
        (type.rename (K1pRenaming.weaken scope))]
      rw [embedK1pInK1InfinityType_rename signature (K1pRenaming.weaken scope) type]
      rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinitySubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityTerm_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRelationArguments_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityPolynomial_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pRenaming_weaken_eq_k1InfinityRenaming_weaken
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinitySubstitution_lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinitySubstitution_lift_lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityTerm_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRelationArguments_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityPolynomial_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityContext_append
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityContext_lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinitySubstitution_instantiate_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinitySubstitution_instantiateTwo_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityType_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityTerm_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityType_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityPolynomial_action
/- AXIOM_AUDIT_END -/
