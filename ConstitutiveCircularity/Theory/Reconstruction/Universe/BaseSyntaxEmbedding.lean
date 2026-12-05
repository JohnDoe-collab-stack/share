import ConstitutiveCircularity.Theory.Reconstruction.Universe.StructuralLaws

/-!
# Structural embedding of `K1p` syntax into `K1u`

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
  def embedK1pInK1uType
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {scope : Nat} :
      K1pRawType base.signature scope → K1uRawType signature scope
    | .empty => .empty
    | .unit => .unit
    | .pi domain codomain =>
        .pi (embedK1pInK1uType signature domain)
          (embedK1pInK1uType signature codomain)
    | .sigma domain codomain =>
        .sigma (embedK1pInK1uType signature domain)
          (embedK1pInK1uType signature codomain)
    | .sum left right =>
        .sum (embedK1pInK1uType signature left) (embedK1pInK1uType signature right)
    | .identity type left right =>
        .identity (embedK1pInK1uType signature type)
          (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
    | .relation symbol arguments =>
        .relation symbol (embedK1pInK1uRelationArguments signature arguments)
    | .w code => .w (embedK1pInK1uPolynomial signature code)

  /-- Embed every base term constructor structurally. -/
  def embedK1pInK1uTerm
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {scope : Nat} :
      K1pRawTerm base.signature scope → K1uRawTerm signature scope
    | .variable index => .variable index
    | .emptyElim motive absurd =>
        .emptyElim (embedK1pInK1uType signature motive)
          (embedK1pInK1uTerm signature absurd)
    | .unitIntro => .unitIntro
    | .unitElim result case scrutinee =>
        .unitElim (embedK1pInK1uType signature result)
          (embedK1pInK1uTerm signature case)
          (embedK1pInK1uTerm signature scrutinee)
    | .abstraction domain body =>
        .abstraction (embedK1pInK1uType signature domain)
          (embedK1pInK1uTerm signature body)
    | .application function argument =>
        .application (embedK1pInK1uTerm signature function)
          (embedK1pInK1uTerm signature argument)
    | .pair first second =>
        .pair (embedK1pInK1uTerm signature first) (embedK1pInK1uTerm signature second)
    | .first pair => .first (embedK1pInK1uTerm signature pair)
    | .second pair => .second (embedK1pInK1uTerm signature pair)
    | .left rightType value =>
        .left (embedK1pInK1uType signature rightType)
          (embedK1pInK1uTerm signature value)
    | .right leftType value =>
        .right (embedK1pInK1uType signature leftType)
          (embedK1pInK1uTerm signature value)
    | .sumElim result scrutinee leftCase rightCase =>
        .sumElim (embedK1pInK1uType signature result)
          (embedK1pInK1uTerm signature scrutinee)
          (embedK1pInK1uTerm signature leftCase)
          (embedK1pInK1uTerm signature rightCase)
    | .refl value => .refl (embedK1pInK1uTerm signature value)
    | .identityElim motive reflexiveCase left right proof =>
        .identityElim (embedK1pInK1uType signature motive)
          (embedK1pInK1uTerm signature reflexiveCase)
          (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
          (embedK1pInK1uTerm signature proof)
    | .wSup code layer =>
        .wSup (embedK1pInK1uPolynomial signature code)
          (embedK1pInK1uTerm signature layer)
    | .polynomialMap code sourceType targetType function layer =>
        .polynomialMap (embedK1pInK1uPolynomial signature code)
          (embedK1pInK1uType signature sourceType)
          (embedK1pInK1uType signature targetType)
          (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature layer)
    | .wRec code motive step tree =>
        .wRec (embedK1pInK1uPolynomial signature code)
          (embedK1pInK1uType signature motive) (embedK1pInK1uTerm signature step)
          (embedK1pInK1uTerm signature tree)

  /-- Embed exact relation arity and argument order. -/
  def embedK1pInK1uRelationArguments
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {scope arity : Nat} :
      K1pRelationArguments base.signature scope arity →
        K1uRelationArguments signature scope arity
    | .nil => .nil
    | .cons type term tail =>
        .cons (embedK1pInK1uType signature type) (embedK1pInK1uTerm signature term)
          (embedK1pInK1uRelationArguments signature tail)

  /-- Embed strictly positive polynomial codes structurally. -/
  def embedK1pInK1uPolynomial
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {scope : Nat} :
      K1pPolynomialCode base.signature scope →
        K1uPolynomialCode signature scope
    | .constant type => .constant (embedK1pInK1uType signature type)
    | .recursive => .recursive
    | .sum left right =>
        .sum (embedK1pInK1uPolynomial signature left)
          (embedK1pInK1uPolynomial signature right)
    | .product domain body =>
        .product (embedK1pInK1uType signature domain)
          (embedK1pInK1uPolynomial signature body)
end

/-- Embed a context without changing its structural scope. -/
def embedK1pInK1uContext
    {base : ReconstructibleTheory}
    (signature : K1uSignature base) :
    {scope : Nat} → K1pContext base.signature scope → K1uContext signature scope
  | _, .empty => .empty
  | _, .extend context type =>
      .extend (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)

/-- Embed every image of a simultaneous source substitution. -/
def embedK1pInK1uSubstitution
    {base : ReconstructibleTheory}
    (signature : K1uSignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target) :
    K1uSubstitution signature source target :=
  fun index => embedK1pInK1uTerm signature (substitution index)

/-- The source and target weakenings are the same scope map.  This equation
keeps the provenance of the two object-language operations explicit instead
of relying on elaboration through their common function type. -/
theorem k1pRenaming_weaken_eq_k1uRenaming_weaken (scope : Nat) :
    K1pRenaming.weaken scope = K1uRenaming.weaken scope :=
  rfl

set_option linter.unusedSimpArgs false in
set_option linter.defProp false in
mutual
  /-- Embedding commutes with every renaming on types. -/
  def embedK1pInK1uType_rename
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (type : K1pRawType base.signature source) :
      embedK1pInK1uType signature (type.rename rho) =
        (embedK1pInK1uType signature type).rename rho :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain | .sigma domain codomain => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho domain]
        rw [embedK1pInK1uType_rename signature rho.lift codomain]
    | .sum left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho left]
        rw [embedK1pInK1uType_rename signature rho right]
    | .identity type left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho type]
        rw [embedK1pInK1uTerm_rename signature rho left]
        rw [embedK1pInK1uTerm_rename signature rho right]
    | .relation _ arguments => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uRelationArguments_rename signature rho arguments]
    | .w code => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uPolynomial_rename signature rho code]

  /-- Embedding commutes with every renaming on terms. -/
  def embedK1pInK1uTerm_rename
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (term : K1pRawTerm base.signature source) :
      embedK1pInK1uTerm signature (term.rename rho) =
        (embedK1pInK1uTerm signature term).rename rho :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho motive]
        rw [embedK1pInK1uTerm_rename signature rho absurd]
    | .unitElim result case scrutinee => by
        simp only [K1pRawTerm.rename, embedK1pInK1uTerm,
          K1uRawTerm.rename]
        rw [embedK1pInK1uType_rename signature rho result]
        rw [embedK1pInK1uTerm_rename signature rho case]
        rw [embedK1pInK1uTerm_rename signature rho scrutinee]
    | .abstraction domain body => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho domain]
        rw [embedK1pInK1uTerm_rename signature rho.lift body]
    | .application function argument | .pair function argument => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uTerm_rename signature rho function]
        rw [embedK1pInK1uTerm_rename signature rho argument]
    | .first pair | .second pair | .refl pair => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uTerm_rename signature rho pair]
    | .left type value | .right type value => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho type]
        rw [embedK1pInK1uTerm_rename signature rho value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho result]
        rw [embedK1pInK1uTerm_rename signature rho scrutinee]
        rw [embedK1pInK1uTerm_rename signature rho.lift leftCase]
        rw [embedK1pInK1uTerm_rename signature rho.lift rightCase]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho.lift.lift motive]
        rw [embedK1pInK1uTerm_rename signature rho reflexiveCase]
        rw [embedK1pInK1uTerm_rename signature rho left]
        rw [embedK1pInK1uTerm_rename signature rho right]
        rw [embedK1pInK1uTerm_rename signature rho proof]
    | .wSup code layer => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uPolynomial_rename signature rho code]
        rw [embedK1pInK1uTerm_rename signature rho layer]
    | .polynomialMap code sourceType targetType function layer => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uPolynomial_rename signature rho code]
        rw [embedK1pInK1uType_rename signature rho sourceType]
        rw [embedK1pInK1uType_rename signature rho targetType]
        rw [embedK1pInK1uTerm_rename signature rho function]
        rw [embedK1pInK1uTerm_rename signature rho layer]
    | .wRec code motive step tree => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uPolynomial_rename signature rho code]
        rw [embedK1pInK1uType_rename signature rho motive]
        rw [embedK1pInK1uTerm_rename signature rho step]
        rw [embedK1pInK1uTerm_rename signature rho tree]

  /-- Embedding commutes with renaming of relation arguments. -/
  def embedK1pInK1uRelationArguments_rename
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {source target arity : Nat}
      (rho : K1pRenaming source target)
      (arguments : K1pRelationArguments base.signature source arity) :
      embedK1pInK1uRelationArguments signature (arguments.rename rho) =
        (embedK1pInK1uRelationArguments signature arguments).rename rho :=
    match arguments with
    | .nil => rfl
    | .cons type term tail => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho type]
        rw [embedK1pInK1uTerm_rename signature rho term]
        rw [embedK1pInK1uRelationArguments_rename signature rho tail]

  /-- Embedding commutes with renaming of polynomial codes. -/
  def embedK1pInK1uPolynomial_rename
      {base : ReconstructibleTheory}
      (signature : K1uSignature base)
      {source target : Nat}
      (rho : K1pRenaming source target)
      (code : K1pPolynomialCode base.signature source) :
      embedK1pInK1uPolynomial signature (code.rename rho) =
        (embedK1pInK1uPolynomial signature code).rename rho :=
    match code with
    | .constant type => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho type]
    | .recursive => rfl
    | .sum left right => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uPolynomial_rename signature rho left]
        rw [embedK1pInK1uPolynomial_rename signature rho right]
    | .product domain body => by
        simp only [K1pRawType.rename, K1pRawTerm.rename, K1pRelationArguments.rename, K1pPolynomialCode.rename, embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial, K1uRawType.rename, K1uRawTerm.rename, K1uRelationArguments.rename, K1uPolynomialCode.rename]
        rw [embedK1pInK1uType_rename signature rho domain]
        rw [embedK1pInK1uPolynomial_rename signature rho.lift body]
end

theorem embedK1pInK1uSubstitution_lift_pointwise
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target)
    (index : Fin (source + 1)) :
    embedK1pInK1uSubstitution signature substitution.lift index =
      (embedK1pInK1uSubstitution signature substitution).lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact embedK1pInK1uTerm_rename signature (K1pRenaming.weaken target)
        (substitution ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

theorem embedK1pInK1uSubstitution_lift_lift_pointwise
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {source target : Nat}
    (substitution : K1pSubstitution base.signature source target)
    (index : Fin (source + 2)) :
    embedK1pInK1uSubstitution signature substitution.lift.lift index =
      (embedK1pInK1uSubstitution signature substitution).lift.lift index :=
  (embedK1pInK1uSubstitution_lift_pointwise signature substitution.lift index).trans
    (K1uSubstitution.lift_pointwise
      (embedK1pInK1uSubstitution signature substitution.lift)
      (embedK1pInK1uSubstitution signature substitution).lift
      (embedK1pInK1uSubstitution_lift_pointwise signature substitution) index)

set_option linter.defProp false in
mutual
  /-- Structural embedding commutes with simultaneous substitution on types. -/
  def embedK1pInK1uType_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (type : K1pRawType base.signature source) :
      embedK1pInK1uType signature (type.substitute substitution) =
        (embedK1pInK1uType signature type).substitute
          (embedK1pInK1uSubstitution signature substitution) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain | .sigma domain codomain => by
        simp only [K1pRawType.substitute, K1uRawType.substitute,
          embedK1pInK1uType]
        rw [embedK1pInK1uType_substitute signature substitution domain]
        rw [embedK1pInK1uType_substitute signature substitution.lift codomain]
        apply congrArg _
        exact K1uRawType.substitute_congr _ _
          (embedK1pInK1uSubstitution_lift_pointwise signature substitution) _
    | .sum left right => by
        simp only [K1pRawType.substitute, K1uRawType.substitute,
          embedK1pInK1uType]
        rw [embedK1pInK1uType_substitute signature substitution left]
        rw [embedK1pInK1uType_substitute signature substitution right]
    | .identity type left right => by
        simp only [K1pRawType.substitute, K1uRawType.substitute,
          embedK1pInK1uType]
        rw [embedK1pInK1uType_substitute signature substitution type]
        rw [embedK1pInK1uTerm_substitute signature substitution left]
        rw [embedK1pInK1uTerm_substitute signature substitution right]
    | .relation symbol arguments => by
        simp only [K1pRawType.substitute, K1uRawType.substitute,
          embedK1pInK1uType]
        rw [embedK1pInK1uRelationArguments_substitute signature substitution
          arguments]
    | .w code => by
        simp only [K1pRawType.substitute, K1uRawType.substitute,
          embedK1pInK1uType]
        rw [embedK1pInK1uPolynomial_substitute signature substitution code]

  /-- Structural embedding commutes with simultaneous substitution on terms. -/
  def embedK1pInK1uTerm_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (term : K1pRawTerm base.signature source) :
      embedK1pInK1uTerm signature (term.substitute substitution) =
        (embedK1pInK1uTerm signature term).substitute
          (embedK1pInK1uSubstitution signature substitution) :=
    match term with
    | .variable index => rfl
    | .emptyElim result absurd => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uType_substitute signature substitution result]
        rw [embedK1pInK1uTerm_substitute signature substitution absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uType_substitute signature substitution result]
        rw [embedK1pInK1uTerm_substitute signature substitution case]
        rw [embedK1pInK1uTerm_substitute signature substitution scrutinee]
    | .abstraction domain body => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uType_substitute signature substitution domain]
        rw [embedK1pInK1uTerm_substitute signature substitution.lift body]
        apply congrArg _
        exact K1uRawTerm.substitute_congr _ _
          (embedK1pInK1uSubstitution_lift_pointwise signature substitution) _
    | .application function argument | .pair function argument => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uTerm_substitute signature substitution function]
        rw [embedK1pInK1uTerm_substitute signature substitution argument]
    | .first pair | .second pair | .refl pair => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uTerm_substitute signature substitution pair]
    | .left other value | .right other value => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uType_substitute signature substitution other]
        rw [embedK1pInK1uTerm_substitute signature substitution value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uType_substitute signature substitution result]
        rw [embedK1pInK1uTerm_substitute signature substitution scrutinee]
        rw [embedK1pInK1uTerm_substitute signature substitution.lift leftCase]
        rw [embedK1pInK1uTerm_substitute signature substitution.lift rightCase]
        rw [K1uRawTerm.substitute_congr _ _
          (embedK1pInK1uSubstitution_lift_pointwise signature substitution)
          (embedK1pInK1uTerm signature leftCase)]
        rw [K1uRawTerm.substitute_congr _ _
          (embedK1pInK1uSubstitution_lift_pointwise signature substitution)
          (embedK1pInK1uTerm signature rightCase)]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uType_substitute signature substitution.lift.lift motive]
        rw [embedK1pInK1uTerm_substitute signature substitution reflexiveCase]
        rw [embedK1pInK1uTerm_substitute signature substitution left]
        rw [embedK1pInK1uTerm_substitute signature substitution right]
        rw [embedK1pInK1uTerm_substitute signature substitution proof]
        rw [K1uRawType.substitute_congr _ _
          (embedK1pInK1uSubstitution_lift_lift_pointwise signature substitution)
          (embedK1pInK1uType signature motive)]
    | .wSup code layer => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uPolynomial_substitute signature substitution code]
        rw [embedK1pInK1uTerm_substitute signature substitution layer]
    | .polynomialMap code sourceType targetType function layer => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uPolynomial_substitute signature substitution code]
        rw [embedK1pInK1uType_substitute signature substitution sourceType]
        rw [embedK1pInK1uType_substitute signature substitution targetType]
        rw [embedK1pInK1uTerm_substitute signature substitution function]
        rw [embedK1pInK1uTerm_substitute signature substitution layer]
    | .wRec code result step tree => by
        simp only [K1pRawTerm.substitute, K1uRawTerm.substitute,
          embedK1pInK1uTerm]
        rw [embedK1pInK1uPolynomial_substitute signature substitution code]
        rw [embedK1pInK1uType_substitute signature substitution result]
        rw [embedK1pInK1uTerm_substitute signature substitution step]
        rw [embedK1pInK1uTerm_substitute signature substitution tree]

  /-- Structural embedding commutes with substitution of relation arguments. -/
  def embedK1pInK1uRelationArguments_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target arity : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (arguments : K1pRelationArguments base.signature source arity) :
      embedK1pInK1uRelationArguments signature
          (arguments.substitute substitution) =
        (embedK1pInK1uRelationArguments signature arguments).substitute
          (embedK1pInK1uSubstitution signature substitution) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail => by
        simp only [K1pRelationArguments.substitute,
          K1uRelationArguments.substitute, embedK1pInK1uRelationArguments]
        rw [embedK1pInK1uType_substitute signature substitution type]
        rw [embedK1pInK1uTerm_substitute signature substitution term]
        rw [embedK1pInK1uRelationArguments_substitute signature substitution tail]

  /-- Structural embedding commutes with substitution of polynomial codes. -/
  def embedK1pInK1uPolynomial_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat}
      (substitution : K1pSubstitution base.signature source target)
      (code : K1pPolynomialCode base.signature source) :
      embedK1pInK1uPolynomial signature (code.substitute substitution) =
        (embedK1pInK1uPolynomial signature code).substitute
          (embedK1pInK1uSubstitution signature substitution) :=
    match code with
    | .constant type => by
        simp only [K1pPolynomialCode.substitute,
          K1uPolynomialCode.substitute, embedK1pInK1uPolynomial]
        rw [embedK1pInK1uType_substitute signature substitution type]
    | .recursive => rfl
    | .sum left right => by
        simp only [K1pPolynomialCode.substitute,
          K1uPolynomialCode.substitute, embedK1pInK1uPolynomial]
        rw [embedK1pInK1uPolynomial_substitute signature substitution left]
        rw [embedK1pInK1uPolynomial_substitute signature substitution right]
    | .product domain body => by
        simp only [K1pPolynomialCode.substitute,
          K1uPolynomialCode.substitute, embedK1pInK1uPolynomial]
        rw [embedK1pInK1uType_substitute signature substitution domain]
        rw [embedK1pInK1uPolynomial_substitute signature substitution.lift body]
        apply congrArg _
        exact K1uPolynomialCode.substitute_congr _ _
          (embedK1pInK1uSubstitution_lift_pointwise signature substitution) _
end

/-- Embedding preserves one-step context extension definitionally. -/
theorem embedK1pInK1uContext_append
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (type : K1pRawType base.signature scope) :
    embedK1pInK1uContext signature (context.append type) =
      (embedK1pInK1uContext signature context).append (embedK1pInK1uType signature type) :=
  rfl

/-- Embedding preserves the exact type found at every context position. -/
theorem embedK1pInK1uContext_lookup
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (index : Fin scope) :
    embedK1pInK1uType signature (context.lookup index) =
      (embedK1pInK1uContext signature context).lookup index := by
  induction context with
  | empty => exact Fin.elim0 index
  | @extend scope initial type inductionHypothesis =>
      rcases index with ⟨value, bound⟩
      cases value with
      | zero =>
          exact embedK1pInK1uType_rename signature
            (K1pRenaming.weaken scope) type
      | succ value =>
          let previous : Fin scope :=
            ⟨value, Nat.lt_of_succ_lt_succ bound⟩
          exact
            (embedK1pInK1uType_rename signature (K1pRenaming.weaken scope)
              (initial.lookup previous)).trans
              (congrArg
                (fun found => found.rename (K1uRenaming.weaken scope))
                (inductionHypothesis previous))

theorem embedK1pInK1uSubstitution_instantiate_pointwise
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (term : K1pRawTerm base.signature scope)
    (index : Fin (scope + 1)) :
    embedK1pInK1uSubstitution signature (K1pSubstitution.instantiate term) index =
      K1uSubstitution.instantiate (embedK1pInK1uTerm signature term) index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

theorem embedK1pInK1uSubstitution_instantiateTwo_pointwise
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (previous newest : K1pRawTerm base.signature scope)
    (index : Fin (scope + 2)) :
    embedK1pInK1uSubstitution signature
        (K1pSubstitution.instantiateTwo previous newest) index =
      K1uSubstitution.instantiateTwo (embedK1pInK1uTerm signature previous)
        (embedK1pInK1uTerm signature newest) index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value => cases value <;> rfl

/-- Embedding preserves instantiation by one received term. -/
theorem embedK1pInK1uType_instantiate
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (type : K1pRawType base.signature (scope + 1))
    (term : K1pRawTerm base.signature scope) :
    embedK1pInK1uType signature (type.instantiate term) =
      (embedK1pInK1uType signature type).instantiate (embedK1pInK1uTerm signature term) :=
  (embedK1pInK1uType_substitute signature
    (K1pSubstitution.instantiate term) type).trans
      (K1uRawType.substitute_congr _ _
        (embedK1pInK1uSubstitution_instantiate_pointwise signature term) _)

theorem embedK1pInK1uTerm_instantiate
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (body : K1pRawTerm base.signature (scope + 1))
    (term : K1pRawTerm base.signature scope) :
    embedK1pInK1uTerm signature (body.instantiate term) =
      (embedK1pInK1uTerm signature body).instantiate (embedK1pInK1uTerm signature term) :=
  (embedK1pInK1uTerm_substitute signature
    (K1pSubstitution.instantiate term) body).trans
      (K1uRawTerm.substitute_congr _ _
        (embedK1pInK1uSubstitution_instantiate_pointwise signature term) _)

theorem embedK1pInK1uType_instantiateTwo
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (type : K1pRawType base.signature (scope + 2))
    (previous newest : K1pRawTerm base.signature scope) :
    embedK1pInK1uType signature (type.instantiateTwo previous newest) =
      (embedK1pInK1uType signature type).instantiateTwo
        (embedK1pInK1uTerm signature previous) (embedK1pInK1uTerm signature newest) :=
  (embedK1pInK1uType_substitute signature
    (K1pSubstitution.instantiateTwo previous newest) type).trans
      (K1uRawType.substitute_congr _ _
        (embedK1pInK1uSubstitution_instantiateTwo_pointwise signature
          previous newest) _)

/-- Embedding preserves the action calculated by every polynomial code. -/
theorem embedK1pInK1uPolynomial_action
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (code : K1pPolynomialCode base.signature scope)
    (type : K1pRawType base.signature scope) :
    embedK1pInK1uType signature (code.action type) =
      (embedK1pInK1uPolynomial signature code).action (embedK1pInK1uType signature type) :=
  match code with
  | .constant constant => rfl
  | .recursive => rfl
  | .sum left right => by
      simp only [K1pPolynomialCode.action, K1uPolynomialCode.action,
        embedK1pInK1uType, embedK1pInK1uPolynomial]
      rw [embedK1pInK1uPolynomial_action signature left type]
      rw [embedK1pInK1uPolynomial_action signature right type]
  | .product domain body => by
      simp only [K1pPolynomialCode.action, K1uPolynomialCode.action,
        embedK1pInK1uType, embedK1pInK1uPolynomial]
      rw [embedK1pInK1uPolynomial_action signature body
        (type.rename (K1pRenaming.weaken scope))]
      rw [embedK1pInK1uType_rename signature (K1pRenaming.weaken scope) type]
      rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uTerm_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRelationArguments_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uPolynomial_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pRenaming_weaken_eq_k1uRenaming_weaken
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uSubstitution_lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uSubstitution_lift_lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uTerm_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRelationArguments_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uPolynomial_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uContext_append
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uContext_lookup
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uSubstitution_instantiate_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uSubstitution_instantiateTwo_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uType_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uTerm_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uType_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uPolynomial_action
/- AXIOM_AUDIT_END -/
