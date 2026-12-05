import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.BaseSyntaxEmbedding

/-!
# Positive classification of the inherited `K₁ᵖ` image

Projection is total as an `Option`.  Every inherited formation is traversed;
`ν`, `out` and `coiter` return `none`.  No coinductive formation is assigned a
default base meaning.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

mutual
  def projectK1InfinityTypeToK1p
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) :
      {scope : Nat} → K1InfinityRawType signature scope →
        Option (K1pRawType base.signature scope)
    | _, .empty => some .empty
    | _, .unit => some .unit
    | _, .pi domain codomain => do
        let domain' ← projectK1InfinityTypeToK1p signature domain
        let codomain' ← projectK1InfinityTypeToK1p signature codomain
        pure (.pi domain' codomain')
    | _, .sigma domain codomain => do
        let domain' ← projectK1InfinityTypeToK1p signature domain
        let codomain' ← projectK1InfinityTypeToK1p signature codomain
        pure (.sigma domain' codomain')
    | _, .sum left right => do
        let left' ← projectK1InfinityTypeToK1p signature left
        let right' ← projectK1InfinityTypeToK1p signature right
        pure (.sum left' right')
    | _, .identity type left right => do
        let type' ← projectK1InfinityTypeToK1p signature type
        let left' ← projectK1InfinityTermToK1p signature left
        let right' ← projectK1InfinityTermToK1p signature right
        pure (.identity type' left' right')
    | _, .relation symbol arguments => do
        let arguments' ←
          projectK1InfinityRelationArgumentsToK1p signature arguments
        pure (.relation symbol arguments')
    | _, .w code => do
        let code' ← projectK1InfinityPolynomialToK1p signature code
        pure (.w code')
    | _, .nu _ => none

  def projectK1InfinityTermToK1p
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) :
      {scope : Nat} → K1InfinityRawTerm signature scope →
        Option (K1pRawTerm base.signature scope)
    | _, .variable index => some (.variable index)
    | _, .emptyElim motive absurd => do
        let motive' ← projectK1InfinityTypeToK1p signature motive
        let absurd' ← projectK1InfinityTermToK1p signature absurd
        pure (.emptyElim motive' absurd')
    | _, .unitIntro => some .unitIntro
    | _, .unitElim result case scrutinee => do
        let result' ← projectK1InfinityTypeToK1p signature result
        let case' ← projectK1InfinityTermToK1p signature case
        let scrutinee' ← projectK1InfinityTermToK1p signature scrutinee
        pure (.unitElim result' case' scrutinee')
    | _, .abstraction domain body => do
        let domain' ← projectK1InfinityTypeToK1p signature domain
        let body' ← projectK1InfinityTermToK1p signature body
        pure (.abstraction domain' body')
    | _, .application function argument => do
        let function' ← projectK1InfinityTermToK1p signature function
        let argument' ← projectK1InfinityTermToK1p signature argument
        pure (.application function' argument')
    | _, .pair first second => do
        let first' ← projectK1InfinityTermToK1p signature first
        let second' ← projectK1InfinityTermToK1p signature second
        pure (.pair first' second')
    | _, .first pair => do
        let pair' ← projectK1InfinityTermToK1p signature pair
        pure (.first pair')
    | _, .second pair => do
        let pair' ← projectK1InfinityTermToK1p signature pair
        pure (.second pair')
    | _, .left rightType value => do
        let rightType' ← projectK1InfinityTypeToK1p signature rightType
        let value' ← projectK1InfinityTermToK1p signature value
        pure (.left rightType' value')
    | _, .right leftType value => do
        let leftType' ← projectK1InfinityTypeToK1p signature leftType
        let value' ← projectK1InfinityTermToK1p signature value
        pure (.right leftType' value')
    | _, .sumElim result scrutinee leftCase rightCase => do
        let result' ← projectK1InfinityTypeToK1p signature result
        let scrutinee' ← projectK1InfinityTermToK1p signature scrutinee
        let leftCase' ← projectK1InfinityTermToK1p signature leftCase
        let rightCase' ← projectK1InfinityTermToK1p signature rightCase
        pure (.sumElim result' scrutinee' leftCase' rightCase')
    | _, .refl value => do
        let value' ← projectK1InfinityTermToK1p signature value
        pure (.refl value')
    | _, .identityElim motive reflexiveCase left right proof => do
        let motive' ← projectK1InfinityTypeToK1p signature motive
        let reflexiveCase' ←
          projectK1InfinityTermToK1p signature reflexiveCase
        let left' ← projectK1InfinityTermToK1p signature left
        let right' ← projectK1InfinityTermToK1p signature right
        let proof' ← projectK1InfinityTermToK1p signature proof
        pure (.identityElim motive' reflexiveCase' left' right' proof')
    | _, .wSup code layer => do
        let code' ← projectK1InfinityPolynomialToK1p signature code
        let layer' ← projectK1InfinityTermToK1p signature layer
        pure (.wSup code' layer')
    | _, .polynomialMap code sourceType targetType function layer => do
        let code' ← projectK1InfinityPolynomialToK1p signature code
        let sourceType' ← projectK1InfinityTypeToK1p signature sourceType
        let targetType' ← projectK1InfinityTypeToK1p signature targetType
        let function' ← projectK1InfinityTermToK1p signature function
        let layer' ← projectK1InfinityTermToK1p signature layer
        pure (.polynomialMap code' sourceType' targetType' function' layer')
    | _, .wRec code motive step tree => do
        let code' ← projectK1InfinityPolynomialToK1p signature code
        let motive' ← projectK1InfinityTypeToK1p signature motive
        let step' ← projectK1InfinityTermToK1p signature step
        let tree' ← projectK1InfinityTermToK1p signature tree
        pure (.wRec code' motive' step' tree')
    | _, .out _ _ => none
    | _, .coiter _ _ _ _ => none

  def projectK1InfinityRelationArgumentsToK1p
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) :
      {scope arity : Nat} →
        K1InfinityRelationArguments signature scope arity →
        Option (K1pRelationArguments base.signature scope arity)
    | _, _, .nil => some .nil
    | _, _, .cons type term tail => do
        let type' ← projectK1InfinityTypeToK1p signature type
        let term' ← projectK1InfinityTermToK1p signature term
        let tail' ← projectK1InfinityRelationArgumentsToK1p signature tail
        pure (.cons type' term' tail')

  def projectK1InfinityPolynomialToK1p
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) :
      {scope : Nat} → K1InfinityPolynomialCode signature scope →
        Option (K1pPolynomialCode base.signature scope)
    | _, .constant type => do
        let type' ← projectK1InfinityTypeToK1p signature type
        pure (.constant type')
    | _, .recursive => some .recursive
    | _, .sum left right => do
        let left' ← projectK1InfinityPolynomialToK1p signature left
        let right' ← projectK1InfinityPolynomialToK1p signature right
        pure (.sum left' right')
    | _, .product domain body => do
        let domain' ← projectK1InfinityTypeToK1p signature domain
        let body' ← projectK1InfinityPolynomialToK1p signature body
        pure (.product domain' body')
end

def projectK1InfinityContextToK1p
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) :
    {scope : Nat} → K1InfinityContext signature scope →
      Option (K1pContext base.signature scope)
  | _, .empty => some .empty
  | _, .extend context type => do
      let context' ← projectK1InfinityContextToK1p signature context
      let type' ← projectK1InfinityTypeToK1p signature type
      pure (.extend context' type')

set_option linter.defProp false in
mutual
  def project_embed_k1p_type
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) {scope : Nat}
      (type : K1pRawType base.signature scope) :
      projectK1InfinityTypeToK1p signature
        (embedK1pInK1InfinityType signature type) = some type :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain | .sigma domain codomain | .sum domain codomain => by
        simp only [embedK1pInK1InfinityType,
          projectK1InfinityTypeToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature domain]
        rw [project_embed_k1p_type signature codomain]
        rfl
    | .identity type left right => by
        simp only [embedK1pInK1InfinityType,
          projectK1InfinityTypeToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature type]
        rw [project_embed_k1p_term signature left]
        rw [project_embed_k1p_term signature right]
        rfl
    | .relation _ arguments => by
        simp only [embedK1pInK1InfinityType,
          projectK1InfinityTypeToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_relation_arguments signature arguments]
        rfl
    | .w code => by
        simp only [embedK1pInK1InfinityType,
          projectK1InfinityTypeToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_polynomial signature code]
        rfl

  def project_embed_k1p_term
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) {scope : Nat}
      (term : K1pRawTerm base.signature scope) :
      projectK1InfinityTermToK1p signature
        (embedK1pInK1InfinityTerm signature term) = some term :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature motive]
        rw [project_embed_k1p_term signature absurd]
        rfl
    | .unitElim result case scrutinee => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature result]
        rw [project_embed_k1p_term signature case]
        rw [project_embed_k1p_term signature scrutinee]
        rfl
    | .abstraction domain body => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature domain]
        rw [project_embed_k1p_term signature body]
        rfl
    | .application function argument | .pair function argument => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_term signature function]
        rw [project_embed_k1p_term signature argument]
        rfl
    | .first value | .second value | .refl value => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_term signature value]
        rfl
    | .left type value | .right type value => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature type]
        rw [project_embed_k1p_term signature value]
        rfl
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature result]
        rw [project_embed_k1p_term signature scrutinee]
        rw [project_embed_k1p_term signature leftCase]
        rw [project_embed_k1p_term signature rightCase]
        rfl
    | .identityElim motive reflexiveCase left right proof => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature motive]
        rw [project_embed_k1p_term signature reflexiveCase]
        rw [project_embed_k1p_term signature left]
        rw [project_embed_k1p_term signature right]
        rw [project_embed_k1p_term signature proof]
        rfl
    | .wSup code layer => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_polynomial signature code]
        rw [project_embed_k1p_term signature layer]
        rfl
    | .polynomialMap code sourceType targetType function layer => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_polynomial signature code]
        rw [project_embed_k1p_type signature sourceType]
        rw [project_embed_k1p_type signature targetType]
        rw [project_embed_k1p_term signature function]
        rw [project_embed_k1p_term signature layer]
        rfl
    | .wRec code motive step tree => by
        simp only [embedK1pInK1InfinityTerm,
          projectK1InfinityTermToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_polynomial signature code]
        rw [project_embed_k1p_type signature motive]
        rw [project_embed_k1p_term signature step]
        rw [project_embed_k1p_term signature tree]
        rfl

  def project_embed_k1p_relation_arguments
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) {scope arity : Nat}
      (arguments : K1pRelationArguments base.signature scope arity) :
      projectK1InfinityRelationArgumentsToK1p signature
        (embedK1pInK1InfinityRelationArguments signature arguments) =
          some arguments :=
    match arguments with
    | .nil => rfl
    | .cons type term tail => by
        simp only [embedK1pInK1InfinityRelationArguments,
          projectK1InfinityRelationArgumentsToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature type]
        rw [project_embed_k1p_term signature term]
        rw [project_embed_k1p_relation_arguments signature tail]
        rfl

  def project_embed_k1p_polynomial
      {base : ReconstructibleTheory}
      (signature : K1InfinitySignature base) {scope : Nat}
      (code : K1pPolynomialCode base.signature scope) :
      projectK1InfinityPolynomialToK1p signature
        (embedK1pInK1InfinityPolynomial signature code) = some code :=
    match code with
    | .recursive => rfl
    | .constant type => by
        simp only [embedK1pInK1InfinityPolynomial,
          projectK1InfinityPolynomialToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature type]
        rfl
    | .sum left right => by
        simp only [embedK1pInK1InfinityPolynomial,
          projectK1InfinityPolynomialToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_polynomial signature left]
        rw [project_embed_k1p_polynomial signature right]
        rfl
    | .product domain body => by
        simp only [embedK1pInK1InfinityPolynomial,
          projectK1InfinityPolynomialToK1p, Option.bind_eq_bind]
        rw [project_embed_k1p_type signature domain]
        rw [project_embed_k1p_polynomial signature body]
        rfl
end

set_option linter.defProp false in
def project_embed_k1p_context
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) :
    {scope : Nat} → (context : K1pContext base.signature scope) →
      projectK1InfinityContextToK1p signature
        (embedK1pInK1InfinityContext signature context) = some context
  | _, .empty => rfl
  | _, .extend context type => by
      simp only [embedK1pInK1InfinityContext,
        projectK1InfinityContextToK1p, Option.bind_eq_bind]
      rw [project_embed_k1p_context signature context]
      rw [project_embed_k1p_type signature type]
      rfl

@[simp] theorem project_nu_is_none
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) {scope : Nat}
    (symbol : Fin signature.coalgebraCount) :
    projectK1InfinityTypeToK1p signature
      (K1InfinityRawType.nu (scope := scope) symbol) = none :=
  rfl

@[simp] theorem project_out_is_none
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) {scope : Nat}
    (symbol : Fin signature.coalgebraCount)
    (value : K1InfinityRawTerm signature scope) :
    projectK1InfinityTermToK1p signature (.out symbol value) = none :=
  rfl

@[simp] theorem project_coiter_is_none
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) {scope : Nat}
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope) :
    projectK1InfinityTermToK1p signature
      (.coiter symbol carrier step seed) = none :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityTypeToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityTermToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRelationArgumentsToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityPolynomialToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityContextToK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_type
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_term
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_relation_arguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_polynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_embed_k1p_context
#print axioms ConstitutiveSearch.TheoryReconstruction.project_nu_is_none
#print axioms ConstitutiveSearch.TheoryReconstruction.project_out_is_none
#print axioms ConstitutiveSearch.TheoryReconstruction.project_coiter_is_none
/- AXIOM_AUDIT_END -/
