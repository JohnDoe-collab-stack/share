import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ConstitutedJudgment

/-!
# Exact constituted rule codes for `K1Infinity`

The target repeats the closed source rule enumeration using only constituted
objects.  Source codes are calculated downstream by projection and are never
stored in a target code.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exact constituted relation arguments, retaining the authorizing type next
to every term and preserving the declared arity in the index. -/
inductive K1InfinityConstitutedRelationArguments
    (signature : K1InfinityObjectSignature) : Nat → Nat → Type
  | nil {scope} : K1InfinityConstitutedRelationArguments signature scope 0
  | cons {scope arity} :
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRelationArguments signature scope arity →
      K1InfinityConstitutedRelationArguments signature scope (arity + 1)

/-- Closed target rule enumeration.  It has exactly the source constructors,
with every complete source object replaced by its constituted P9 target. -/
inductive K1InfinityConstitutedRuleCode
    (signature : K1InfinityObjectSignature) : Type
  | contextEmpty
  | contextExtend {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedRuleCode signature
  | typeEmpty {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedRuleCode signature
  | typeUnit {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedRuleCode signature
  | typePi {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | typeSigma {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | typeSum {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedRuleCode signature
  | typeIdentity {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | typeRelation {scope}
      (context : K1InfinityConstitutedContext signature scope)
      (symbol : Fin signature.base.signature.relationCount) :
      K1InfinityConstitutedRelationArguments signature scope
        (signature.base.signature.relationArity symbol) → K1InfinityConstitutedRuleCode signature
  | polynomialConstant {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedRuleCode signature
  | polynomialRecursive {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedRuleCode signature
  | polynomialSum {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope →
      K1InfinityConstitutedPolynomial signature scope → K1InfinityConstitutedRuleCode signature
  | polynomialProduct {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedPolynomial signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | typeW {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope → K1InfinityConstitutedRuleCode signature
  | variable {scope} :
      K1InfinityConstitutedContext signature scope → Fin scope →
      K1InfinityConstitutedRuleCode signature
  | emptyElim {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedRuleCode signature
  | unitIntro {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedRuleCode signature
  | unitElim {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | abstraction {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | application {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | sigmaPair {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | sigmaFirst {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | sigmaSecond {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | sumLeft {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | sumRight {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | sumElim {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature (scope + 1) →
      K1InfinityConstitutedTerm signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | refl {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedRuleCode signature
  | identityElim {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedType signature (scope + 2) →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | wSup {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | polynomialMap {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | wRec {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | typeReflexivity {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedRuleCode signature
  | typeSymmetry {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedRuleCode signature
  | typeTransitivity {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedRuleCode signature
  | termReflexivity {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedRuleCode signature
  | termSymmetry {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedRuleCode signature
  | termTransitivity {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedRuleCode signature
  | conversion {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedRuleCode signature
  | typeSigmaCongruence {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | sigmaPairCongruence {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedRuleCode signature
  | typePiCongruence {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | piAbstractionCongruence {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature (scope + 1) →
      K1InfinityConstitutedTerm signature (scope + 1) →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | piApplicationCongruence {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedRuleCode signature
  | sumLeftCongruence {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | sumRightCongruence {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaUnit {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaPi {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature (scope + 1) → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaPiTypedEndpoints {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature (scope + 1) → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaSigmaFirst {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaSigmaSecond {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature (scope + 1) →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaSumLeft {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature (scope + 1) →
      K1InfinityConstitutedTerm signature (scope + 1) → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaSumRight {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature (scope + 1) →
      K1InfinityConstitutedTerm signature (scope + 1) → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaIdentity {scope} :
      K1InfinityConstitutedContext signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedType signature (scope + 2) →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaW {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaPolynomialMapConstant {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope →
      K1InfinityConstitutedPolynomial signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope →
      K1InfinityConstitutedPolynomial signature scope →
      K1InfinityConstitutedType signature scope → K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope → K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaPolynomialMapProduct {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedPolynomial signature (scope + 1) →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | typeNu {scope} :
      K1InfinityConstitutedContext signature scope →
      Fin signature.extension.coalgebraCount →
      K1InfinityConstitutedRuleCode signature
  | out {scope} :
      K1InfinityConstitutedContext signature scope →
      Fin signature.extension.coalgebraCount →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | coiter {scope} :
      K1InfinityConstitutedContext signature scope →
      Fin signature.extension.coalgebraCount →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | betaOutCoiter {scope} :
      K1InfinityConstitutedContext signature scope →
      Fin signature.extension.coalgebraCount →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | outCongruence {scope} :
      K1InfinityConstitutedContext signature scope →
      Fin signature.extension.coalgebraCount →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | coiterStepCongruence {scope} :
      K1InfinityConstitutedContext signature scope →
      Fin signature.extension.coalgebraCount →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature
  | coiterSeedCongruence {scope} :
      K1InfinityConstitutedContext signature scope →
      Fin signature.extension.coalgebraCount →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedRuleCode signature

def constituteK1InfinityRelationArguments
    {signature : K1InfinityObjectSignature} {scope arity : Nat} :
    K1InfinityRelationArguments signature.extension scope arity →
      K1InfinityConstitutedRelationArguments signature scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (constituteK1InfinityType domain) (constituteK1InfinityTerm term)
        (constituteK1InfinityRelationArguments tail)

def projectK1InfinityConstitutedRelationArguments
    {signature : K1InfinityObjectSignature} {scope arity : Nat} :
    K1InfinityConstitutedRelationArguments signature scope arity →
      K1InfinityRelationArguments signature.extension scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (projectK1InfinityType domain) (projectK1InfinityTerm term)
        (projectK1InfinityConstitutedRelationArguments tail)

@[simp] theorem project_constituteK1InfinityRelationArguments
    {signature : K1InfinityObjectSignature} {scope arity : Nat}
    (arguments : K1InfinityRelationArguments signature.extension scope arity) :
    projectK1InfinityConstitutedRelationArguments
        (constituteK1InfinityRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1InfinityRelationArguments.cons
        (projectK1InfinityType (constituteK1InfinityType domain))
        (projectK1InfinityTerm (constituteK1InfinityTerm term))
        (projectK1InfinityConstitutedRelationArguments
          (constituteK1InfinityRelationArguments tail)) =
        K1InfinityRelationArguments.cons domain term tail
      rw [project_constituteK1InfinityType, project_constituteK1InfinityTerm,
        project_constituteK1InfinityRelationArguments tail]

@[simp] theorem constitute_projectK1InfinityRelationArguments
    {signature : K1InfinityObjectSignature} {scope arity : Nat}
    (arguments : K1InfinityConstitutedRelationArguments signature scope arity) :
    constituteK1InfinityRelationArguments
        (projectK1InfinityConstitutedRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1InfinityConstitutedRelationArguments.cons
        (constituteK1InfinityType (projectK1InfinityType domain))
        (constituteK1InfinityTerm (projectK1InfinityTerm term))
        (constituteK1InfinityRelationArguments
          (projectK1InfinityConstitutedRelationArguments tail)) =
        K1InfinityConstitutedRelationArguments.cons domain term tail
      rw [constitute_projectK1InfinityType, constitute_projectK1InfinityTerm,
        constitute_projectK1InfinityRelationArguments tail]

def constituteK1InfinityRuleCode {signature : K1InfinityObjectSignature} :
    K1InfinityRuleCode signature.extension → K1InfinityConstitutedRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (constituteK1InfinityContext c) (constituteK1InfinityType a)
  | .typeEmpty c => .typeEmpty (constituteK1InfinityContext c)
  | .typeUnit c => .typeUnit (constituteK1InfinityContext c)
  | .typePi c a b => .typePi (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b)
  | .typeSigma c a b => .typeSigma (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b)
  | .typeSum c a b => .typeSum (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b)
  | .typeIdentity c a x y => .typeIdentity (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .typeRelation c symbol arguments => .typeRelation (constituteK1InfinityContext c) symbol (constituteK1InfinityRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (constituteK1InfinityContext c) (constituteK1InfinityType a)
  | .polynomialRecursive c => .polynomialRecursive (constituteK1InfinityContext c)
  | .polynomialSum c p q => .polynomialSum (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p) (constituteK1InfinityPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityPolynomial p)
  | .typeW c p => .typeW (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p)
  | .variable c index => .variable (constituteK1InfinityContext c) index
  | .emptyElim c a x => .emptyElim (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityTerm x)
  | .unitIntro c => .unitIntro (constituteK1InfinityContext c)
  | .unitElim c a x y => .unitElim (constituteK1InfinityContext c)
      (constituteK1InfinityType a) (constituteK1InfinityTerm x)
      (constituteK1InfinityTerm y)
  | .abstraction c a b x => .abstraction (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x)
  | .application c a b f x => .application (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .sigmaPair c a b x y => .sigmaPair (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x)
  | .sumLeft c a b x => .sumLeft (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x)
  | .sumRight c a b x => .sumRight (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x)
  | .sumElim c a b r x l h => .sumElim (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityType r) (constituteK1InfinityTerm x) (constituteK1InfinityTerm l) (constituteK1InfinityTerm h)
  | .refl c a x => .refl (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityTerm x)
  | .identityElim c a x y p m r => .identityElim (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y) (constituteK1InfinityTerm p) (constituteK1InfinityType m) (constituteK1InfinityTerm r)
  | .wSup c p x => .wSup (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p) (constituteK1InfinityTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .wRec c p a f x => .wRec (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p) (constituteK1InfinityType a) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .typeReflexivity c a => .typeReflexivity (constituteK1InfinityContext c) (constituteK1InfinityType a)
  | .typeSymmetry c a b => .typeSymmetry (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b)
  | .typeTransitivity c a b d => .typeTransitivity (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityType d)
  | .termReflexivity c x a => .termReflexivity (constituteK1InfinityContext c) (constituteK1InfinityTerm x) (constituteK1InfinityType a)
  | .termSymmetry c x y a => .termSymmetry (constituteK1InfinityContext c) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y) (constituteK1InfinityType a)
  | .termTransitivity c x y z a => .termTransitivity (constituteK1InfinityContext c) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y) (constituteK1InfinityTerm z) (constituteK1InfinityType a)
  | .conversion c x a b => .conversion (constituteK1InfinityContext c) (constituteK1InfinityTerm x) (constituteK1InfinityType a) (constituteK1InfinityType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y) (constituteK1InfinityTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y) (constituteK1InfinityType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (constituteK1InfinityContext c) (constituteK1InfinityTerm f) (constituteK1InfinityTerm g) (constituteK1InfinityTerm x) (constituteK1InfinityType a) (constituteK1InfinityType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .betaUnit c a x => .betaUnit (constituteK1InfinityContext c)
      (constituteK1InfinityType a) (constituteK1InfinityTerm x)
  | .betaPi c a b x y => .betaPi (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityTerm x) (constituteK1InfinityTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityType r) (constituteK1InfinityTerm l) (constituteK1InfinityTerm h) (constituteK1InfinityTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType b) (constituteK1InfinityType r) (constituteK1InfinityTerm l) (constituteK1InfinityTerm h) (constituteK1InfinityTerm x)
  | .betaIdentity c a x m r => .betaIdentity (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityTerm x) (constituteK1InfinityType m) (constituteK1InfinityTerm r)
  | .betaW c p a f x => .betaW (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p) (constituteK1InfinityType a) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (constituteK1InfinityContext c) (constituteK1InfinityType a) (constituteK1InfinityType s) (constituteK1InfinityType t) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (constituteK1InfinityContext c) (constituteK1InfinityType s) (constituteK1InfinityType t) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p) (constituteK1InfinityPolynomial q) (constituteK1InfinityType s) (constituteK1InfinityType t) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (constituteK1InfinityContext c) (constituteK1InfinityPolynomial p) (constituteK1InfinityPolynomial q) (constituteK1InfinityType s) (constituteK1InfinityType t) (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (constituteK1InfinityContext c)
        (constituteK1InfinityType a) (constituteK1InfinityPolynomial p)
        (constituteK1InfinityType s) (constituteK1InfinityType t)
        (constituteK1InfinityTerm f) (constituteK1InfinityTerm x)
  | .typeNu c symbol => .typeNu (constituteK1InfinityContext c) symbol
  | .out c symbol value => .out (constituteK1InfinityContext c) symbol
      (constituteK1InfinityTerm value)
  | .coiter c symbol carrier step seed =>
      .coiter (constituteK1InfinityContext c) symbol
        (constituteK1InfinityType carrier) (constituteK1InfinityTerm step)
        (constituteK1InfinityTerm seed)
  | .betaOutCoiter c symbol carrier step seed =>
      .betaOutCoiter (constituteK1InfinityContext c) symbol
        (constituteK1InfinityType carrier) (constituteK1InfinityTerm step)
        (constituteK1InfinityTerm seed)
  | .outCongruence c symbol left right =>
      .outCongruence (constituteK1InfinityContext c) symbol
        (constituteK1InfinityTerm left) (constituteK1InfinityTerm right)
  | .coiterStepCongruence c symbol carrier left right seed =>
      .coiterStepCongruence (constituteK1InfinityContext c) symbol
        (constituteK1InfinityType carrier) (constituteK1InfinityTerm left)
        (constituteK1InfinityTerm right) (constituteK1InfinityTerm seed)
  | .coiterSeedCongruence c symbol carrier step left right =>
      .coiterSeedCongruence (constituteK1InfinityContext c) symbol
        (constituteK1InfinityType carrier) (constituteK1InfinityTerm step)
        (constituteK1InfinityTerm left) (constituteK1InfinityTerm right)

def projectK1InfinityConstitutedRuleCode {signature : K1InfinityObjectSignature} :
    K1InfinityConstitutedRuleCode signature → K1InfinityRuleCode signature.extension
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (projectK1InfinityContext c) (projectK1InfinityType a)
  | .typeEmpty c => .typeEmpty (projectK1InfinityContext c)
  | .typeUnit c => .typeUnit (projectK1InfinityContext c)
  | .typePi c a b => .typePi (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b)
  | .typeSigma c a b => .typeSigma (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b)
  | .typeSum c a b => .typeSum (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b)
  | .typeIdentity c a x y => .typeIdentity (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .typeRelation c symbol arguments => .typeRelation (projectK1InfinityContext c) symbol (projectK1InfinityConstitutedRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (projectK1InfinityContext c) (projectK1InfinityType a)
  | .polynomialRecursive c => .polynomialRecursive (projectK1InfinityContext c)
  | .polynomialSum c p q => .polynomialSum (projectK1InfinityContext c) (projectK1InfinityPolynomial p) (projectK1InfinityPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityPolynomial p)
  | .typeW c p => .typeW (projectK1InfinityContext c) (projectK1InfinityPolynomial p)
  | .variable c index => .variable (projectK1InfinityContext c) index
  | .emptyElim c a x => .emptyElim (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityTerm x)
  | .unitIntro c => .unitIntro (projectK1InfinityContext c)
  | .unitElim c a x y => .unitElim (projectK1InfinityContext c)
      (projectK1InfinityType a) (projectK1InfinityTerm x)
      (projectK1InfinityTerm y)
  | .abstraction c a b x => .abstraction (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x)
  | .application c a b f x => .application (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .sigmaPair c a b x y => .sigmaPair (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x)
  | .sumLeft c a b x => .sumLeft (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x)
  | .sumRight c a b x => .sumRight (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x)
  | .sumElim c a b r x l h => .sumElim (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityType r) (projectK1InfinityTerm x) (projectK1InfinityTerm l) (projectK1InfinityTerm h)
  | .refl c a x => .refl (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityTerm x)
  | .identityElim c a x y p m r => .identityElim (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityTerm x) (projectK1InfinityTerm y) (projectK1InfinityTerm p) (projectK1InfinityType m) (projectK1InfinityTerm r)
  | .wSup c p x => .wSup (projectK1InfinityContext c) (projectK1InfinityPolynomial p) (projectK1InfinityTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (projectK1InfinityContext c) (projectK1InfinityPolynomial p) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .wRec c p a f x => .wRec (projectK1InfinityContext c) (projectK1InfinityPolynomial p) (projectK1InfinityType a) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .typeReflexivity c a => .typeReflexivity (projectK1InfinityContext c) (projectK1InfinityType a)
  | .typeSymmetry c a b => .typeSymmetry (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b)
  | .typeTransitivity c a b d => .typeTransitivity (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityType d)
  | .termReflexivity c x a => .termReflexivity (projectK1InfinityContext c) (projectK1InfinityTerm x) (projectK1InfinityType a)
  | .termSymmetry c x y a => .termSymmetry (projectK1InfinityContext c) (projectK1InfinityTerm x) (projectK1InfinityTerm y) (projectK1InfinityType a)
  | .termTransitivity c x y z a => .termTransitivity (projectK1InfinityContext c) (projectK1InfinityTerm x) (projectK1InfinityTerm y) (projectK1InfinityTerm z) (projectK1InfinityType a)
  | .conversion c x a b => .conversion (projectK1InfinityContext c) (projectK1InfinityTerm x) (projectK1InfinityType a) (projectK1InfinityType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y) (projectK1InfinityTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityTerm x) (projectK1InfinityTerm y) (projectK1InfinityType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (projectK1InfinityContext c) (projectK1InfinityTerm f) (projectK1InfinityTerm g) (projectK1InfinityTerm x) (projectK1InfinityType a) (projectK1InfinityType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm f) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .betaUnit c a x => .betaUnit (projectK1InfinityContext c)
      (projectK1InfinityType a) (projectK1InfinityTerm x)
  | .betaPi c a b x y => .betaPi (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityTerm x) (projectK1InfinityTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityType r) (projectK1InfinityTerm l) (projectK1InfinityTerm h) (projectK1InfinityTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType b) (projectK1InfinityType r) (projectK1InfinityTerm l) (projectK1InfinityTerm h) (projectK1InfinityTerm x)
  | .betaIdentity c a x m r => .betaIdentity (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityTerm x) (projectK1InfinityType m) (projectK1InfinityTerm r)
  | .betaW c p a f x => .betaW (projectK1InfinityContext c) (projectK1InfinityPolynomial p) (projectK1InfinityType a) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (projectK1InfinityContext c) (projectK1InfinityType a) (projectK1InfinityType s) (projectK1InfinityType t) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (projectK1InfinityContext c) (projectK1InfinityType s) (projectK1InfinityType t) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (projectK1InfinityContext c) (projectK1InfinityPolynomial p) (projectK1InfinityPolynomial q) (projectK1InfinityType s) (projectK1InfinityType t) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (projectK1InfinityContext c) (projectK1InfinityPolynomial p) (projectK1InfinityPolynomial q) (projectK1InfinityType s) (projectK1InfinityType t) (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (projectK1InfinityContext c)
        (projectK1InfinityType a) (projectK1InfinityPolynomial p)
        (projectK1InfinityType s) (projectK1InfinityType t)
        (projectK1InfinityTerm f) (projectK1InfinityTerm x)
  | .typeNu c symbol => .typeNu (projectK1InfinityContext c) symbol
  | .out c symbol value => .out (projectK1InfinityContext c) symbol
      (projectK1InfinityTerm value)
  | .coiter c symbol carrier step seed =>
      .coiter (projectK1InfinityContext c) symbol
        (projectK1InfinityType carrier) (projectK1InfinityTerm step)
        (projectK1InfinityTerm seed)
  | .betaOutCoiter c symbol carrier step seed =>
      .betaOutCoiter (projectK1InfinityContext c) symbol
        (projectK1InfinityType carrier) (projectK1InfinityTerm step)
        (projectK1InfinityTerm seed)
  | .outCongruence c symbol left right =>
      .outCongruence (projectK1InfinityContext c) symbol
        (projectK1InfinityTerm left) (projectK1InfinityTerm right)
  | .coiterStepCongruence c symbol carrier left right seed =>
      .coiterStepCongruence (projectK1InfinityContext c) symbol
        (projectK1InfinityType carrier) (projectK1InfinityTerm left)
        (projectK1InfinityTerm right) (projectK1InfinityTerm seed)
  | .coiterSeedCongruence c symbol carrier step left right =>
      .coiterSeedCongruence (projectK1InfinityContext c) symbol
        (projectK1InfinityType carrier) (projectK1InfinityTerm step)
        (projectK1InfinityTerm left) (projectK1InfinityTerm right)

@[simp] theorem project_constituteK1InfinityRuleCode
    {signature : K1InfinityObjectSignature} (code : K1InfinityRuleCode signature.extension) :
    projectK1InfinityConstitutedRuleCode (constituteK1InfinityRuleCode code) = code := by
  cases code <;>
    dsimp only [constituteK1InfinityRuleCode, projectK1InfinityConstitutedRuleCode] <;>
    repeat' first
      | rw [project_constituteK1InfinityContext]
      | rw [project_constituteK1InfinityType]
      | rw [project_constituteK1InfinityTerm]
      | rw [project_constituteK1InfinityPolynomial]
      | rw [project_constituteK1InfinityRelationArguments]

@[simp] theorem constitute_projectK1InfinityConstitutedRuleCode
    {signature : K1InfinityObjectSignature}
    (code : K1InfinityConstitutedRuleCode signature) :
    constituteK1InfinityRuleCode (projectK1InfinityConstitutedRuleCode code) = code := by
  cases code <;>
    dsimp only [projectK1InfinityConstitutedRuleCode, constituteK1InfinityRuleCode] <;>
    repeat' first
      | rw [constitute_projectK1InfinityContext]
      | rw [constitute_projectK1InfinityType]
      | rw [constitute_projectK1InfinityTerm]
      | rw [constitute_projectK1InfinityPolynomial]
      | rw [constitute_projectK1InfinityRelationArguments]

/-- Exact ordered target premises calculated from the constituted rule data. -/
def k1InfinityConstitutedPremises {signature : K1InfinityObjectSignature}
    (code : K1InfinityConstitutedRuleCode signature) :
    List (K1InfinityConstitutedJudgment signature) :=
  (K1InfinityRuleCode.premises (projectK1InfinityConstitutedRuleCode code)).map constituteK1InfinityJudgment

/-- Exact target conclusion calculated from the constituted rule data. -/
def k1InfinityConstitutedConclusion {signature : K1InfinityObjectSignature}
    (code : K1InfinityConstitutedRuleCode signature) :
    K1InfinityConstitutedJudgment signature :=
  constituteK1InfinityJudgment (K1InfinityRuleCode.conclusion (projectK1InfinityConstitutedRuleCode code))

theorem premises_constituteK1InfinityRuleCode
    {signature : K1InfinityObjectSignature} (code : K1InfinityRuleCode signature.extension) :
    k1InfinityConstitutedPremises (constituteK1InfinityRuleCode code) =
      (K1InfinityRuleCode.premises code).map constituteK1InfinityJudgment := by
  unfold k1InfinityConstitutedPremises
  rw [project_constituteK1InfinityRuleCode]

theorem conclusion_constituteK1InfinityRuleCode
    {signature : K1InfinityObjectSignature} (code : K1InfinityRuleCode signature.extension) :
    k1InfinityConstitutedConclusion (constituteK1InfinityRuleCode code) =
      constituteK1InfinityJudgment (K1InfinityRuleCode.conclusion code) := by
  unfold k1InfinityConstitutedConclusion
  rw [project_constituteK1InfinityRuleCode]

theorem project_constituteK1InfinityJudgmentList
    {signature : K1InfinityObjectSignature}
    (judgments : List (K1InfinityJudgment signature.extension)) :
    (judgments.map constituteK1InfinityJudgment).map projectK1InfinityJudgment = judgments := by
  induction judgments with
  | nil => rfl
  | cons head tail ih =>
      change projectK1InfinityJudgment (constituteK1InfinityJudgment head) ::
          (tail.map constituteK1InfinityJudgment).map projectK1InfinityJudgment = head :: tail
      rw [project_constituteK1InfinityJudgment head, ih]

theorem premises_projectK1InfinityConstitutedRuleCode
    {signature : K1InfinityObjectSignature}
    (code : K1InfinityConstitutedRuleCode signature) :
    (k1InfinityConstitutedPremises code).map projectK1InfinityJudgment =
      K1InfinityRuleCode.premises (projectK1InfinityConstitutedRuleCode code) :=
  project_constituteK1InfinityJudgmentList _

theorem conclusion_projectK1InfinityConstitutedRuleCode
    {signature : K1InfinityObjectSignature}
    (code : K1InfinityConstitutedRuleCode signature) :
    projectK1InfinityJudgment (k1InfinityConstitutedConclusion code) =
      K1InfinityRuleCode.conclusion (projectK1InfinityConstitutedRuleCode code) := by
  unfold k1InfinityConstitutedConclusion
  exact project_constituteK1InfinityJudgment _

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityConstitutedRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityConstitutedRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedConclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_constituteK1InfinityRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_constituteK1InfinityRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityJudgmentList
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_projectK1InfinityConstitutedRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_projectK1InfinityConstitutedRuleCode
/- AXIOM_AUDIT_END -/
