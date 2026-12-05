import ConstitutiveCircularity.Theory.Reconstruction.Quotient.RuleCode
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ConstitutedJudgment

/-!
# Exact constituted rule codes for `K1p`

The target repeats the closed source rule enumeration using only constituted
objects.  Source codes are calculated downstream by projection and are never
stored in a target code.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exact constituted relation arguments, retaining the authorizing type next
to every term and preserving the declared arity in the index. -/
inductive K1qConstitutedRelationArguments
    (signature : K1qObjectSignature) : Nat → Nat → Type
  | nil {scope} : K1qConstitutedRelationArguments signature scope 0
  | cons {scope arity} :
      K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedRelationArguments signature scope arity →
      K1qConstitutedRelationArguments signature scope (arity + 1)

/-- Closed target rule enumeration.  It has exactly the source constructors,
with every complete source object replaced by its constituted P9 target. -/
inductive K1qConstitutedRuleCode
    (signature : K1qObjectSignature) : Type
  | contextEmpty
  | contextExtend {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedRuleCode signature
  | typeEmpty {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedRuleCode signature
  | typeUnit {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedRuleCode signature
  | typePi {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | typeSigma {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | typeSum {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedRuleCode signature
  | typeIdentity {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | typeRelation {scope}
      (context : K1qConstitutedContext signature scope)
      (symbol : Fin signature.base.signature.relationCount) :
      K1qConstitutedRelationArguments signature scope
        (signature.base.signature.relationArity symbol) → K1qConstitutedRuleCode signature
  | polynomialConstant {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedRuleCode signature
  | polynomialRecursive {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedRuleCode signature
  | polynomialSum {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope →
      K1qConstitutedPolynomial signature scope → K1qConstitutedRuleCode signature
  | polynomialProduct {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedPolynomial signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | typeW {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope → K1qConstitutedRuleCode signature
  | variable {scope} :
      K1qConstitutedContext signature scope → Fin scope →
      K1qConstitutedRuleCode signature
  | emptyElim {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | unitIntro {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedRuleCode signature
  | unitElim {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | abstraction {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | application {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | sigmaPair {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | sigmaFirst {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | sigmaSecond {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | sumLeft {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | sumRight {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | sumElim {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature (scope + 1) →
      K1qConstitutedTerm signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | refl {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | identityElim {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedType signature (scope + 2) →
      K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | wSup {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | polynomialMap {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | wRec {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | typeReflexivity {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedRuleCode signature
  | typeSymmetry {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedRuleCode signature
  | typeTransitivity {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedRuleCode signature
  | termReflexivity {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedType signature scope → K1qConstitutedRuleCode signature
  | termSymmetry {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedType signature scope →
      K1qConstitutedRuleCode signature
  | termTransitivity {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedType signature scope → K1qConstitutedRuleCode signature
  | conversion {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedRuleCode signature
  | typeSigmaCongruence {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | sigmaPairCongruence {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | typePiCongruence {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | piAbstractionCongruence {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature (scope + 1) →
      K1qConstitutedTerm signature (scope + 1) →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | piApplicationCongruence {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedRuleCode signature
  | sumLeftCongruence {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | sumRightCongruence {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaUnit {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | betaPi {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature (scope + 1) → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaPiTypedEndpoints {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature (scope + 1) → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaSigmaFirst {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaSigmaSecond {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature (scope + 1) →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaSumLeft {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature (scope + 1) →
      K1qConstitutedTerm signature (scope + 1) → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaSumRight {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature (scope + 1) →
      K1qConstitutedTerm signature (scope + 1) → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaIdentity {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedType signature (scope + 2) →
      K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaW {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaPolynomialMapConstant {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope →
      K1qConstitutedPolynomial signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope →
      K1qConstitutedPolynomial signature scope →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | betaPolynomialMapProduct {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedType signature scope →
      K1qConstitutedPolynomial signature (scope + 1) →
      K1qConstitutedType signature scope → K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedTerm signature scope →
      K1qConstitutedRuleCode signature
  | typeQuotient {scope} :
      K1qConstitutedContext signature scope →
      Fin signature.extension.presentationCount → K1qConstitutedRuleCode signature
  | quotientClass {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientLift {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientRead {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientElim {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientReadLift {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientLiftRead {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientClassNormalize {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientRelated {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientElimCompute {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientClassCongruence {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientLiftCongruence {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientReadCongruence {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientElimArgumentCongruence {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientClassBetaIdentity {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature
  | quotientFactorizationUnique {scope} :
      K1qConstitutedContext signature scope →
      (symbol : Fin signature.extension.presentationCount) →
      K1qConstitutedType signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope → K1qConstitutedRuleCode signature

def constituteK1qRelationArguments
    {signature : K1qObjectSignature} {scope arity : Nat} :
    K1qRelationArguments signature.extension scope arity →
      K1qConstitutedRelationArguments signature scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (constituteK1qType domain) (constituteK1qTerm term)
        (constituteK1qRelationArguments tail)

def projectK1qConstitutedRelationArguments
    {signature : K1qObjectSignature} {scope arity : Nat} :
    K1qConstitutedRelationArguments signature scope arity →
      K1qRelationArguments signature.extension scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (projectK1qType domain) (projectK1qTerm term)
        (projectK1qConstitutedRelationArguments tail)

@[simp] theorem project_constituteK1qRelationArguments
    {signature : K1qObjectSignature} {scope arity : Nat}
    (arguments : K1qRelationArguments signature.extension scope arity) :
    projectK1qConstitutedRelationArguments
        (constituteK1qRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1qRelationArguments.cons
        (projectK1qType (constituteK1qType domain))
        (projectK1qTerm (constituteK1qTerm term))
        (projectK1qConstitutedRelationArguments
          (constituteK1qRelationArguments tail)) =
        K1qRelationArguments.cons domain term tail
      rw [project_constituteK1qType, project_constituteK1qTerm,
        project_constituteK1qRelationArguments tail]

@[simp] theorem constitute_projectK1qRelationArguments
    {signature : K1qObjectSignature} {scope arity : Nat}
    (arguments : K1qConstitutedRelationArguments signature scope arity) :
    constituteK1qRelationArguments
        (projectK1qConstitutedRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1qConstitutedRelationArguments.cons
        (constituteK1qType (projectK1qType domain))
        (constituteK1qTerm (projectK1qTerm term))
        (constituteK1qRelationArguments
          (projectK1qConstitutedRelationArguments tail)) =
        K1qConstitutedRelationArguments.cons domain term tail
      rw [constitute_projectK1qType, constitute_projectK1qTerm,
        constitute_projectK1qRelationArguments tail]

def constituteK1qRuleCode {signature : K1qObjectSignature} :
    K1qRuleCode signature.extension → K1qConstitutedRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (constituteK1qContext c) (constituteK1qType a)
  | .typeEmpty c => .typeEmpty (constituteK1qContext c)
  | .typeUnit c => .typeUnit (constituteK1qContext c)
  | .typePi c a b => .typePi (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b)
  | .typeSigma c a b => .typeSigma (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b)
  | .typeSum c a b => .typeSum (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b)
  | .typeIdentity c a x y => .typeIdentity (constituteK1qContext c) (constituteK1qType a) (constituteK1qTerm x) (constituteK1qTerm y)
  | .typeRelation c symbol arguments => .typeRelation (constituteK1qContext c) symbol (constituteK1qRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (constituteK1qContext c) (constituteK1qType a)
  | .polynomialRecursive c => .polynomialRecursive (constituteK1qContext c)
  | .polynomialSum c p q => .polynomialSum (constituteK1qContext c) (constituteK1qPolynomial p) (constituteK1qPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (constituteK1qContext c) (constituteK1qType a) (constituteK1qPolynomial p)
  | .typeW c p => .typeW (constituteK1qContext c) (constituteK1qPolynomial p)
  | .variable c index => .variable (constituteK1qContext c) index
  | .emptyElim c a x => .emptyElim (constituteK1qContext c) (constituteK1qType a) (constituteK1qTerm x)
  | .unitIntro c => .unitIntro (constituteK1qContext c)
  | .unitElim c a x y => .unitElim (constituteK1qContext c)
      (constituteK1qType a) (constituteK1qTerm x) (constituteK1qTerm y)
  | .abstraction c a b x => .abstraction (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x)
  | .application c a b f x => .application (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm f) (constituteK1qTerm x)
  | .sigmaPair c a b x y => .sigmaPair (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x)
  | .sumLeft c a b x => .sumLeft (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x)
  | .sumRight c a b x => .sumRight (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x)
  | .sumElim c a b r x l h => .sumElim (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qType r) (constituteK1qTerm x) (constituteK1qTerm l) (constituteK1qTerm h)
  | .refl c a x => .refl (constituteK1qContext c) (constituteK1qType a) (constituteK1qTerm x)
  | .identityElim c a x y p m r => .identityElim (constituteK1qContext c) (constituteK1qType a) (constituteK1qTerm x) (constituteK1qTerm y) (constituteK1qTerm p) (constituteK1qType m) (constituteK1qTerm r)
  | .wSup c p x => .wSup (constituteK1qContext c) (constituteK1qPolynomial p) (constituteK1qTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (constituteK1qContext c) (constituteK1qPolynomial p) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm f) (constituteK1qTerm x)
  | .wRec c p a f x => .wRec (constituteK1qContext c) (constituteK1qPolynomial p) (constituteK1qType a) (constituteK1qTerm f) (constituteK1qTerm x)
  | .typeReflexivity c a => .typeReflexivity (constituteK1qContext c) (constituteK1qType a)
  | .typeSymmetry c a b => .typeSymmetry (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b)
  | .typeTransitivity c a b d => .typeTransitivity (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qType d)
  | .termReflexivity c x a => .termReflexivity (constituteK1qContext c) (constituteK1qTerm x) (constituteK1qType a)
  | .termSymmetry c x y a => .termSymmetry (constituteK1qContext c) (constituteK1qTerm x) (constituteK1qTerm y) (constituteK1qType a)
  | .termTransitivity c x y z a => .termTransitivity (constituteK1qContext c) (constituteK1qTerm x) (constituteK1qTerm y) (constituteK1qTerm z) (constituteK1qType a)
  | .conversion c x a b => .conversion (constituteK1qContext c) (constituteK1qTerm x) (constituteK1qType a) (constituteK1qType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y) (constituteK1qTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (constituteK1qContext c) (constituteK1qType a) (constituteK1qTerm x) (constituteK1qTerm y) (constituteK1qType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (constituteK1qContext c) (constituteK1qTerm f) (constituteK1qTerm g) (constituteK1qTerm x) (constituteK1qType a) (constituteK1qType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm f) (constituteK1qTerm x) (constituteK1qTerm y)
  | .betaUnit c a x => .betaUnit (constituteK1qContext c)
      (constituteK1qType a) (constituteK1qTerm x)
  | .betaPi c a b x y => .betaPi (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qTerm x) (constituteK1qTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qType r) (constituteK1qTerm l) (constituteK1qTerm h) (constituteK1qTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (constituteK1qContext c) (constituteK1qType a) (constituteK1qType b) (constituteK1qType r) (constituteK1qTerm l) (constituteK1qTerm h) (constituteK1qTerm x)
  | .betaIdentity c a x m r => .betaIdentity (constituteK1qContext c) (constituteK1qType a) (constituteK1qTerm x) (constituteK1qType m) (constituteK1qTerm r)
  | .betaW c p a f x => .betaW (constituteK1qContext c) (constituteK1qPolynomial p) (constituteK1qType a) (constituteK1qTerm f) (constituteK1qTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (constituteK1qContext c) (constituteK1qType a) (constituteK1qType s) (constituteK1qType t) (constituteK1qTerm f) (constituteK1qTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (constituteK1qContext c) (constituteK1qType s) (constituteK1qType t) (constituteK1qTerm f) (constituteK1qTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (constituteK1qContext c) (constituteK1qPolynomial p) (constituteK1qPolynomial q) (constituteK1qType s) (constituteK1qType t) (constituteK1qTerm f) (constituteK1qTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (constituteK1qContext c) (constituteK1qPolynomial p) (constituteK1qPolynomial q) (constituteK1qType s) (constituteK1qType t) (constituteK1qTerm f) (constituteK1qTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (constituteK1qContext c)
        (constituteK1qType a) (constituteK1qPolynomial p)
        (constituteK1qType s) (constituteK1qType t)
        (constituteK1qTerm f) (constituteK1qTerm x)
  | .typeQuotient c symbol => .typeQuotient (constituteK1qContext c) symbol
  | .quotientClass c symbol source => .quotientClass (constituteK1qContext c) symbol (constituteK1qTerm source)
  | .quotientLift c symbol normal => .quotientLift (constituteK1qContext c) symbol (constituteK1qTerm normal)
  | .quotientRead c symbol quotient => .quotientRead (constituteK1qContext c) symbol (constituteK1qTerm quotient)
  | .quotientElim c symbol result map respects quotient => .quotientElim (constituteK1qContext c) symbol (constituteK1qType result) (constituteK1qTerm map) (constituteK1qTerm respects) (constituteK1qTerm quotient)
  | .quotientReadLift c symbol normal => .quotientReadLift (constituteK1qContext c) symbol (constituteK1qTerm normal)
  | .quotientLiftRead c symbol quotient => .quotientLiftRead (constituteK1qContext c) symbol (constituteK1qTerm quotient)
  | .quotientClassNormalize c symbol source => .quotientClassNormalize (constituteK1qContext c) symbol (constituteK1qTerm source)
  | .quotientRelated c symbol left right witness => .quotientRelated (constituteK1qContext c) symbol (constituteK1qTerm left) (constituteK1qTerm right) (constituteK1qTerm witness)
  | .quotientElimCompute c symbol result map respects source => .quotientElimCompute (constituteK1qContext c) symbol (constituteK1qType result) (constituteK1qTerm map) (constituteK1qTerm respects) (constituteK1qTerm source)
  | .quotientClassCongruence c symbol left right => .quotientClassCongruence (constituteK1qContext c) symbol (constituteK1qTerm left) (constituteK1qTerm right)
  | .quotientLiftCongruence c symbol left right => .quotientLiftCongruence (constituteK1qContext c) symbol (constituteK1qTerm left) (constituteK1qTerm right)
  | .quotientReadCongruence c symbol left right => .quotientReadCongruence (constituteK1qContext c) symbol (constituteK1qTerm left) (constituteK1qTerm right)
  | .quotientElimArgumentCongruence c symbol result map respects left right => .quotientElimArgumentCongruence (constituteK1qContext c) symbol (constituteK1qType result) (constituteK1qTerm map) (constituteK1qTerm respects) (constituteK1qTerm left) (constituteK1qTerm right)
  | .quotientClassBetaIdentity c symbol result map respects source => .quotientClassBetaIdentity (constituteK1qContext c) symbol (constituteK1qType result) (constituteK1qTerm map) (constituteK1qTerm respects) (constituteK1qTerm source)
  | .quotientFactorizationUnique c symbol result map candidate commutes normal => .quotientFactorizationUnique (constituteK1qContext c) symbol (constituteK1qType result) (constituteK1qTerm map) (constituteK1qTerm candidate) (constituteK1qTerm commutes) (constituteK1qTerm normal)

def projectK1qRuleCode {signature : K1qObjectSignature} :
    K1qConstitutedRuleCode signature → K1qRuleCode signature.extension
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (projectK1qContext c) (projectK1qType a)
  | .typeEmpty c => .typeEmpty (projectK1qContext c)
  | .typeUnit c => .typeUnit (projectK1qContext c)
  | .typePi c a b => .typePi (projectK1qContext c) (projectK1qType a) (projectK1qType b)
  | .typeSigma c a b => .typeSigma (projectK1qContext c) (projectK1qType a) (projectK1qType b)
  | .typeSum c a b => .typeSum (projectK1qContext c) (projectK1qType a) (projectK1qType b)
  | .typeIdentity c a x y => .typeIdentity (projectK1qContext c) (projectK1qType a) (projectK1qTerm x) (projectK1qTerm y)
  | .typeRelation c symbol arguments => .typeRelation (projectK1qContext c) symbol (projectK1qConstitutedRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (projectK1qContext c) (projectK1qType a)
  | .polynomialRecursive c => .polynomialRecursive (projectK1qContext c)
  | .polynomialSum c p q => .polynomialSum (projectK1qContext c) (projectK1qPolynomial p) (projectK1qPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (projectK1qContext c) (projectK1qType a) (projectK1qPolynomial p)
  | .typeW c p => .typeW (projectK1qContext c) (projectK1qPolynomial p)
  | .variable c index => .variable (projectK1qContext c) index
  | .emptyElim c a x => .emptyElim (projectK1qContext c) (projectK1qType a) (projectK1qTerm x)
  | .unitIntro c => .unitIntro (projectK1qContext c)
  | .unitElim c a x y => .unitElim (projectK1qContext c)
      (projectK1qType a) (projectK1qTerm x) (projectK1qTerm y)
  | .abstraction c a b x => .abstraction (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x)
  | .application c a b f x => .application (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm f) (projectK1qTerm x)
  | .sigmaPair c a b x y => .sigmaPair (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x)
  | .sumLeft c a b x => .sumLeft (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x)
  | .sumRight c a b x => .sumRight (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x)
  | .sumElim c a b r x l h => .sumElim (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qType r) (projectK1qTerm x) (projectK1qTerm l) (projectK1qTerm h)
  | .refl c a x => .refl (projectK1qContext c) (projectK1qType a) (projectK1qTerm x)
  | .identityElim c a x y p m r => .identityElim (projectK1qContext c) (projectK1qType a) (projectK1qTerm x) (projectK1qTerm y) (projectK1qTerm p) (projectK1qType m) (projectK1qTerm r)
  | .wSup c p x => .wSup (projectK1qContext c) (projectK1qPolynomial p) (projectK1qTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (projectK1qContext c) (projectK1qPolynomial p) (projectK1qType a) (projectK1qType b) (projectK1qTerm f) (projectK1qTerm x)
  | .wRec c p a f x => .wRec (projectK1qContext c) (projectK1qPolynomial p) (projectK1qType a) (projectK1qTerm f) (projectK1qTerm x)
  | .typeReflexivity c a => .typeReflexivity (projectK1qContext c) (projectK1qType a)
  | .typeSymmetry c a b => .typeSymmetry (projectK1qContext c) (projectK1qType a) (projectK1qType b)
  | .typeTransitivity c a b d => .typeTransitivity (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qType d)
  | .termReflexivity c x a => .termReflexivity (projectK1qContext c) (projectK1qTerm x) (projectK1qType a)
  | .termSymmetry c x y a => .termSymmetry (projectK1qContext c) (projectK1qTerm x) (projectK1qTerm y) (projectK1qType a)
  | .termTransitivity c x y z a => .termTransitivity (projectK1qContext c) (projectK1qTerm x) (projectK1qTerm y) (projectK1qTerm z) (projectK1qType a)
  | .conversion c x a b => .conversion (projectK1qContext c) (projectK1qTerm x) (projectK1qType a) (projectK1qType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y) (projectK1qTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (projectK1qContext c) (projectK1qType a) (projectK1qTerm x) (projectK1qTerm y) (projectK1qType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (projectK1qContext c) (projectK1qTerm f) (projectK1qTerm g) (projectK1qTerm x) (projectK1qType a) (projectK1qType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm f) (projectK1qTerm x) (projectK1qTerm y)
  | .betaUnit c a x => .betaUnit (projectK1qContext c)
      (projectK1qType a) (projectK1qTerm x)
  | .betaPi c a b x y => .betaPi (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qTerm x) (projectK1qTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qType r) (projectK1qTerm l) (projectK1qTerm h) (projectK1qTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (projectK1qContext c) (projectK1qType a) (projectK1qType b) (projectK1qType r) (projectK1qTerm l) (projectK1qTerm h) (projectK1qTerm x)
  | .betaIdentity c a x m r => .betaIdentity (projectK1qContext c) (projectK1qType a) (projectK1qTerm x) (projectK1qType m) (projectK1qTerm r)
  | .betaW c p a f x => .betaW (projectK1qContext c) (projectK1qPolynomial p) (projectK1qType a) (projectK1qTerm f) (projectK1qTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (projectK1qContext c) (projectK1qType a) (projectK1qType s) (projectK1qType t) (projectK1qTerm f) (projectK1qTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (projectK1qContext c) (projectK1qType s) (projectK1qType t) (projectK1qTerm f) (projectK1qTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (projectK1qContext c) (projectK1qPolynomial p) (projectK1qPolynomial q) (projectK1qType s) (projectK1qType t) (projectK1qTerm f) (projectK1qTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (projectK1qContext c) (projectK1qPolynomial p) (projectK1qPolynomial q) (projectK1qType s) (projectK1qType t) (projectK1qTerm f) (projectK1qTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (projectK1qContext c) (projectK1qType a)
        (projectK1qPolynomial p) (projectK1qType s) (projectK1qType t)
        (projectK1qTerm f) (projectK1qTerm x)
  | .typeQuotient c symbol => .typeQuotient (projectK1qContext c) symbol
  | .quotientClass c symbol source => .quotientClass (projectK1qContext c) symbol (projectK1qTerm source)
  | .quotientLift c symbol normal => .quotientLift (projectK1qContext c) symbol (projectK1qTerm normal)
  | .quotientRead c symbol quotient => .quotientRead (projectK1qContext c) symbol (projectK1qTerm quotient)
  | .quotientElim c symbol result map respects quotient => .quotientElim (projectK1qContext c) symbol (projectK1qType result) (projectK1qTerm map) (projectK1qTerm respects) (projectK1qTerm quotient)
  | .quotientReadLift c symbol normal => .quotientReadLift (projectK1qContext c) symbol (projectK1qTerm normal)
  | .quotientLiftRead c symbol quotient => .quotientLiftRead (projectK1qContext c) symbol (projectK1qTerm quotient)
  | .quotientClassNormalize c symbol source => .quotientClassNormalize (projectK1qContext c) symbol (projectK1qTerm source)
  | .quotientRelated c symbol left right witness => .quotientRelated (projectK1qContext c) symbol (projectK1qTerm left) (projectK1qTerm right) (projectK1qTerm witness)
  | .quotientElimCompute c symbol result map respects source => .quotientElimCompute (projectK1qContext c) symbol (projectK1qType result) (projectK1qTerm map) (projectK1qTerm respects) (projectK1qTerm source)
  | .quotientClassCongruence c symbol left right => .quotientClassCongruence (projectK1qContext c) symbol (projectK1qTerm left) (projectK1qTerm right)
  | .quotientLiftCongruence c symbol left right => .quotientLiftCongruence (projectK1qContext c) symbol (projectK1qTerm left) (projectK1qTerm right)
  | .quotientReadCongruence c symbol left right => .quotientReadCongruence (projectK1qContext c) symbol (projectK1qTerm left) (projectK1qTerm right)
  | .quotientElimArgumentCongruence c symbol result map respects left right => .quotientElimArgumentCongruence (projectK1qContext c) symbol (projectK1qType result) (projectK1qTerm map) (projectK1qTerm respects) (projectK1qTerm left) (projectK1qTerm right)
  | .quotientClassBetaIdentity c symbol result map respects source => .quotientClassBetaIdentity (projectK1qContext c) symbol (projectK1qType result) (projectK1qTerm map) (projectK1qTerm respects) (projectK1qTerm source)
  | .quotientFactorizationUnique c symbol result map candidate commutes normal => .quotientFactorizationUnique (projectK1qContext c) symbol (projectK1qType result) (projectK1qTerm map) (projectK1qTerm candidate) (projectK1qTerm commutes) (projectK1qTerm normal)

@[simp] theorem project_constituteK1qRuleCode
    {signature : K1qObjectSignature} (code : K1qRuleCode signature.extension) :
    projectK1qRuleCode (constituteK1qRuleCode code) = code := by
  cases code <;>
    dsimp only [constituteK1qRuleCode, projectK1qRuleCode] <;>
    repeat' first
      | rw [project_constituteK1qContext]
      | rw [project_constituteK1qType]
      | rw [project_constituteK1qTerm]
      | rw [project_constituteK1qPolynomial]
      | rw [project_constituteK1qRelationArguments]

@[simp] theorem constitute_projectK1qRuleCode
    {signature : K1qObjectSignature}
    (code : K1qConstitutedRuleCode signature) :
    constituteK1qRuleCode (projectK1qRuleCode code) = code := by
  cases code <;>
    dsimp only [projectK1qRuleCode, constituteK1qRuleCode] <;>
    repeat' first
      | rw [constitute_projectK1qContext]
      | rw [constitute_projectK1qType]
      | rw [constitute_projectK1qTerm]
      | rw [constitute_projectK1qPolynomial]
      | rw [constitute_projectK1qRelationArguments]

/-- Exact ordered target premises calculated from the constituted rule data. -/
def k1qConstitutedPremises {signature : K1qObjectSignature}
    (code : K1qConstitutedRuleCode signature) :
    List (K1qConstitutedJudgment signature) :=
  (K1qRuleCode.premises (projectK1qRuleCode code)).map constituteK1qJudgment

/-- Exact target conclusion calculated from the constituted rule data. -/
def k1qConstitutedConclusion {signature : K1qObjectSignature}
    (code : K1qConstitutedRuleCode signature) :
    K1qConstitutedJudgment signature :=
  constituteK1qJudgment (K1qRuleCode.conclusion (projectK1qRuleCode code))

theorem premises_constituteK1qRuleCode
    {signature : K1qObjectSignature} (code : K1qRuleCode signature.extension) :
    k1qConstitutedPremises (constituteK1qRuleCode code) =
      (K1qRuleCode.premises code).map constituteK1qJudgment := by
  unfold k1qConstitutedPremises
  rw [project_constituteK1qRuleCode]

theorem conclusion_constituteK1qRuleCode
    {signature : K1qObjectSignature} (code : K1qRuleCode signature.extension) :
    k1qConstitutedConclusion (constituteK1qRuleCode code) =
      constituteK1qJudgment (K1qRuleCode.conclusion code) := by
  unfold k1qConstitutedConclusion
  rw [project_constituteK1qRuleCode]

theorem project_constituteK1qJudgmentList
    {signature : K1qObjectSignature}
    (judgments : List (K1qJudgment signature.extension)) :
    (judgments.map constituteK1qJudgment).map projectK1qJudgment = judgments := by
  induction judgments with
  | nil => rfl
  | cons head tail ih =>
      change projectK1qJudgment (constituteK1qJudgment head) ::
          (tail.map constituteK1qJudgment).map projectK1qJudgment = head :: tail
      rw [project_constituteK1qJudgment head, ih]

theorem premises_projectK1qRuleCode
    {signature : K1qObjectSignature}
    (code : K1qConstitutedRuleCode signature) :
    (k1qConstitutedPremises code).map projectK1qJudgment =
      K1qRuleCode.premises (projectK1qRuleCode code) :=
  project_constituteK1qJudgmentList _

theorem conclusion_projectK1qRuleCode
    {signature : K1qObjectSignature}
    (code : K1qConstitutedRuleCode signature) :
    projectK1qJudgment (k1qConstitutedConclusion code) =
      K1qRuleCode.conclusion (projectK1qRuleCode code) := by
  unfold k1qConstitutedConclusion
  exact project_constituteK1qJudgment _

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedConclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_constituteK1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_constituteK1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qJudgmentList
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_projectK1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_projectK1qRuleCode
/- AXIOM_AUDIT_END -/
