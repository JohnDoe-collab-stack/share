import ConstitutiveCircularity.Theory.Reconstruction.Universe.RuleCode
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ConstitutedJudgment

/-!
# Exact constituted rule codes for the canonical Tarski fragment

The target repeats the closed source rule enumeration using only constituted
objects. Source codes are calculated downstream by projection and are never
stored in a target code.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exact constituted relation arguments, preserving order and arity. -/
inductive K1uConstitutedRelationArguments
    (signature : K1uObjectSignature) : Nat → Nat → Type
  | nil {scope} : K1uConstitutedRelationArguments signature scope 0
  | cons {scope arity} :
      K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedRelationArguments signature scope arity →
      K1uConstitutedRelationArguments signature scope (arity + 1)

/-- Closed target rule enumeration with every complete source object replaced
by its positively constituted target. -/
inductive K1uConstitutedRuleCode
    (signature : K1uObjectSignature) : Type
  | contextEmpty
  | contextExtend {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedRuleCode signature
  | typeEmpty {scope} : K1uConstitutedContext signature scope → K1uConstitutedRuleCode signature
  | typeUnit {scope} : K1uConstitutedContext signature scope → K1uConstitutedRuleCode signature
  | typePi {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) → K1uConstitutedRuleCode signature
  | typeSigma {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) → K1uConstitutedRuleCode signature
  | typeSum {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedRuleCode signature
  | typeIdentity {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | typeRelation {scope}
      (context : K1uConstitutedContext signature scope)
      (symbol : Fin signature.base.signature.relationCount) :
      K1uConstitutedRelationArguments signature scope
        (signature.base.signature.relationArity symbol) → K1uConstitutedRuleCode signature
  | polynomialConstant {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedRuleCode signature
  | polynomialRecursive {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedRuleCode signature
  | polynomialSum {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedPolynomial signature scope → K1uConstitutedRuleCode signature
  | polynomialProduct {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedPolynomial signature (scope + 1) → K1uConstitutedRuleCode signature
  | typeW {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope → K1uConstitutedRuleCode signature
  | variable {scope} :
      (context : K1uConstitutedContext signature scope) → Fin scope →
      K1uConstitutedRuleCode signature
  | emptyElim {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | unitIntro {scope} : K1uConstitutedContext signature scope → K1uConstitutedRuleCode signature
  | unitElim {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | abstraction {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature (scope + 1) → K1uConstitutedRuleCode signature
  | application {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | sigmaPair {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | sigmaFirst {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | sigmaSecond {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | sumLeft {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | sumRight {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | sumElim {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature (scope + 1) → K1uConstitutedRuleCode signature
  | refl {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | identityElim {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedType signature (scope + 2) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | wSup {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | polynomialMap {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | wRec {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | typeReflexivity {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedRuleCode signature
  | typeSymmetry {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedRuleCode signature
  | typeTransitivity {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedRuleCode signature
  | termReflexivity {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedType signature scope → K1uConstitutedRuleCode signature
  | termSymmetry {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedType signature scope →
      K1uConstitutedRuleCode signature
  | termTransitivity {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedType signature scope → K1uConstitutedRuleCode signature
  | conversion {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedRuleCode signature
  | typeSigmaCongruence {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedType signature (scope + 1) → K1uConstitutedRuleCode signature
  | sigmaPairCongruence {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | typePiCongruence {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedType signature (scope + 1) → K1uConstitutedRuleCode signature
  | piAbstractionCongruence {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedType signature (scope + 1) → K1uConstitutedRuleCode signature
  | piApplicationCongruence {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) → K1uConstitutedRuleCode signature
  | sumLeftCongruence {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | sumRightCongruence {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaUnit {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | betaPi {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | betaPiTypedEndpoints {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | betaSigmaFirst {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaSigmaSecond {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaSumLeft {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | betaSumRight {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature (scope + 1) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | betaIdentity {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedType signature (scope + 2) →
      K1uConstitutedTerm signature scope → K1uConstitutedRuleCode signature
  | betaW {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaPolynomialMapConstant {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | betaPolynomialMapProduct {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope →
      K1uConstitutedPolynomial signature (scope + 1) →
      K1uConstitutedType signature scope → K1uConstitutedType signature scope →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | typeUniverse {scope} : K1uConstitutedContext signature scope →
      TowerLevel → K1uConstitutedRuleCode signature
  | typeEl {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedRuleCode signature
  | codeEmpty {scope} : K1uConstitutedContext signature scope →
      TowerLevel → K1uConstitutedRuleCode signature
  | codeUnit {scope} : K1uConstitutedContext signature scope →
      TowerLevel → K1uConstitutedRuleCode signature
  | codeSum {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedCanonicalCode signature scope level → K1uConstitutedRuleCode signature
  | codePi {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedCanonicalCode signature (scope + 1) level → K1uConstitutedRuleCode signature
  | codeSigma {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedCanonicalCode signature (scope + 1) level → K1uConstitutedRuleCode signature
  | codeIdentity {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | codeLift {scope} : K1uConstitutedContext signature scope →
      (lower : TowerLevel) → K1uConstitutedCanonicalCode signature scope lower →
      K1uConstitutedRuleCode signature
  | codeLowerUniverse {scope} : K1uConstitutedContext signature scope →
      TowerLevel → K1uConstitutedRuleCode signature
  | quote {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedRuleCode signature
  | elEmptyCompute {scope} : K1uConstitutedContext signature scope →
      TowerLevel → K1uConstitutedRuleCode signature
  | elUnitCompute {scope} : K1uConstitutedContext signature scope →
      TowerLevel → K1uConstitutedRuleCode signature
  | elSumCompute {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedCanonicalCode signature scope level → K1uConstitutedRuleCode signature
  | elPiCompute {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedCanonicalCode signature (scope + 1) level → K1uConstitutedRuleCode signature
  | elSigmaCompute {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedCanonicalCode signature (scope + 1) level → K1uConstitutedRuleCode signature
  | elIdentityCompute {scope} : K1uConstitutedContext signature scope →
      (level : TowerLevel) → K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedTerm signature scope → K1uConstitutedTerm signature scope →
      K1uConstitutedRuleCode signature
  | elLiftCompute {scope} : K1uConstitutedContext signature scope →
      (lower : TowerLevel) → K1uConstitutedCanonicalCode signature scope lower →
      K1uConstitutedRuleCode signature
  | elLowerUniverseCompute {scope} : K1uConstitutedContext signature scope →
      TowerLevel → K1uConstitutedRuleCode signature

def constituteK1uRelationArguments
    {signature : K1uObjectSignature} {scope arity : Nat} :
    K1uRelationArguments signature.extension scope arity →
      K1uConstitutedRelationArguments signature scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (constituteK1uType domain) (constituteK1uTerm term)
        (constituteK1uRelationArguments tail)

def projectK1uConstitutedRelationArguments
    {signature : K1uObjectSignature} {scope arity : Nat} :
    K1uConstitutedRelationArguments signature scope arity →
      K1uRelationArguments signature.extension scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (projectK1uType domain) (projectK1uTerm term)
        (projectK1uConstitutedRelationArguments tail)

@[simp] theorem project_constituteK1uRelationArguments
    {signature : K1uObjectSignature} {scope arity : Nat}
    (arguments : K1uRelationArguments signature.extension scope arity) :
    projectK1uConstitutedRelationArguments
        (constituteK1uRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1uRelationArguments.cons
        (projectK1uType (constituteK1uType domain))
        (projectK1uTerm (constituteK1uTerm term))
        (projectK1uConstitutedRelationArguments
          (constituteK1uRelationArguments tail)) =
        K1uRelationArguments.cons domain term tail
      rw [project_constituteK1uType, project_constituteK1uTerm,
        project_constituteK1uRelationArguments tail]

@[simp] theorem constitute_projectK1uRelationArguments
    {signature : K1uObjectSignature} {scope arity : Nat}
    (arguments : K1uConstitutedRelationArguments signature scope arity) :
    constituteK1uRelationArguments
        (projectK1uConstitutedRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1uConstitutedRelationArguments.cons
        (constituteK1uType (projectK1uType domain))
        (constituteK1uTerm (projectK1uTerm term))
        (constituteK1uRelationArguments
          (projectK1uConstitutedRelationArguments tail)) =
        K1uConstitutedRelationArguments.cons domain term tail
      rw [constitute_projectK1uType, constitute_projectK1uTerm,
        constitute_projectK1uRelationArguments tail]


def constituteK1uRuleCode {signature : K1uObjectSignature} :
    K1uRuleCode signature.extension → K1uConstitutedRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (constituteK1uContext c) (constituteK1uType a)
  | .typeEmpty c => .typeEmpty (constituteK1uContext c)
  | .typeUnit c => .typeUnit (constituteK1uContext c)
  | .typePi c a b => .typePi (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b)
  | .typeSigma c a b => .typeSigma (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b)
  | .typeSum c a b => .typeSum (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b)
  | .typeIdentity c a x y => .typeIdentity (constituteK1uContext c) (constituteK1uType a) (constituteK1uTerm x) (constituteK1uTerm y)
  | .typeRelation c symbol arguments => .typeRelation (constituteK1uContext c) symbol (constituteK1uRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (constituteK1uContext c) (constituteK1uType a)
  | .polynomialRecursive c => .polynomialRecursive (constituteK1uContext c)
  | .polynomialSum c p q => .polynomialSum (constituteK1uContext c) (constituteK1uPolynomial p) (constituteK1uPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (constituteK1uContext c) (constituteK1uType a) (constituteK1uPolynomial p)
  | .typeW c p => .typeW (constituteK1uContext c) (constituteK1uPolynomial p)
  | .variable c index => .variable (constituteK1uContext c) index
  | .emptyElim c a x => .emptyElim (constituteK1uContext c) (constituteK1uType a) (constituteK1uTerm x)
  | .unitIntro c => .unitIntro (constituteK1uContext c)
  | .unitElim c a x y => .unitElim (constituteK1uContext c)
      (constituteK1uType a) (constituteK1uTerm x) (constituteK1uTerm y)
  | .abstraction c a b x => .abstraction (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x)
  | .application c a b f x => .application (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm f) (constituteK1uTerm x)
  | .sigmaPair c a b x y => .sigmaPair (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x)
  | .sumLeft c a b x => .sumLeft (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x)
  | .sumRight c a b x => .sumRight (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x)
  | .sumElim c a b r x l h => .sumElim (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uType r) (constituteK1uTerm x) (constituteK1uTerm l) (constituteK1uTerm h)
  | .refl c a x => .refl (constituteK1uContext c) (constituteK1uType a) (constituteK1uTerm x)
  | .identityElim c a x y p m r => .identityElim (constituteK1uContext c) (constituteK1uType a) (constituteK1uTerm x) (constituteK1uTerm y) (constituteK1uTerm p) (constituteK1uType m) (constituteK1uTerm r)
  | .wSup c p x => .wSup (constituteK1uContext c) (constituteK1uPolynomial p) (constituteK1uTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (constituteK1uContext c) (constituteK1uPolynomial p) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm f) (constituteK1uTerm x)
  | .wRec c p a f x => .wRec (constituteK1uContext c) (constituteK1uPolynomial p) (constituteK1uType a) (constituteK1uTerm f) (constituteK1uTerm x)
  | .typeReflexivity c a => .typeReflexivity (constituteK1uContext c) (constituteK1uType a)
  | .typeSymmetry c a b => .typeSymmetry (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b)
  | .typeTransitivity c a b d => .typeTransitivity (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uType d)
  | .termReflexivity c x a => .termReflexivity (constituteK1uContext c) (constituteK1uTerm x) (constituteK1uType a)
  | .termSymmetry c x y a => .termSymmetry (constituteK1uContext c) (constituteK1uTerm x) (constituteK1uTerm y) (constituteK1uType a)
  | .termTransitivity c x y z a => .termTransitivity (constituteK1uContext c) (constituteK1uTerm x) (constituteK1uTerm y) (constituteK1uTerm z) (constituteK1uType a)
  | .conversion c x a b => .conversion (constituteK1uContext c) (constituteK1uTerm x) (constituteK1uType a) (constituteK1uType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y) (constituteK1uTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (constituteK1uContext c) (constituteK1uType a) (constituteK1uTerm x) (constituteK1uTerm y) (constituteK1uType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (constituteK1uContext c) (constituteK1uTerm f) (constituteK1uTerm g) (constituteK1uTerm x) (constituteK1uType a) (constituteK1uType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm f) (constituteK1uTerm x) (constituteK1uTerm y)
  | .betaUnit c a x => .betaUnit (constituteK1uContext c)
      (constituteK1uType a) (constituteK1uTerm x)
  | .betaPi c a b x y => .betaPi (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uTerm x) (constituteK1uTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uType r) (constituteK1uTerm l) (constituteK1uTerm h) (constituteK1uTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (constituteK1uContext c) (constituteK1uType a) (constituteK1uType b) (constituteK1uType r) (constituteK1uTerm l) (constituteK1uTerm h) (constituteK1uTerm x)
  | .betaIdentity c a x m r => .betaIdentity (constituteK1uContext c) (constituteK1uType a) (constituteK1uTerm x) (constituteK1uType m) (constituteK1uTerm r)
  | .betaW c p a f x => .betaW (constituteK1uContext c) (constituteK1uPolynomial p) (constituteK1uType a) (constituteK1uTerm f) (constituteK1uTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (constituteK1uContext c) (constituteK1uType a) (constituteK1uType s) (constituteK1uType t) (constituteK1uTerm f) (constituteK1uTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (constituteK1uContext c) (constituteK1uType s) (constituteK1uType t) (constituteK1uTerm f) (constituteK1uTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (constituteK1uContext c) (constituteK1uPolynomial p) (constituteK1uPolynomial q) (constituteK1uType s) (constituteK1uType t) (constituteK1uTerm f) (constituteK1uTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (constituteK1uContext c) (constituteK1uPolynomial p) (constituteK1uPolynomial q) (constituteK1uType s) (constituteK1uType t) (constituteK1uTerm f) (constituteK1uTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (constituteK1uContext c)
        (constituteK1uType a) (constituteK1uPolynomial p)
        (constituteK1uType s) (constituteK1uType t)
        (constituteK1uTerm f) (constituteK1uTerm x)
  | .typeUniverse c level => .typeUniverse (constituteK1uContext c) level
  | .typeEl c level code => .typeEl (constituteK1uContext c) level (constituteK1uCanonicalCode code)
  | .codeEmpty c level => .codeEmpty (constituteK1uContext c) level
  | .codeUnit c level => .codeUnit (constituteK1uContext c) level
  | .codeSum c level left right => .codeSum (constituteK1uContext c) level (constituteK1uCanonicalCode left) (constituteK1uCanonicalCode right)
  | .codePi c level domain codomain => .codePi (constituteK1uContext c) level (constituteK1uCanonicalCode domain) (constituteK1uCanonicalCode codomain)
  | .codeSigma c level domain codomain => .codeSigma (constituteK1uContext c) level (constituteK1uCanonicalCode domain) (constituteK1uCanonicalCode codomain)
  | .codeIdentity c level domain left right => .codeIdentity (constituteK1uContext c) level (constituteK1uCanonicalCode domain) (constituteK1uTerm left) (constituteK1uTerm right)
  | .codeLift c lower code => .codeLift (constituteK1uContext c) lower (constituteK1uCanonicalCode code)
  | .codeLowerUniverse c lower => .codeLowerUniverse (constituteK1uContext c) lower
  | .quote c level code => .quote (constituteK1uContext c) level (constituteK1uCanonicalCode code)
  | .elEmptyCompute c level => .elEmptyCompute (constituteK1uContext c) level
  | .elUnitCompute c level => .elUnitCompute (constituteK1uContext c) level
  | .elSumCompute c level left right => .elSumCompute (constituteK1uContext c) level (constituteK1uCanonicalCode left) (constituteK1uCanonicalCode right)
  | .elPiCompute c level domain codomain => .elPiCompute (constituteK1uContext c) level (constituteK1uCanonicalCode domain) (constituteK1uCanonicalCode codomain)
  | .elSigmaCompute c level domain codomain => .elSigmaCompute (constituteK1uContext c) level (constituteK1uCanonicalCode domain) (constituteK1uCanonicalCode codomain)
  | .elIdentityCompute c level domain left right => .elIdentityCompute (constituteK1uContext c) level (constituteK1uCanonicalCode domain) (constituteK1uTerm left) (constituteK1uTerm right)
  | .elLiftCompute c lower code => .elLiftCompute (constituteK1uContext c) lower (constituteK1uCanonicalCode code)
  | .elLowerUniverseCompute c lower => .elLowerUniverseCompute (constituteK1uContext c) lower

def projectK1uRuleCode {signature : K1uObjectSignature} :
    K1uConstitutedRuleCode signature → K1uRuleCode signature.extension
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (projectK1uContext c) (projectK1uType a)
  | .typeEmpty c => .typeEmpty (projectK1uContext c)
  | .typeUnit c => .typeUnit (projectK1uContext c)
  | .typePi c a b => .typePi (projectK1uContext c) (projectK1uType a) (projectK1uType b)
  | .typeSigma c a b => .typeSigma (projectK1uContext c) (projectK1uType a) (projectK1uType b)
  | .typeSum c a b => .typeSum (projectK1uContext c) (projectK1uType a) (projectK1uType b)
  | .typeIdentity c a x y => .typeIdentity (projectK1uContext c) (projectK1uType a) (projectK1uTerm x) (projectK1uTerm y)
  | .typeRelation c symbol arguments => .typeRelation (projectK1uContext c) symbol (projectK1uConstitutedRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (projectK1uContext c) (projectK1uType a)
  | .polynomialRecursive c => .polynomialRecursive (projectK1uContext c)
  | .polynomialSum c p q => .polynomialSum (projectK1uContext c) (projectK1uPolynomial p) (projectK1uPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (projectK1uContext c) (projectK1uType a) (projectK1uPolynomial p)
  | .typeW c p => .typeW (projectK1uContext c) (projectK1uPolynomial p)
  | .variable c index => .variable (projectK1uContext c) index
  | .emptyElim c a x => .emptyElim (projectK1uContext c) (projectK1uType a) (projectK1uTerm x)
  | .unitIntro c => .unitIntro (projectK1uContext c)
  | .unitElim c a x y => .unitElim (projectK1uContext c)
      (projectK1uType a) (projectK1uTerm x) (projectK1uTerm y)
  | .abstraction c a b x => .abstraction (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x)
  | .application c a b f x => .application (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm f) (projectK1uTerm x)
  | .sigmaPair c a b x y => .sigmaPair (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x)
  | .sumLeft c a b x => .sumLeft (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x)
  | .sumRight c a b x => .sumRight (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x)
  | .sumElim c a b r x l h => .sumElim (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uType r) (projectK1uTerm x) (projectK1uTerm l) (projectK1uTerm h)
  | .refl c a x => .refl (projectK1uContext c) (projectK1uType a) (projectK1uTerm x)
  | .identityElim c a x y p m r => .identityElim (projectK1uContext c) (projectK1uType a) (projectK1uTerm x) (projectK1uTerm y) (projectK1uTerm p) (projectK1uType m) (projectK1uTerm r)
  | .wSup c p x => .wSup (projectK1uContext c) (projectK1uPolynomial p) (projectK1uTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (projectK1uContext c) (projectK1uPolynomial p) (projectK1uType a) (projectK1uType b) (projectK1uTerm f) (projectK1uTerm x)
  | .wRec c p a f x => .wRec (projectK1uContext c) (projectK1uPolynomial p) (projectK1uType a) (projectK1uTerm f) (projectK1uTerm x)
  | .typeReflexivity c a => .typeReflexivity (projectK1uContext c) (projectK1uType a)
  | .typeSymmetry c a b => .typeSymmetry (projectK1uContext c) (projectK1uType a) (projectK1uType b)
  | .typeTransitivity c a b d => .typeTransitivity (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uType d)
  | .termReflexivity c x a => .termReflexivity (projectK1uContext c) (projectK1uTerm x) (projectK1uType a)
  | .termSymmetry c x y a => .termSymmetry (projectK1uContext c) (projectK1uTerm x) (projectK1uTerm y) (projectK1uType a)
  | .termTransitivity c x y z a => .termTransitivity (projectK1uContext c) (projectK1uTerm x) (projectK1uTerm y) (projectK1uTerm z) (projectK1uType a)
  | .conversion c x a b => .conversion (projectK1uContext c) (projectK1uTerm x) (projectK1uType a) (projectK1uType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y) (projectK1uTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (projectK1uContext c) (projectK1uType a) (projectK1uTerm x) (projectK1uTerm y) (projectK1uType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (projectK1uContext c) (projectK1uTerm f) (projectK1uTerm g) (projectK1uTerm x) (projectK1uType a) (projectK1uType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm f) (projectK1uTerm x) (projectK1uTerm y)
  | .betaUnit c a x => .betaUnit (projectK1uContext c)
      (projectK1uType a) (projectK1uTerm x)
  | .betaPi c a b x y => .betaPi (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uTerm x) (projectK1uTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uType r) (projectK1uTerm l) (projectK1uTerm h) (projectK1uTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (projectK1uContext c) (projectK1uType a) (projectK1uType b) (projectK1uType r) (projectK1uTerm l) (projectK1uTerm h) (projectK1uTerm x)
  | .betaIdentity c a x m r => .betaIdentity (projectK1uContext c) (projectK1uType a) (projectK1uTerm x) (projectK1uType m) (projectK1uTerm r)
  | .betaW c p a f x => .betaW (projectK1uContext c) (projectK1uPolynomial p) (projectK1uType a) (projectK1uTerm f) (projectK1uTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (projectK1uContext c) (projectK1uType a) (projectK1uType s) (projectK1uType t) (projectK1uTerm f) (projectK1uTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (projectK1uContext c) (projectK1uType s) (projectK1uType t) (projectK1uTerm f) (projectK1uTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (projectK1uContext c) (projectK1uPolynomial p) (projectK1uPolynomial q) (projectK1uType s) (projectK1uType t) (projectK1uTerm f) (projectK1uTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (projectK1uContext c) (projectK1uPolynomial p) (projectK1uPolynomial q) (projectK1uType s) (projectK1uType t) (projectK1uTerm f) (projectK1uTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (projectK1uContext c) (projectK1uType a)
        (projectK1uPolynomial p) (projectK1uType s) (projectK1uType t)
        (projectK1uTerm f) (projectK1uTerm x)
  | .typeUniverse c level => .typeUniverse (projectK1uContext c) level
  | .typeEl c level code => .typeEl (projectK1uContext c) level (projectK1uCanonicalCode code)
  | .codeEmpty c level => .codeEmpty (projectK1uContext c) level
  | .codeUnit c level => .codeUnit (projectK1uContext c) level
  | .codeSum c level left right => .codeSum (projectK1uContext c) level (projectK1uCanonicalCode left) (projectK1uCanonicalCode right)
  | .codePi c level domain codomain => .codePi (projectK1uContext c) level (projectK1uCanonicalCode domain) (projectK1uCanonicalCode codomain)
  | .codeSigma c level domain codomain => .codeSigma (projectK1uContext c) level (projectK1uCanonicalCode domain) (projectK1uCanonicalCode codomain)
  | .codeIdentity c level domain left right => .codeIdentity (projectK1uContext c) level (projectK1uCanonicalCode domain) (projectK1uTerm left) (projectK1uTerm right)
  | .codeLift c lower code => .codeLift (projectK1uContext c) lower (projectK1uCanonicalCode code)
  | .codeLowerUniverse c lower => .codeLowerUniverse (projectK1uContext c) lower
  | .quote c level code => .quote (projectK1uContext c) level (projectK1uCanonicalCode code)
  | .elEmptyCompute c level => .elEmptyCompute (projectK1uContext c) level
  | .elUnitCompute c level => .elUnitCompute (projectK1uContext c) level
  | .elSumCompute c level left right => .elSumCompute (projectK1uContext c) level (projectK1uCanonicalCode left) (projectK1uCanonicalCode right)
  | .elPiCompute c level domain codomain => .elPiCompute (projectK1uContext c) level (projectK1uCanonicalCode domain) (projectK1uCanonicalCode codomain)
  | .elSigmaCompute c level domain codomain => .elSigmaCompute (projectK1uContext c) level (projectK1uCanonicalCode domain) (projectK1uCanonicalCode codomain)
  | .elIdentityCompute c level domain left right => .elIdentityCompute (projectK1uContext c) level (projectK1uCanonicalCode domain) (projectK1uTerm left) (projectK1uTerm right)
  | .elLiftCompute c lower code => .elLiftCompute (projectK1uContext c) lower (projectK1uCanonicalCode code)
  | .elLowerUniverseCompute c lower => .elLowerUniverseCompute (projectK1uContext c) lower

@[simp] theorem project_constituteK1uRuleCode
    {signature : K1uObjectSignature} (code : K1uRuleCode signature.extension) :
    projectK1uRuleCode (constituteK1uRuleCode code) = code := by
  cases code <;>
    dsimp only [constituteK1uRuleCode, projectK1uRuleCode] <;>
    repeat' first
      | rw [project_constituteK1uContext]
      | rw [project_constituteK1uType]
      | rw [project_constituteK1uTerm]
      | rw [project_constituteK1uPolynomial]
      | rw [project_constituteK1uCanonicalCode]
      | rw [project_constituteK1uRelationArguments]

@[simp] theorem constitute_projectK1uRuleCode
    {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) :
    constituteK1uRuleCode (projectK1uRuleCode code) = code := by
  cases code <;>
    dsimp only [projectK1uRuleCode, constituteK1uRuleCode] <;>
    repeat' first
      | rw [constitute_projectK1uContext]
      | rw [constitute_projectK1uType]
      | rw [constitute_projectK1uTerm]
      | rw [constitute_projectK1uPolynomial]
      | rw [constitute_projectK1uCanonicalCode]
      | rw [constitute_projectK1uRelationArguments]

/-- Exact ordered target premises calculated from the constituted rule data. -/
def k1uConstitutedPremises {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) :
    List (K1uConstitutedJudgment signature) :=
  (K1uRuleCode.premises (projectK1uRuleCode code)).map constituteK1uJudgment

/-- Exact target conclusion calculated from the constituted rule data. -/
def k1uConstitutedConclusion {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) :
    K1uConstitutedJudgment signature :=
  constituteK1uJudgment (K1uRuleCode.conclusion (projectK1uRuleCode code))

theorem premises_constituteK1uRuleCode
    {signature : K1uObjectSignature} (code : K1uRuleCode signature.extension) :
    k1uConstitutedPremises (constituteK1uRuleCode code) =
      (K1uRuleCode.premises code).map constituteK1uJudgment := by
  unfold k1uConstitutedPremises
  rw [project_constituteK1uRuleCode]

theorem conclusion_constituteK1uRuleCode
    {signature : K1uObjectSignature} (code : K1uRuleCode signature.extension) :
    k1uConstitutedConclusion (constituteK1uRuleCode code) =
      constituteK1uJudgment (K1uRuleCode.conclusion code) := by
  unfold k1uConstitutedConclusion
  rw [project_constituteK1uRuleCode]

theorem project_constituteK1uJudgmentList
    {signature : K1uObjectSignature}
    (judgments : List (K1uJudgment signature.extension)) :
    (judgments.map constituteK1uJudgment).map projectK1uJudgment = judgments := by
  induction judgments with
  | nil => rfl
  | cons head tail ih =>
      change projectK1uJudgment (constituteK1uJudgment head) ::
          (tail.map constituteK1uJudgment).map projectK1uJudgment = head :: tail
      rw [project_constituteK1uJudgment head, ih]

theorem premises_projectK1uRuleCode
    {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) :
    (k1uConstitutedPremises code).map projectK1uJudgment =
      K1uRuleCode.premises (projectK1uRuleCode code) :=
  project_constituteK1uJudgmentList _

theorem conclusion_projectK1uRuleCode
    {signature : K1uObjectSignature}
    (code : K1uConstitutedRuleCode signature) :
    projectK1uJudgment (k1uConstitutedConclusion code) =
      K1uRuleCode.conclusion (projectK1uRuleCode code) := by
  unfold k1uConstitutedConclusion
  exact project_constituteK1uJudgment _

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedConclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_constituteK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_constituteK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uJudgmentList
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_projectK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_projectK1uRuleCode
/- AXIOM_AUDIT_END -/
