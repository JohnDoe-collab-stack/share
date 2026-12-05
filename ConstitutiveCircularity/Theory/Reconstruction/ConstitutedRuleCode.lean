import ConstitutiveCircularity.Theory.Reconstruction.RuleCode
import ConstitutiveCircularity.Theory.Reconstruction.ConstitutedJudgment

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
inductive K1pConstitutedRelationArguments
    (signature : K1pBindingSignature) : Nat → Nat → Type
  | nil {scope} : K1pConstitutedRelationArguments signature scope 0
  | cons {scope arity} :
      ConstitutedType signature scope →
      ConstitutedTerm signature scope →
      K1pConstitutedRelationArguments signature scope arity →
      K1pConstitutedRelationArguments signature scope (arity + 1)

/-- Closed target rule enumeration.  It has exactly the source constructors,
with every complete source object replaced by its constituted P9 target. -/
inductive K1pConstitutedRuleCode
    (signature : K1pBindingSignature) : Type
  | contextEmpty
  | contextExtend {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      K1pConstitutedRuleCode signature
  | typeEmpty {scope} :
      ConstitutedContext signature scope → K1pConstitutedRuleCode signature
  | typeUnit {scope} :
      ConstitutedContext signature scope → K1pConstitutedRuleCode signature
  | typePi {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | typeSigma {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | typeSum {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → K1pConstitutedRuleCode signature
  | typeIdentity {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | typeRelation {scope}
      (context : ConstitutedContext signature scope)
      (symbol : Fin signature.relationCount) :
      K1pConstitutedRelationArguments signature scope
        (signature.relationArity symbol) → K1pConstitutedRuleCode signature
  | polynomialConstant {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      K1pConstitutedRuleCode signature
  | polynomialRecursive {scope} :
      ConstitutedContext signature scope → K1pConstitutedRuleCode signature
  | polynomialSum {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope →
      ConstitutedPolynomial signature scope → K1pConstitutedRuleCode signature
  | polynomialProduct {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedPolynomial signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | typeW {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope → K1pConstitutedRuleCode signature
  | variable {scope} :
      ConstitutedContext signature scope → Fin scope →
      K1pConstitutedRuleCode signature
  | emptyElim {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → K1pConstitutedRuleCode signature
  | unitIntro {scope} :
      ConstitutedContext signature scope → K1pConstitutedRuleCode signature
  | unitElim {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | abstraction {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | application {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | sigmaPair {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | sigmaFirst {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | sigmaSecond {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | sumLeft {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | sumRight {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | sumElim {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope →
      ConstitutedTerm signature (scope + 1) →
      ConstitutedTerm signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | refl {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → K1pConstitutedRuleCode signature
  | identityElim {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      ConstitutedTerm signature scope → ConstitutedType signature (scope + 2) →
      ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | wSup {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | polynomialMap {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | wRec {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | typeReflexivity {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      K1pConstitutedRuleCode signature
  | typeSymmetry {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → K1pConstitutedRuleCode signature
  | typeTransitivity {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      K1pConstitutedRuleCode signature
  | termReflexivity {scope} :
      ConstitutedContext signature scope → ConstitutedTerm signature scope →
      ConstitutedType signature scope → K1pConstitutedRuleCode signature
  | termSymmetry {scope} :
      ConstitutedContext signature scope → ConstitutedTerm signature scope →
      ConstitutedTerm signature scope → ConstitutedType signature scope →
      K1pConstitutedRuleCode signature
  | termTransitivity {scope} :
      ConstitutedContext signature scope → ConstitutedTerm signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      ConstitutedType signature scope → K1pConstitutedRuleCode signature
  | conversion {scope} :
      ConstitutedContext signature scope → ConstitutedTerm signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      K1pConstitutedRuleCode signature
  | typeSigmaCongruence {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedType signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | sigmaPairCongruence {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      ConstitutedTerm signature scope → K1pConstitutedRuleCode signature
  | typePiCongruence {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedType signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | piAbstractionCongruence {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature (scope + 1) →
      ConstitutedTerm signature (scope + 1) →
      ConstitutedType signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | piApplicationCongruence {scope} :
      ConstitutedContext signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      ConstitutedTerm signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      K1pConstitutedRuleCode signature
  | sumLeftCongruence {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | sumRightCongruence {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaUnit {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → K1pConstitutedRuleCode signature
  | betaPi {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature (scope + 1) → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaPiTypedEndpoints {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature (scope + 1) → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaSigmaFirst {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaSigmaSecond {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature (scope + 1) →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaSumLeft {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature (scope + 1) →
      ConstitutedTerm signature (scope + 1) → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaSumRight {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature (scope + 1) →
      ConstitutedTerm signature (scope + 1) → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaIdentity {scope} :
      ConstitutedContext signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedType signature (scope + 2) →
      ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaW {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaPolynomialMapConstant {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope →
      ConstitutedPolynomial signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope →
      ConstitutedPolynomial signature scope →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature
  | betaPolynomialMapProduct {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope →
      ConstitutedPolynomial signature (scope + 1) →
      ConstitutedType signature scope → ConstitutedType signature scope →
      ConstitutedTerm signature scope → ConstitutedTerm signature scope →
      K1pConstitutedRuleCode signature

def constituteRelationArguments
    {signature : K1pBindingSignature} {scope arity : Nat} :
    K1pRelationArguments signature scope arity →
      K1pConstitutedRelationArguments signature scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (constituteType domain) (constituteTerm term)
        (constituteRelationArguments tail)

def projectConstitutedRelationArguments
    {signature : K1pBindingSignature} {scope arity : Nat} :
    K1pConstitutedRelationArguments signature scope arity →
      K1pRelationArguments signature scope arity
  | .nil => .nil
  | .cons domain term tail =>
      .cons (projectType domain) (projectTerm term)
        (projectConstitutedRelationArguments tail)

@[simp] theorem project_constituteRelationArguments
    {signature : K1pBindingSignature} {scope arity : Nat}
    (arguments : K1pRelationArguments signature scope arity) :
    projectConstitutedRelationArguments
        (constituteRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1pRelationArguments.cons
        (projectType (constituteType domain))
        (projectTerm (constituteTerm term))
        (projectConstitutedRelationArguments
          (constituteRelationArguments tail)) =
        K1pRelationArguments.cons domain term tail
      rw [project_constituteType, project_constituteTerm,
        project_constituteRelationArguments tail]

@[simp] theorem constitute_projectRelationArguments
    {signature : K1pBindingSignature} {scope arity : Nat}
    (arguments : K1pConstitutedRelationArguments signature scope arity) :
    constituteRelationArguments
        (projectConstitutedRelationArguments arguments) = arguments :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change K1pConstitutedRelationArguments.cons
        (constituteType (projectType domain))
        (constituteTerm (projectTerm term))
        (constituteRelationArguments
          (projectConstitutedRelationArguments tail)) =
        K1pConstitutedRelationArguments.cons domain term tail
      rw [constitute_projectType, constitute_projectTerm,
        constitute_projectRelationArguments tail]

def constituteRuleCode {signature : K1pBindingSignature} :
    K1pRuleCode signature → K1pConstitutedRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (constituteContext c) (constituteType a)
  | .typeEmpty c => .typeEmpty (constituteContext c)
  | .typeUnit c => .typeUnit (constituteContext c)
  | .typePi c a b => .typePi (constituteContext c) (constituteType a) (constituteType b)
  | .typeSigma c a b => .typeSigma (constituteContext c) (constituteType a) (constituteType b)
  | .typeSum c a b => .typeSum (constituteContext c) (constituteType a) (constituteType b)
  | .typeIdentity c a x y => .typeIdentity (constituteContext c) (constituteType a) (constituteTerm x) (constituteTerm y)
  | .typeRelation c symbol arguments => .typeRelation (constituteContext c) symbol (constituteRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (constituteContext c) (constituteType a)
  | .polynomialRecursive c => .polynomialRecursive (constituteContext c)
  | .polynomialSum c p q => .polynomialSum (constituteContext c) (constitutePolynomial p) (constitutePolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (constituteContext c) (constituteType a) (constitutePolynomial p)
  | .typeW c p => .typeW (constituteContext c) (constitutePolynomial p)
  | .variable c index => .variable (constituteContext c) index
  | .emptyElim c a x => .emptyElim (constituteContext c) (constituteType a) (constituteTerm x)
  | .unitIntro c => .unitIntro (constituteContext c)
  | .unitElim c a x y => .unitElim (constituteContext c)
      (constituteType a) (constituteTerm x) (constituteTerm y)
  | .abstraction c a b x => .abstraction (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x)
  | .application c a b f x => .application (constituteContext c) (constituteType a) (constituteType b) (constituteTerm f) (constituteTerm x)
  | .sigmaPair c a b x y => .sigmaPair (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x)
  | .sumLeft c a b x => .sumLeft (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x)
  | .sumRight c a b x => .sumRight (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x)
  | .sumElim c a b r x l h => .sumElim (constituteContext c) (constituteType a) (constituteType b) (constituteType r) (constituteTerm x) (constituteTerm l) (constituteTerm h)
  | .refl c a x => .refl (constituteContext c) (constituteType a) (constituteTerm x)
  | .identityElim c a x y p m r => .identityElim (constituteContext c) (constituteType a) (constituteTerm x) (constituteTerm y) (constituteTerm p) (constituteType m) (constituteTerm r)
  | .wSup c p x => .wSup (constituteContext c) (constitutePolynomial p) (constituteTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (constituteContext c) (constitutePolynomial p) (constituteType a) (constituteType b) (constituteTerm f) (constituteTerm x)
  | .wRec c p a f x => .wRec (constituteContext c) (constitutePolynomial p) (constituteType a) (constituteTerm f) (constituteTerm x)
  | .typeReflexivity c a => .typeReflexivity (constituteContext c) (constituteType a)
  | .typeSymmetry c a b => .typeSymmetry (constituteContext c) (constituteType a) (constituteType b)
  | .typeTransitivity c a b d => .typeTransitivity (constituteContext c) (constituteType a) (constituteType b) (constituteType d)
  | .termReflexivity c x a => .termReflexivity (constituteContext c) (constituteTerm x) (constituteType a)
  | .termSymmetry c x y a => .termSymmetry (constituteContext c) (constituteTerm x) (constituteTerm y) (constituteType a)
  | .termTransitivity c x y z a => .termTransitivity (constituteContext c) (constituteTerm x) (constituteTerm y) (constituteTerm z) (constituteType a)
  | .conversion c x a b => .conversion (constituteContext c) (constituteTerm x) (constituteType a) (constituteType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (constituteContext c) (constituteType a) (constituteType b) (constituteType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y) (constituteTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (constituteContext c) (constituteType a) (constituteType b) (constituteType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (constituteContext c) (constituteType a) (constituteTerm x) (constituteTerm y) (constituteType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (constituteContext c) (constituteTerm f) (constituteTerm g) (constituteTerm x) (constituteType a) (constituteType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (constituteContext c) (constituteType a) (constituteType b) (constituteTerm f) (constituteTerm x) (constituteTerm y)
  | .betaUnit c a x => .betaUnit (constituteContext c)
      (constituteType a) (constituteTerm x)
  | .betaPi c a b x y => .betaPi (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (constituteContext c) (constituteType a) (constituteType b) (constituteTerm x) (constituteTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (constituteContext c) (constituteType a) (constituteType b) (constituteType r) (constituteTerm l) (constituteTerm h) (constituteTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (constituteContext c) (constituteType a) (constituteType b) (constituteType r) (constituteTerm l) (constituteTerm h) (constituteTerm x)
  | .betaIdentity c a x m r => .betaIdentity (constituteContext c) (constituteType a) (constituteTerm x) (constituteType m) (constituteTerm r)
  | .betaW c p a f x => .betaW (constituteContext c) (constitutePolynomial p) (constituteType a) (constituteTerm f) (constituteTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (constituteContext c) (constituteType a) (constituteType s) (constituteType t) (constituteTerm f) (constituteTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (constituteContext c) (constituteType s) (constituteType t) (constituteTerm f) (constituteTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (constituteContext c) (constitutePolynomial p) (constitutePolynomial q) (constituteType s) (constituteType t) (constituteTerm f) (constituteTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (constituteContext c) (constitutePolynomial p) (constitutePolynomial q) (constituteType s) (constituteType t) (constituteTerm f) (constituteTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (constituteContext c) (constituteType a)
        (constitutePolynomial p) (constituteType s) (constituteType t)
        (constituteTerm f) (constituteTerm x)

def projectRuleCode {signature : K1pBindingSignature} :
    K1pConstitutedRuleCode signature → K1pRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (projectContext c) (projectType a)
  | .typeEmpty c => .typeEmpty (projectContext c)
  | .typeUnit c => .typeUnit (projectContext c)
  | .typePi c a b => .typePi (projectContext c) (projectType a) (projectType b)
  | .typeSigma c a b => .typeSigma (projectContext c) (projectType a) (projectType b)
  | .typeSum c a b => .typeSum (projectContext c) (projectType a) (projectType b)
  | .typeIdentity c a x y => .typeIdentity (projectContext c) (projectType a) (projectTerm x) (projectTerm y)
  | .typeRelation c symbol arguments => .typeRelation (projectContext c) symbol (projectConstitutedRelationArguments arguments)
  | .polynomialConstant c a => .polynomialConstant (projectContext c) (projectType a)
  | .polynomialRecursive c => .polynomialRecursive (projectContext c)
  | .polynomialSum c p q => .polynomialSum (projectContext c) (projectPolynomial p) (projectPolynomial q)
  | .polynomialProduct c a p => .polynomialProduct (projectContext c) (projectType a) (projectPolynomial p)
  | .typeW c p => .typeW (projectContext c) (projectPolynomial p)
  | .variable c index => .variable (projectContext c) index
  | .emptyElim c a x => .emptyElim (projectContext c) (projectType a) (projectTerm x)
  | .unitIntro c => .unitIntro (projectContext c)
  | .unitElim c a x y => .unitElim (projectContext c)
      (projectType a) (projectTerm x) (projectTerm y)
  | .abstraction c a b x => .abstraction (projectContext c) (projectType a) (projectType b) (projectTerm x)
  | .application c a b f x => .application (projectContext c) (projectType a) (projectType b) (projectTerm f) (projectTerm x)
  | .sigmaPair c a b x y => .sigmaPair (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y)
  | .sigmaFirst c a b x => .sigmaFirst (projectContext c) (projectType a) (projectType b) (projectTerm x)
  | .sigmaSecond c a b x => .sigmaSecond (projectContext c) (projectType a) (projectType b) (projectTerm x)
  | .sumLeft c a b x => .sumLeft (projectContext c) (projectType a) (projectType b) (projectTerm x)
  | .sumRight c a b x => .sumRight (projectContext c) (projectType a) (projectType b) (projectTerm x)
  | .sumElim c a b r x l h => .sumElim (projectContext c) (projectType a) (projectType b) (projectType r) (projectTerm x) (projectTerm l) (projectTerm h)
  | .refl c a x => .refl (projectContext c) (projectType a) (projectTerm x)
  | .identityElim c a x y p m r => .identityElim (projectContext c) (projectType a) (projectTerm x) (projectTerm y) (projectTerm p) (projectType m) (projectTerm r)
  | .wSup c p x => .wSup (projectContext c) (projectPolynomial p) (projectTerm x)
  | .polynomialMap c p a b f x => .polynomialMap (projectContext c) (projectPolynomial p) (projectType a) (projectType b) (projectTerm f) (projectTerm x)
  | .wRec c p a f x => .wRec (projectContext c) (projectPolynomial p) (projectType a) (projectTerm f) (projectTerm x)
  | .typeReflexivity c a => .typeReflexivity (projectContext c) (projectType a)
  | .typeSymmetry c a b => .typeSymmetry (projectContext c) (projectType a) (projectType b)
  | .typeTransitivity c a b d => .typeTransitivity (projectContext c) (projectType a) (projectType b) (projectType d)
  | .termReflexivity c x a => .termReflexivity (projectContext c) (projectTerm x) (projectType a)
  | .termSymmetry c x y a => .termSymmetry (projectContext c) (projectTerm x) (projectTerm y) (projectType a)
  | .termTransitivity c x y z a => .termTransitivity (projectContext c) (projectTerm x) (projectTerm y) (projectTerm z) (projectType a)
  | .conversion c x a b => .conversion (projectContext c) (projectTerm x) (projectType a) (projectType b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (projectContext c) (projectType a) (projectType b) (projectType d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y) (projectTerm z)
  | .typePiCongruence c a b d => .typePiCongruence (projectContext c) (projectType a) (projectType b) (projectType d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (projectContext c) (projectType a) (projectTerm x) (projectTerm y) (projectType b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (projectContext c) (projectTerm f) (projectTerm g) (projectTerm x) (projectType a) (projectType b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (projectContext c) (projectType a) (projectType b) (projectTerm f) (projectTerm x) (projectTerm y)
  | .betaUnit c a x => .betaUnit (projectContext c)
      (projectType a) (projectTerm x)
  | .betaPi c a b x y => .betaPi (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (projectContext c) (projectType a) (projectType b) (projectTerm x) (projectTerm y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (projectContext c) (projectType a) (projectType b) (projectType r) (projectTerm l) (projectTerm h) (projectTerm x)
  | .betaSumRight c a b r l h x => .betaSumRight (projectContext c) (projectType a) (projectType b) (projectType r) (projectTerm l) (projectTerm h) (projectTerm x)
  | .betaIdentity c a x m r => .betaIdentity (projectContext c) (projectType a) (projectTerm x) (projectType m) (projectTerm r)
  | .betaW c p a f x => .betaW (projectContext c) (projectPolynomial p) (projectType a) (projectTerm f) (projectTerm x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (projectContext c) (projectType a) (projectType s) (projectType t) (projectTerm f) (projectTerm x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (projectContext c) (projectType s) (projectType t) (projectTerm f) (projectTerm x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (projectContext c) (projectPolynomial p) (projectPolynomial q) (projectType s) (projectType t) (projectTerm f) (projectTerm x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (projectContext c) (projectPolynomial p) (projectPolynomial q) (projectType s) (projectType t) (projectTerm f) (projectTerm x)
  | .betaPolynomialMapProduct c a p s t f x =>
      .betaPolynomialMapProduct (projectContext c) (projectType a)
        (projectPolynomial p) (projectType s) (projectType t)
        (projectTerm f) (projectTerm x)

@[simp] theorem project_constituteRuleCode
    {signature : K1pBindingSignature} (code : K1pRuleCode signature) :
    projectRuleCode (constituteRuleCode code) = code := by
  cases code <;>
    dsimp only [constituteRuleCode, projectRuleCode] <;>
    repeat' first
      | rw [project_constituteContext]
      | rw [project_constituteType]
      | rw [project_constituteTerm]
      | rw [project_constitutePolynomial]
      | rw [project_constituteRelationArguments]

@[simp] theorem constitute_projectRuleCode
    {signature : K1pBindingSignature}
    (code : K1pConstitutedRuleCode signature) :
    constituteRuleCode (projectRuleCode code) = code := by
  cases code <;>
    dsimp only [projectRuleCode, constituteRuleCode] <;>
    repeat' first
      | rw [constitute_projectContext]
      | rw [constitute_projectType]
      | rw [constitute_projectTerm]
      | rw [constitute_projectPolynomial]
      | rw [constitute_projectRelationArguments]

/-- Exact ordered target premises calculated from the constituted rule data. -/
def constitutedPremises {signature : K1pBindingSignature}
    (code : K1pConstitutedRuleCode signature) :
    List (K1pConstitutedJudgment signature) :=
  (K1pRuleCode.premises (projectRuleCode code)).map constituteJudgment

/-- Exact target conclusion calculated from the constituted rule data. -/
def constitutedConclusion {signature : K1pBindingSignature}
    (code : K1pConstitutedRuleCode signature) :
    K1pConstitutedJudgment signature :=
  constituteJudgment (K1pRuleCode.conclusion (projectRuleCode code))

theorem premises_constituteRuleCode
    {signature : K1pBindingSignature} (code : K1pRuleCode signature) :
    constitutedPremises (constituteRuleCode code) =
      (K1pRuleCode.premises code).map constituteJudgment := by
  unfold constitutedPremises
  rw [project_constituteRuleCode]

theorem conclusion_constituteRuleCode
    {signature : K1pBindingSignature} (code : K1pRuleCode signature) :
    constitutedConclusion (constituteRuleCode code) =
      constituteJudgment (K1pRuleCode.conclusion code) := by
  unfold constitutedConclusion
  rw [project_constituteRuleCode]

theorem project_constituteJudgmentList
    {signature : K1pBindingSignature}
    (judgments : List (K1pJudgment signature)) :
    (judgments.map constituteJudgment).map projectJudgment = judgments := by
  induction judgments with
  | nil => rfl
  | cons head tail ih =>
      change projectJudgment (constituteJudgment head) ::
          (tail.map constituteJudgment).map projectJudgment = head :: tail
      rw [project_constituteJudgment head, ih]

theorem premises_projectRuleCode
    {signature : K1pBindingSignature}
    (code : K1pConstitutedRuleCode signature) :
    (constitutedPremises code).map projectJudgment =
      K1pRuleCode.premises (projectRuleCode code) :=
  project_constituteJudgmentList _

theorem conclusion_projectRuleCode
    {signature : K1pBindingSignature}
    (code : K1pConstitutedRuleCode signature) :
    projectJudgment (constitutedConclusion code) =
      K1pRuleCode.conclusion (projectRuleCode code) := by
  unfold constitutedConclusion
  exact project_constituteJudgment _

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.projectConstitutedRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedConclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_constituteRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_constituteRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteJudgmentList
#print axioms ConstitutiveSearch.TheoryReconstruction.premises_projectRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.conclusion_projectRuleCode
/- AXIOM_AUDIT_END -/
