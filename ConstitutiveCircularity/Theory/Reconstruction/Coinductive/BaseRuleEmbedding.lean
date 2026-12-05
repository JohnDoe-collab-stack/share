import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Theory

/-!
# Structural embedding of all P12 rules into `K₁∞`

All 60 source constructors are mapped explicitly to their re-instantiated
`K₁∞` counterparts. The exhaustive match is the authority that prevents an
omitted base rule from being hidden by a wrapper constructor.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exhaustive structural image of every base rule code. -/
def embedK1pInK1InfinityRuleCode
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    K1pRuleCode base.signature → K1InfinityRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend c a => .contextExtend (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a)
  | .typeEmpty c => .typeEmpty (embedK1pInK1InfinityContext signature c)
  | .typeUnit c => .typeUnit (embedK1pInK1InfinityContext signature c)
  | .typePi c a b => .typePi (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b)
  | .typeSigma c a b => .typeSigma (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b)
  | .typeSum c a b => .typeSum (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b)
  | .typeIdentity c a x y => .typeIdentity (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .typeRelation c symbol arguments => .typeRelation (embedK1pInK1InfinityContext signature c) symbol (embedK1pInK1InfinityRelationArguments signature arguments)
  | .polynomialConstant c a => .polynomialConstant (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a)
  | .polynomialRecursive c => .polynomialRecursive (embedK1pInK1InfinityContext signature c)
  | .polynomialSum c p q => .polynomialSum (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p) (embedK1pInK1InfinityPolynomial signature q)
  | .polynomialProduct c a p => .polynomialProduct (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityPolynomial signature p)
  | .typeW c p => .typeW (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p)
  | .variable c index => .variable (embedK1pInK1InfinityContext signature c) index
  | .emptyElim c a x => .emptyElim (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature x)
  | .unitIntro c => .unitIntro (embedK1pInK1InfinityContext signature c)
  | .unitElim c a x y => .unitElim (embedK1pInK1InfinityContext signature c)
      (embedK1pInK1InfinityType signature a)
      (embedK1pInK1InfinityTerm signature x)
      (embedK1pInK1InfinityTerm signature y)
  | .abstraction c a b x => .abstraction (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x)
  | .application c a b f x => .application (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .sigmaPair c a b x y => .sigmaPair (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .sigmaFirst c a b x => .sigmaFirst (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x)
  | .sigmaSecond c a b x => .sigmaSecond (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x)
  | .sumLeft c a b x => .sumLeft (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x)
  | .sumRight c a b x => .sumRight (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x)
  | .sumElim c a b r x l h => .sumElim (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityType signature r) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature l) (embedK1pInK1InfinityTerm signature h)
  | .refl c a x => .refl (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature x)
  | .identityElim c a x y p m r => .identityElim (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y) (embedK1pInK1InfinityTerm signature p) (embedK1pInK1InfinityType signature m) (embedK1pInK1InfinityTerm signature r)
  | .wSup c p x => .wSup (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p) (embedK1pInK1InfinityTerm signature x)
  | .polynomialMap c p a b f x => .polynomialMap (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .wRec c p a f x => .wRec (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .typeReflexivity c a => .typeReflexivity (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a)
  | .typeSymmetry c a b => .typeSymmetry (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b)
  | .typeTransitivity c a b d => .typeTransitivity (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityType signature d)
  | .termReflexivity c x a => .termReflexivity (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityType signature a)
  | .termSymmetry c x y a => .termSymmetry (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y) (embedK1pInK1InfinityType signature a)
  | .termTransitivity c x y z a => .termTransitivity (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y) (embedK1pInK1InfinityTerm signature z) (embedK1pInK1InfinityType signature a)
  | .conversion c x a b => .conversion (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b)
  | .typeSigmaCongruence c a b d => .typeSigmaCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityType signature d)
  | .sigmaPairCongruence c a b x y z => .sigmaPairCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y) (embedK1pInK1InfinityTerm signature z)
  | .typePiCongruence c a b d => .typePiCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityType signature d)
  | .piAbstractionCongruence c a x y b => .piAbstractionCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y) (embedK1pInK1InfinityType signature b)
  | .piApplicationCongruence c f g x a b => .piApplicationCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature g) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b)
  | .sumLeftCongruence c a b x y => .sumLeftCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .sumRightCongruence c a b x y => .sumRightCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .nondependentApplicationArgumentCongruence c a b f x y => .nondependentApplicationArgumentCongruence (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .betaUnit c a x => .betaUnit (embedK1pInK1InfinityContext signature c)
      (embedK1pInK1InfinityType signature a)
      (embedK1pInK1InfinityTerm signature x)
  | .betaPi c a b x y => .betaPi (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .betaPiTypedEndpoints c a b x y => .betaPiTypedEndpoints (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .betaSigmaFirst c a b x y => .betaSigmaFirst (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .betaSigmaSecond c a b x y => .betaSigmaSecond (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityTerm signature y)
  | .betaSumLeft c a b r l h x => .betaSumLeft (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityType signature r) (embedK1pInK1InfinityTerm signature l) (embedK1pInK1InfinityTerm signature h) (embedK1pInK1InfinityTerm signature x)
  | .betaSumRight c a b r l h x => .betaSumRight (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature b) (embedK1pInK1InfinityType signature r) (embedK1pInK1InfinityTerm signature l) (embedK1pInK1InfinityTerm signature h) (embedK1pInK1InfinityTerm signature x)
  | .betaIdentity c a x m r => .betaIdentity (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature x) (embedK1pInK1InfinityType signature m) (embedK1pInK1InfinityTerm signature r)
  | .betaW c p a f x => .betaW (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .betaPolynomialMapConstant c a s t f x => .betaPolynomialMapConstant (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature a) (embedK1pInK1InfinityType signature s) (embedK1pInK1InfinityType signature t) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .betaPolynomialMapRecursive c s t f x => .betaPolynomialMapRecursive (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityType signature s) (embedK1pInK1InfinityType signature t) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .betaPolynomialMapSumLeft c p q s t f x => .betaPolynomialMapSumLeft (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p) (embedK1pInK1InfinityPolynomial signature q) (embedK1pInK1InfinityType signature s) (embedK1pInK1InfinityType signature t) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .betaPolynomialMapSumRight c p q s t f x => .betaPolynomialMapSumRight (embedK1pInK1InfinityContext signature c) (embedK1pInK1InfinityPolynomial signature p) (embedK1pInK1InfinityPolynomial signature q) (embedK1pInK1InfinityType signature s) (embedK1pInK1InfinityType signature t) (embedK1pInK1InfinityTerm signature f) (embedK1pInK1InfinityTerm signature x)
  | .betaPolynomialMapProduct c a p s t f x => .betaPolynomialMapProduct
      (embedK1pInK1InfinityContext signature c)
      (embedK1pInK1InfinityType signature a)
      (embedK1pInK1InfinityPolynomial signature p)
      (embedK1pInK1InfinityType signature s)
      (embedK1pInK1InfinityType signature t)
      (embedK1pInK1InfinityTerm signature f)
      (embedK1pInK1InfinityTerm signature x)

theorem embedK1pInK1InfinityRelationFormationPremises
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope arity : Nat} (context : K1pContext base.signature scope)
    (arguments : K1pRelationArguments base.signature scope arity) :
    List.map (embedK1pInK1InfinityJudgment signature)
        (arguments.formationPremises context) =
      (embedK1pInK1InfinityRelationArguments signature arguments).formationPremises
        (embedK1pInK1InfinityContext signature context) :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail => by
      change _ :: _ :: List.map (embedK1pInK1InfinityJudgment signature)
          (tail.formationPremises context) =
        _ :: _ ::
          (embedK1pInK1InfinityRelationArguments signature tail).formationPremises
            (embedK1pInK1InfinityContext signature context)
      rw [embedK1pInK1InfinityRelationFormationPremises context tail]
      rfl

theorem embedK1pInK1InfinityIdentityMotiveContext
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (domain : K1pRawType base.signature scope)
    (left : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityContext signature
        (K1pRuleSupport.identityMotiveContext context domain left) =
      K1InfinityRuleSupport.identityMotiveContext
        (embedK1pInK1InfinityContext signature context)
        (embedK1pInK1InfinityType signature domain)
        (embedK1pInK1InfinityTerm signature left) := by
  unfold K1pRuleSupport.identityMotiveContext
    K1InfinityRuleSupport.identityMotiveContext
  dsimp only
  rw [embedK1pInK1InfinityContext_append, embedK1pInK1InfinityContext_append]
  change _ =
    ((embedK1pInK1InfinityContext signature context).append
      (embedK1pInK1InfinityType signature domain)).append
        ((K1InfinityRawType.rename (K1InfinityRenaming.weaken scope)
          (embedK1pInK1InfinityType signature domain)).identity
          (K1InfinityRawTerm.rename (K1InfinityRenaming.weaken scope)
            (embedK1pInK1InfinityTerm signature left))
          (K1InfinityRawTerm.variable ⟨0, Nat.zero_lt_succ scope⟩))
  rw [embedK1pInK1InfinityType]
  rw [embedK1pInK1InfinityType_rename, embedK1pInK1InfinityTerm_rename]
  rw [k1pRenaming_weaken_eq_k1InfinityRenaming_weaken]
  rw [embedK1pInK1InfinityTerm]

theorem embedK1pInK1InfinityIdentityReflexiveType
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (motive : K1pRawType base.signature (scope + 2))
    (left : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityType signature
        (K1pRuleSupport.identityReflexiveType motive left) =
      K1InfinityRuleSupport.identityReflexiveType
        (embedK1pInK1InfinityType signature motive)
        (embedK1pInK1InfinityTerm signature left) := by
  unfold K1pRuleSupport.identityReflexiveType
    K1InfinityRuleSupport.identityReflexiveType
  exact embedK1pInK1InfinityType_instantiateTwo signature motive left (.refl left)

theorem embedK1pInK1InfinityIdentityResultType
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (motive : K1pRawType base.signature (scope + 2))
    (right proof : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityType signature
        (K1pRuleSupport.identityResultType motive right proof) =
      K1InfinityRuleSupport.identityResultType
        (embedK1pInK1InfinityType signature motive)
        (embedK1pInK1InfinityTerm signature right)
        (embedK1pInK1InfinityTerm signature proof) := by
  unfold K1pRuleSupport.identityResultType
    K1InfinityRuleSupport.identityResultType
  exact embedK1pInK1InfinityType_instantiateTwo signature motive right proof

theorem embedK1pInK1InfinityWRecursiveFunction
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (code : K1pPolynomialCode base.signature scope)
    (result : K1pRawType base.signature scope)
    (step : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityTerm signature
        (K1pRuleSupport.wRecursiveFunction code result step) =
      K1InfinityRuleSupport.wRecursiveFunction
        (embedK1pInK1InfinityPolynomial signature code)
        (embedK1pInK1InfinityType signature result)
        (embedK1pInK1InfinityTerm signature step) := by
  unfold K1pRuleSupport.wRecursiveFunction
    K1InfinityRuleSupport.wRecursiveFunction
  simp only [embedK1pInK1InfinityTerm, embedK1pInK1InfinityType]
  rw [embedK1pInK1InfinityPolynomial_rename,
    embedK1pInK1InfinityType_rename, embedK1pInK1InfinityTerm_rename]
  rw [k1pRenaming_weaken_eq_k1InfinityRenaming_weaken]

theorem embedK1pInK1InfinityPolynomialProductMapResult
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base)
    {scope : Nat} (domain : K1pRawType base.signature scope)
    (body : K1pPolynomialCode base.signature (scope + 1))
    (source target : K1pRawType base.signature scope)
    (function layer : K1pRawTerm base.signature scope) :
    embedK1pInK1InfinityTerm signature
        (K1pRuleSupport.polynomialProductMapResult
          domain body source target function layer) =
      K1InfinityRuleSupport.polynomialProductMapResult
        (embedK1pInK1InfinityType signature domain)
        (embedK1pInK1InfinityPolynomial signature body)
        (embedK1pInK1InfinityType signature source)
        (embedK1pInK1InfinityType signature target)
        (embedK1pInK1InfinityTerm signature function)
        (embedK1pInK1InfinityTerm signature layer) := by
  unfold K1pRuleSupport.polynomialProductMapResult
    K1InfinityRuleSupport.polynomialProductMapResult
  simp only [embedK1pInK1InfinityTerm]
  rw [embedK1pInK1InfinityType_rename, embedK1pInK1InfinityType_rename,
    embedK1pInK1InfinityTerm_rename, embedK1pInK1InfinityTerm_rename]
  rw [k1pRenaming_weaken_eq_k1InfinityRenaming_weaken]

theorem embedK1pInK1InfinityRuleCode_premises
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    (code : K1pRuleCode base.signature) :
    List.map (embedK1pInK1InfinityJudgment signature) code.premises =
      (embedK1pInK1InfinityRuleCode signature code).premises := by
  cases code <;>
    dsimp only [K1pRuleCode.premises, K1pRuleCode.formationPrefix,
      K1pRuleCode.specificPremises, K1InfinityRuleCode.premises,
      K1InfinityRuleCode.formationPrefix, K1InfinityRuleCode.specificPremises,
      embedK1pInK1InfinityRuleCode, embedK1pInK1InfinityJudgment, List.map,
      embedK1pInK1InfinityContext, embedK1pInK1InfinityType,
      embedK1pInK1InfinityTerm, embedK1pInK1InfinityRelationArguments,
      embedK1pInK1InfinityPolynomial, List.append]
  all_goals
    repeat
      first
      | rw [List.map_cons]
      | rw [List.map_nil]
      | rw [List.nil_append]
      | rw [List.cons_append]
      | rw [embedK1pInK1InfinityJudgment]
      | rw [embedK1pInK1InfinityContext]
      | rw [embedK1pInK1InfinityType]
      | rw [embedK1pInK1InfinityTerm]
      | rw [embedK1pInK1InfinityPolynomial]
      | rw [embedK1pInK1InfinityContext_append]
      | rw [embedK1pInK1InfinityContext_lookup]
      | rw [embedK1pInK1InfinityType_instantiate]
      | rw [embedK1pInK1InfinityTerm_instantiate]
      | rw [embedK1pInK1InfinityPolynomial_action]
      | rw [k1pRenaming_weaken_eq_k1InfinityRenaming_weaken]
      | rw [embedK1pInK1InfinityRelationFormationPremises]
      | rw [embedK1pInK1InfinityIdentityMotiveContext]
      | rw [embedK1pInK1InfinityIdentityReflexiveType]
      | rw [embedK1pInK1InfinityIdentityResultType]
      | rw [embedK1pInK1InfinityWRecursiveFunction]
      | rw [embedK1pInK1InfinityPolynomialProductMapResult]
      | rw [embedK1pInK1InfinityType_rename]
      | rw [embedK1pInK1InfinityTerm_rename]
      | rw [embedK1pInK1InfinityPolynomial_rename]
      | rfl

theorem embedK1pInK1InfinityRuleCode_conclusion
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    (code : K1pRuleCode base.signature) :
    embedK1pInK1InfinityJudgment signature code.conclusion =
      (embedK1pInK1InfinityRuleCode signature code).conclusion := by
  cases code <;>
    dsimp only [K1pRuleCode.conclusion, K1InfinityRuleCode.conclusion,
      embedK1pInK1InfinityRuleCode, embedK1pInK1InfinityJudgment,
      embedK1pInK1InfinityContext, embedK1pInK1InfinityType,
      embedK1pInK1InfinityTerm, embedK1pInK1InfinityPolynomial,
      List.map, List.append]
  all_goals
    repeat
      first
      | rw [embedK1pInK1InfinityJudgment]
      | rw [embedK1pInK1InfinityContext]
      | rw [embedK1pInK1InfinityType]
      | rw [embedK1pInK1InfinityTerm]
      | rw [embedK1pInK1InfinityPolynomial]
      | rw [embedK1pInK1InfinityContext_append]
      | rw [embedK1pInK1InfinityContext_lookup]
      | rw [embedK1pInK1InfinityType_instantiate]
      | rw [embedK1pInK1InfinityTerm_instantiate]
      | rw [embedK1pInK1InfinityPolynomial_action]
      | rw [k1pRenaming_weaken_eq_k1InfinityRenaming_weaken]
      | rw [embedK1pInK1InfinityIdentityResultType]
      | rw [embedK1pInK1InfinityWRecursiveFunction]
      | rw [embedK1pInK1InfinityPolynomialProductMapResult]
      | rw [embedK1pInK1InfinityType_rename]
      | rw [embedK1pInK1InfinityTerm_rename]
      | rw [embedK1pInK1InfinityPolynomial_rename]
      | rfl

/-- Direct conservative rule morphism from P12 into the extension. -/
def k1pK1InfinityRuleEmbedding (theory : K1InfinityTheory) :
    TheoryMorphism theory.base.ruleSystem theory.ruleSystem where
  mapJudgment := embedK1pInK1InfinityJudgment theory.signature
  mapRule := fun rule =>
    K1InfinityChecking.acceptedRule theory.signature
      (embedK1pInK1InfinityRuleCode theory.signature rule.1)
  premisesExact rule := embedK1pInK1InfinityRuleCode_premises rule.1
  conclusionExact rule := embedK1pInK1InfinityRuleCode_conclusion rule.1

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRelationFormationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityIdentityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityIdentityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityIdentityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityWRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityPolynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRuleCode_premises
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1InfinityRuleCode_conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pK1InfinityRuleEmbedding
/- AXIOM_AUDIT_END -/
