import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Reconstruction.Universe.BaseSyntaxEmbedding
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Theory

/-!
# Structural embedding of all `K1p` rules into `K1u`

Every source rule is sent to the identically named rule over the recursively
embedded syntax.  Exact premise and conclusion equations are proved from the
same enumeration; the translation introduces no new universe rule.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Structural image of each of the 60 base-rule codes. -/
def embedK1pInK1uRuleCode
    {base : ReconstructibleTheory} {signature : K1uSignature base} :
    K1pRuleCode base.signature → K1uRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend context type =>
      .contextExtend (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)
  | .typeEmpty context => .typeEmpty (embedK1pInK1uContext signature context)
  | .typeUnit context => .typeUnit (embedK1pInK1uContext signature context)
  | .typePi context domain codomain =>
      .typePi (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain)
  | .typeSigma context domain codomain =>
      .typeSigma (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain)
  | .typeSum context left right =>
      .typeSum (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature right)
  | .typeIdentity context type left right =>
      .typeIdentity (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)
        (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
  | .typeRelation context symbol arguments =>
      .typeRelation (embedK1pInK1uContext signature context) symbol
        (embedK1pInK1uRelationArguments signature arguments)
  | .polynomialConstant context type =>
      .polynomialConstant (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)
  | .polynomialRecursive context =>
      .polynomialRecursive (embedK1pInK1uContext signature context)
  | .polynomialSum context left right =>
      .polynomialSum (embedK1pInK1uContext signature context) (embedK1pInK1uPolynomial signature left)
        (embedK1pInK1uPolynomial signature right)
  | .polynomialProduct context domain body =>
      .polynomialProduct (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uPolynomial signature body)
  | .typeW context code =>
      .typeW (embedK1pInK1uContext signature context) (embedK1pInK1uPolynomial signature code)
  | .variable context index =>
      .variable (embedK1pInK1uContext signature context) index
  | .emptyElim context result absurd =>
      .emptyElim (embedK1pInK1uContext signature context) (embedK1pInK1uType signature result)
        (embedK1pInK1uTerm signature absurd)
  | .unitIntro context => .unitIntro (embedK1pInK1uContext signature context)
  | .unitElim context result case scrutinee =>
      .unitElim (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature result) (embedK1pInK1uTerm signature case)
        (embedK1pInK1uTerm signature scrutinee)
  | .abstraction context domain codomain body =>
      .abstraction (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature body)
  | .application context domain codomain function argument =>
      .application (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature function)
        (embedK1pInK1uTerm signature argument)
  | .sigmaPair context domain codomain first second =>
      .sigmaPair (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature first) (embedK1pInK1uTerm signature second)
  | .sigmaFirst context domain codomain pair =>
      .sigmaFirst (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature pair)
  | .sigmaSecond context domain codomain pair =>
      .sigmaSecond (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature pair)
  | .sumLeft context left right value =>
      .sumLeft (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature right) (embedK1pInK1uTerm signature value)
  | .sumRight context left right value =>
      .sumRight (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature right) (embedK1pInK1uTerm signature value)
  | .sumElim context left right result scrutinee leftCase rightCase =>
      .sumElim (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature right) (embedK1pInK1uType signature result)
        (embedK1pInK1uTerm signature scrutinee) (embedK1pInK1uTerm signature leftCase)
        (embedK1pInK1uTerm signature rightCase)
  | .refl context type value =>
      .refl (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)
        (embedK1pInK1uTerm signature value)
  | .identityElim context type left right proof motive reflexiveCase =>
      .identityElim (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)
        (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right) (embedK1pInK1uTerm signature proof)
        (embedK1pInK1uType signature motive) (embedK1pInK1uTerm signature reflexiveCase)
  | .wSup context code layer =>
      .wSup (embedK1pInK1uContext signature context) (embedK1pInK1uPolynomial signature code)
        (embedK1pInK1uTerm signature layer)
  | .polynomialMap context code source target function layer =>
      .polynomialMap (embedK1pInK1uContext signature context) (embedK1pInK1uPolynomial signature code)
        (embedK1pInK1uType signature source) (embedK1pInK1uType signature target)
        (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature layer)
  | .wRec context code result step tree =>
      .wRec (embedK1pInK1uContext signature context) (embedK1pInK1uPolynomial signature code)
        (embedK1pInK1uType signature result) (embedK1pInK1uTerm signature step) (embedK1pInK1uTerm signature tree)
  | .typeReflexivity context type =>
      .typeReflexivity (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)
  | .typeSymmetry context left right =>
      .typeSymmetry (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature right)
  | .typeTransitivity context left middle right =>
      .typeTransitivity (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature middle) (embedK1pInK1uType signature right)
  | .termReflexivity context term type =>
      .termReflexivity (embedK1pInK1uContext signature context) (embedK1pInK1uTerm signature term)
        (embedK1pInK1uType signature type)
  | .termSymmetry context left right type =>
      .termSymmetry (embedK1pInK1uContext signature context) (embedK1pInK1uTerm signature left)
        (embedK1pInK1uTerm signature right) (embedK1pInK1uType signature type)
  | .termTransitivity context left middle right type =>
      .termTransitivity (embedK1pInK1uContext signature context) (embedK1pInK1uTerm signature left)
        (embedK1pInK1uTerm signature middle) (embedK1pInK1uTerm signature right) (embedK1pInK1uType signature type)
  | .conversion context term source target =>
      .conversion (embedK1pInK1uContext signature context) (embedK1pInK1uTerm signature term)
        (embedK1pInK1uType signature source) (embedK1pInK1uType signature target)
  | .typeSigmaCongruence context domain left right =>
      .typeSigmaCongruence (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature left) (embedK1pInK1uType signature right)
  | .sigmaPairCongruence context domain codomain first left right =>
      .sigmaPairCongruence (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature first)
        (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
  | .typePiCongruence context domain left right =>
      .typePiCongruence (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature left) (embedK1pInK1uType signature right)
  | .piAbstractionCongruence context domain left right codomain =>
      .piAbstractionCongruence (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature domain) (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
        (embedK1pInK1uType signature codomain)
  | .piApplicationCongruence context left right argument domain codomain =>
      .piApplicationCongruence (embedK1pInK1uContext signature context)
        (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right) (embedK1pInK1uTerm signature argument)
        (embedK1pInK1uType signature domain) (embedK1pInK1uType signature codomain)
  | .sumLeftCongruence context leftType rightType left right =>
      .sumLeftCongruence (embedK1pInK1uContext signature context) (embedK1pInK1uType signature leftType)
        (embedK1pInK1uType signature rightType) (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
  | .sumRightCongruence context leftType rightType left right =>
      .sumRightCongruence (embedK1pInK1uContext signature context) (embedK1pInK1uType signature leftType)
        (embedK1pInK1uType signature rightType) (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
  | .nondependentApplicationArgumentCongruence
      context domain result function left right =>
      .nondependentApplicationArgumentCongruence (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature domain) (embedK1pInK1uType signature result)
        (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature left) (embedK1pInK1uTerm signature right)
  | .betaUnit context result case =>
      .betaUnit (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature result) (embedK1pInK1uTerm signature case)
  | .betaPi context domain codomain body argument =>
      .betaPi (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature body)
        (embedK1pInK1uTerm signature argument)
  | .betaPiTypedEndpoints context domain codomain body argument =>
      .betaPiTypedEndpoints (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature body)
        (embedK1pInK1uTerm signature argument)
  | .betaSigmaFirst context domain codomain first second =>
      .betaSigmaFirst (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature first) (embedK1pInK1uTerm signature second)
  | .betaSigmaSecond context domain codomain first second =>
      .betaSigmaSecond (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uType signature codomain) (embedK1pInK1uTerm signature first) (embedK1pInK1uTerm signature second)
  | .betaSumLeft context left right result leftCase rightCase value =>
      .betaSumLeft (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature right) (embedK1pInK1uType signature result)
        (embedK1pInK1uTerm signature leftCase) (embedK1pInK1uTerm signature rightCase)
        (embedK1pInK1uTerm signature value)
  | .betaSumRight context left right result leftCase rightCase value =>
      .betaSumRight (embedK1pInK1uContext signature context) (embedK1pInK1uType signature left)
        (embedK1pInK1uType signature right) (embedK1pInK1uType signature result)
        (embedK1pInK1uTerm signature leftCase) (embedK1pInK1uTerm signature rightCase)
        (embedK1pInK1uTerm signature value)
  | .betaIdentity context type value motive reflexiveCase =>
      .betaIdentity (embedK1pInK1uContext signature context) (embedK1pInK1uType signature type)
        (embedK1pInK1uTerm signature value) (embedK1pInK1uType signature motive)
        (embedK1pInK1uTerm signature reflexiveCase)
  | .betaW context code result step layer =>
      .betaW (embedK1pInK1uContext signature context) (embedK1pInK1uPolynomial signature code)
        (embedK1pInK1uType signature result) (embedK1pInK1uTerm signature step) (embedK1pInK1uTerm signature layer)
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      .betaPolynomialMapConstant (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature constant) (embedK1pInK1uType signature source)
        (embedK1pInK1uType signature target) (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature layer)
  | .betaPolynomialMapRecursive context source target function layer =>
      .betaPolynomialMapRecursive (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature source) (embedK1pInK1uType signature target)
        (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature layer)
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      .betaPolynomialMapSumLeft (embedK1pInK1uContext signature context)
        (embedK1pInK1uPolynomial signature left) (embedK1pInK1uPolynomial signature right)
        (embedK1pInK1uType signature source) (embedK1pInK1uType signature target)
        (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature layer)
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      .betaPolynomialMapSumRight (embedK1pInK1uContext signature context)
        (embedK1pInK1uPolynomial signature left) (embedK1pInK1uPolynomial signature right)
        (embedK1pInK1uType signature source) (embedK1pInK1uType signature target)
        (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature layer)
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      .betaPolynomialMapProduct (embedK1pInK1uContext signature context)
        (embedK1pInK1uType signature domain) (embedK1pInK1uPolynomial signature body)
        (embedK1pInK1uType signature source) (embedK1pInK1uType signature target)
        (embedK1pInK1uTerm signature function) (embedK1pInK1uTerm signature layer)

set_option linter.defProp false in
def embedK1pInK1uRelationArguments_formationPremises
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope arity : Nat} (context : K1pContext base.signature scope)
    (arguments : K1pRelationArguments base.signature scope arity) :
    List.map (embedK1pInK1uJudgment signature)
        (arguments.formationPremises context) =
      (embedK1pInK1uRelationArguments signature arguments).formationPremises
        (embedK1pInK1uContext signature context) :=
  match arguments with
  | .nil => rfl
  | .cons _domain _term tail =>
      congrArg (List.cons _ ∘ List.cons _)
        (embedK1pInK1uRelationArguments_formationPremises signature context tail)

theorem embedK1pInK1uIdentityMotiveContext
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (domain : K1pRawType base.signature scope)
    (left : K1pRawTerm base.signature scope) :
    embedK1pInK1uContext signature
        (K1pRuleSupport.identityMotiveContext context domain left) =
      K1uRuleSupport.identityMotiveContext
        (embedK1pInK1uContext signature context) (embedK1pInK1uType signature domain)
        (embedK1pInK1uTerm signature left) := by
  unfold K1pRuleSupport.identityMotiveContext
    K1uRuleSupport.identityMotiveContext
  dsimp only
  rw [embedK1pInK1uContext_append, embedK1pInK1uContext_append]
  change _ =
    ((embedK1pInK1uContext signature context).append
      (embedK1pInK1uType signature domain)).append
        ((K1uRawType.rename (K1uRenaming.weaken scope)
          (embedK1pInK1uType signature domain)).identity
          (K1uRawTerm.rename (K1uRenaming.weaken scope)
            (embedK1pInK1uTerm signature left))
          (K1uRawTerm.variable ⟨0, Nat.zero_lt_succ scope⟩))
  rw [embedK1pInK1uType]
  rw [embedK1pInK1uType_rename, embedK1pInK1uTerm_rename]
  rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]
  rw [embedK1pInK1uTerm]

theorem embedK1pInK1uIdentityReflexiveType
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (motive : K1pRawType base.signature (scope + 2))
    (left : K1pRawTerm base.signature scope) :
    embedK1pInK1uType signature
        (K1pRuleSupport.identityReflexiveType motive left) =
      K1uRuleSupport.identityReflexiveType (embedK1pInK1uType signature motive)
        (embedK1pInK1uTerm signature left) := by
  unfold K1pRuleSupport.identityReflexiveType
    K1uRuleSupport.identityReflexiveType
  exact embedK1pInK1uType_instantiateTwo signature motive left (.refl left)

theorem embedK1pInK1uIdentityResultType
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (motive : K1pRawType base.signature (scope + 2))
    (right proof : K1pRawTerm base.signature scope) :
    embedK1pInK1uType signature
        (K1pRuleSupport.identityResultType motive right proof) =
      K1uRuleSupport.identityResultType (embedK1pInK1uType signature motive)
        (embedK1pInK1uTerm signature right) (embedK1pInK1uTerm signature proof) := by
  unfold K1pRuleSupport.identityResultType
    K1uRuleSupport.identityResultType
  exact embedK1pInK1uType_instantiateTwo signature motive right proof

theorem embedK1pInK1uWRecursiveFunction
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (code : K1pPolynomialCode base.signature scope)
    (result : K1pRawType base.signature scope)
    (step : K1pRawTerm base.signature scope) :
    embedK1pInK1uTerm signature
        (K1pRuleSupport.wRecursiveFunction code result step) =
      K1uRuleSupport.wRecursiveFunction (embedK1pInK1uPolynomial signature code)
        (embedK1pInK1uType signature result) (embedK1pInK1uTerm signature step) := by
  unfold K1pRuleSupport.wRecursiveFunction
    K1uRuleSupport.wRecursiveFunction
  simp only [embedK1pInK1uTerm, embedK1pInK1uType]
  rw [embedK1pInK1uPolynomial_rename, embedK1pInK1uType_rename,
    embedK1pInK1uTerm_rename]
  rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]

theorem embedK1pInK1uPolynomialProductMapResult
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (domain : K1pRawType base.signature scope)
    (body : K1pPolynomialCode base.signature (scope + 1))
    (source target : K1pRawType base.signature scope)
    (function layer : K1pRawTerm base.signature scope) :
    embedK1pInK1uTerm signature
        (K1pRuleSupport.polynomialProductMapResult
          domain body source target function layer) =
      K1uRuleSupport.polynomialProductMapResult
        (embedK1pInK1uType signature domain)
        (embedK1pInK1uPolynomial signature body)
        (embedK1pInK1uType signature source)
        (embedK1pInK1uType signature target)
        (embedK1pInK1uTerm signature function)
        (embedK1pInK1uTerm signature layer) := by
  unfold K1pRuleSupport.polynomialProductMapResult
    K1uRuleSupport.polynomialProductMapResult
  simp only [embedK1pInK1uTerm]
  rw [embedK1pInK1uType_rename, embedK1pInK1uType_rename,
    embedK1pInK1uTerm_rename, embedK1pInK1uTerm_rename]
  rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]

theorem embedK1pInK1uRuleCode_premises
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    (code : K1pRuleCode base.signature) :
    List.map (embedK1pInK1uJudgment (signature := signature)) code.premises =
      (embedK1pInK1uRuleCode (signature := signature) code).premises := by
  cases code <;>
    dsimp only [K1pRuleCode.premises, K1pRuleCode.formationPrefix,
      K1pRuleCode.specificPremises, K1uRuleCode.premises,
      K1uRuleCode.formationPrefix, K1uRuleCode.specificPremises,
      embedK1pInK1uRuleCode, embedK1pInK1uJudgment, List.map,
      embedK1pInK1uContext, embedK1pInK1uType, embedK1pInK1uTerm,
      embedK1pInK1uRelationArguments, embedK1pInK1uPolynomial,
      List.append]
  all_goals
    repeat
      first
      | rw [List.map_cons]
      | rw [List.map_nil]
      | rw [List.nil_append]
      | rw [List.cons_append]
      | rw [embedK1pInK1uJudgment]
      | rw [embedK1pInK1uContext]
      | rw [embedK1pInK1uType]
      | rw [embedK1pInK1uTerm]
      | rw [embedK1pInK1uPolynomial]
      | rw [embedK1pInK1uContext_append]
      | rw [embedK1pInK1uContext_lookup]
      | rw [embedK1pInK1uType_instantiate]
      | rw [embedK1pInK1uTerm_instantiate]
      | rw [embedK1pInK1uPolynomial_action]
      | rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]
      | rw [embedK1pInK1uRelationArguments_formationPremises]
      | rw [embedK1pInK1uIdentityMotiveContext]
      | rw [embedK1pInK1uIdentityReflexiveType]
      | rw [embedK1pInK1uIdentityResultType]
      | rw [embedK1pInK1uWRecursiveFunction]
      | rw [embedK1pInK1uPolynomialProductMapResult]
      | rw [embedK1pInK1uType_rename]
      | rw [embedK1pInK1uTerm_rename]
      | rw [embedK1pInK1uPolynomial_rename]
      | rfl

theorem embedK1pInK1uRuleCode_conclusion
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    (code : K1pRuleCode base.signature) :
    embedK1pInK1uJudgment (signature := signature) code.conclusion =
      (embedK1pInK1uRuleCode (signature := signature) code).conclusion := by
  cases code <;>
    dsimp only [K1pRuleCode.conclusion, K1uRuleCode.conclusion,
      embedK1pInK1uRuleCode, embedK1pInK1uJudgment, embedK1pInK1uContext,
      embedK1pInK1uType, embedK1pInK1uTerm, embedK1pInK1uPolynomial,
      List.map, List.append]
  all_goals
    repeat
      first
      | rw [embedK1pInK1uJudgment]
      | rw [embedK1pInK1uContext]
      | rw [embedK1pInK1uType]
      | rw [embedK1pInK1uTerm]
      | rw [embedK1pInK1uPolynomial]
      | rw [embedK1pInK1uContext_append]
      | rw [embedK1pInK1uContext_lookup]
      | rw [embedK1pInK1uType_instantiate]
      | rw [embedK1pInK1uTerm_instantiate]
      | rw [embedK1pInK1uPolynomial_action]
      | rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]
      | rw [embedK1pInK1uIdentityResultType]
      | rw [embedK1pInK1uWRecursiveFunction]
      | rw [embedK1pInK1uPolynomialProductMapResult]
      | rw [embedK1pInK1uType_rename]
      | rw [embedK1pInK1uTerm_rename]
      | rw [embedK1pInK1uPolynomial_rename]
      | rfl

/-- Every embedded base rule remains accepted; no universe level is introduced
by the structural embedding. -/
theorem embedK1pInK1uRuleCode_wellFormed
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    (code : K1pRuleCode base.signature) :
    k1uRuleWellFormed signature (embedK1pInK1uRuleCode code) = true := by
  cases code <;> rfl

/-- Direct rule morphism from the closed base into its universe extension. -/
def k1pK1uRuleEmbedding (theory : K1uTheory) :
    TheoryMorphism theory.base.ruleSystem theory.ruleSystem where
  mapJudgment := embedK1pInK1uJudgment theory.signature
  mapRule := fun rule =>
    K1uChecking.acceptedRule theory.signature
      (embedK1pInK1uRuleCode rule.1) (embedK1pInK1uRuleCode_wellFormed rule.1)
  premisesExact rule := embedK1pInK1uRuleCode_premises rule.1
  conclusionExact rule := embedK1pInK1uRuleCode_conclusion rule.1

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRelationArguments_formationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uIdentityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uIdentityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uIdentityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uWRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uPolynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRuleCode_premises
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRuleCode_conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pInK1uRuleCode_wellFormed
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pK1uRuleEmbedding
/- AXIOM_AUDIT_END -/
