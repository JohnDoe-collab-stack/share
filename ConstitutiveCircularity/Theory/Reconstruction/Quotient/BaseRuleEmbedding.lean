import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.BaseSyntaxEmbedding
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Theory

/-!
# Structural embedding of all `K1p` rules into `K1q`

Every source rule is sent to the identically named rule over the recursively
embedded syntax.  Exact premise and conclusion equations are proved from the
same enumeration; the translation introduces no new quotient rule.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Structural image of each of the 60 base-rule codes. -/
def embedK1pRuleCode
    {base : ReconstructibleTheory} {signature : K1qSignature base} :
    K1pRuleCode base.signature → K1qRuleCode signature
  | .contextEmpty => .contextEmpty
  | .contextExtend context type =>
      .contextExtend (embedK1pContext signature context) (embedK1pType signature type)
  | .typeEmpty context => .typeEmpty (embedK1pContext signature context)
  | .typeUnit context => .typeUnit (embedK1pContext signature context)
  | .typePi context domain codomain =>
      .typePi (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain)
  | .typeSigma context domain codomain =>
      .typeSigma (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain)
  | .typeSum context left right =>
      .typeSum (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature right)
  | .typeIdentity context type left right =>
      .typeIdentity (embedK1pContext signature context) (embedK1pType signature type)
        (embedK1pTerm signature left) (embedK1pTerm signature right)
  | .typeRelation context symbol arguments =>
      .typeRelation (embedK1pContext signature context) symbol
        (embedK1pRelationArguments signature arguments)
  | .polynomialConstant context type =>
      .polynomialConstant (embedK1pContext signature context) (embedK1pType signature type)
  | .polynomialRecursive context =>
      .polynomialRecursive (embedK1pContext signature context)
  | .polynomialSum context left right =>
      .polynomialSum (embedK1pContext signature context) (embedK1pPolynomial signature left)
        (embedK1pPolynomial signature right)
  | .polynomialProduct context domain body =>
      .polynomialProduct (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pPolynomial signature body)
  | .typeW context code =>
      .typeW (embedK1pContext signature context) (embedK1pPolynomial signature code)
  | .variable context index =>
      .variable (embedK1pContext signature context) index
  | .emptyElim context result absurd =>
      .emptyElim (embedK1pContext signature context) (embedK1pType signature result)
        (embedK1pTerm signature absurd)
  | .unitIntro context => .unitIntro (embedK1pContext signature context)
  | .unitElim context result case scrutinee =>
      .unitElim (embedK1pContext signature context)
        (embedK1pType signature result) (embedK1pTerm signature case)
        (embedK1pTerm signature scrutinee)
  | .abstraction context domain codomain body =>
      .abstraction (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature body)
  | .application context domain codomain function argument =>
      .application (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature function)
        (embedK1pTerm signature argument)
  | .sigmaPair context domain codomain first second =>
      .sigmaPair (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature first) (embedK1pTerm signature second)
  | .sigmaFirst context domain codomain pair =>
      .sigmaFirst (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature pair)
  | .sigmaSecond context domain codomain pair =>
      .sigmaSecond (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature pair)
  | .sumLeft context left right value =>
      .sumLeft (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature right) (embedK1pTerm signature value)
  | .sumRight context left right value =>
      .sumRight (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature right) (embedK1pTerm signature value)
  | .sumElim context left right result scrutinee leftCase rightCase =>
      .sumElim (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature right) (embedK1pType signature result)
        (embedK1pTerm signature scrutinee) (embedK1pTerm signature leftCase)
        (embedK1pTerm signature rightCase)
  | .refl context type value =>
      .refl (embedK1pContext signature context) (embedK1pType signature type)
        (embedK1pTerm signature value)
  | .identityElim context type left right proof motive reflexiveCase =>
      .identityElim (embedK1pContext signature context) (embedK1pType signature type)
        (embedK1pTerm signature left) (embedK1pTerm signature right) (embedK1pTerm signature proof)
        (embedK1pType signature motive) (embedK1pTerm signature reflexiveCase)
  | .wSup context code layer =>
      .wSup (embedK1pContext signature context) (embedK1pPolynomial signature code)
        (embedK1pTerm signature layer)
  | .polynomialMap context code source target function layer =>
      .polynomialMap (embedK1pContext signature context) (embedK1pPolynomial signature code)
        (embedK1pType signature source) (embedK1pType signature target)
        (embedK1pTerm signature function) (embedK1pTerm signature layer)
  | .wRec context code result step tree =>
      .wRec (embedK1pContext signature context) (embedK1pPolynomial signature code)
        (embedK1pType signature result) (embedK1pTerm signature step) (embedK1pTerm signature tree)
  | .typeReflexivity context type =>
      .typeReflexivity (embedK1pContext signature context) (embedK1pType signature type)
  | .typeSymmetry context left right =>
      .typeSymmetry (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature right)
  | .typeTransitivity context left middle right =>
      .typeTransitivity (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature middle) (embedK1pType signature right)
  | .termReflexivity context term type =>
      .termReflexivity (embedK1pContext signature context) (embedK1pTerm signature term)
        (embedK1pType signature type)
  | .termSymmetry context left right type =>
      .termSymmetry (embedK1pContext signature context) (embedK1pTerm signature left)
        (embedK1pTerm signature right) (embedK1pType signature type)
  | .termTransitivity context left middle right type =>
      .termTransitivity (embedK1pContext signature context) (embedK1pTerm signature left)
        (embedK1pTerm signature middle) (embedK1pTerm signature right) (embedK1pType signature type)
  | .conversion context term source target =>
      .conversion (embedK1pContext signature context) (embedK1pTerm signature term)
        (embedK1pType signature source) (embedK1pType signature target)
  | .typeSigmaCongruence context domain left right =>
      .typeSigmaCongruence (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature left) (embedK1pType signature right)
  | .sigmaPairCongruence context domain codomain first left right =>
      .sigmaPairCongruence (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature first)
        (embedK1pTerm signature left) (embedK1pTerm signature right)
  | .typePiCongruence context domain left right =>
      .typePiCongruence (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature left) (embedK1pType signature right)
  | .piAbstractionCongruence context domain left right codomain =>
      .piAbstractionCongruence (embedK1pContext signature context)
        (embedK1pType signature domain) (embedK1pTerm signature left) (embedK1pTerm signature right)
        (embedK1pType signature codomain)
  | .piApplicationCongruence context left right argument domain codomain =>
      .piApplicationCongruence (embedK1pContext signature context)
        (embedK1pTerm signature left) (embedK1pTerm signature right) (embedK1pTerm signature argument)
        (embedK1pType signature domain) (embedK1pType signature codomain)
  | .sumLeftCongruence context leftType rightType left right =>
      .sumLeftCongruence (embedK1pContext signature context) (embedK1pType signature leftType)
        (embedK1pType signature rightType) (embedK1pTerm signature left) (embedK1pTerm signature right)
  | .sumRightCongruence context leftType rightType left right =>
      .sumRightCongruence (embedK1pContext signature context) (embedK1pType signature leftType)
        (embedK1pType signature rightType) (embedK1pTerm signature left) (embedK1pTerm signature right)
  | .nondependentApplicationArgumentCongruence
      context domain result function left right =>
      .nondependentApplicationArgumentCongruence (embedK1pContext signature context)
        (embedK1pType signature domain) (embedK1pType signature result)
        (embedK1pTerm signature function) (embedK1pTerm signature left) (embedK1pTerm signature right)
  | .betaUnit context result case =>
      .betaUnit (embedK1pContext signature context)
        (embedK1pType signature result) (embedK1pTerm signature case)
  | .betaPi context domain codomain body argument =>
      .betaPi (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature body)
        (embedK1pTerm signature argument)
  | .betaPiTypedEndpoints context domain codomain body argument =>
      .betaPiTypedEndpoints (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature body)
        (embedK1pTerm signature argument)
  | .betaSigmaFirst context domain codomain first second =>
      .betaSigmaFirst (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature first) (embedK1pTerm signature second)
  | .betaSigmaSecond context domain codomain first second =>
      .betaSigmaSecond (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pType signature codomain) (embedK1pTerm signature first) (embedK1pTerm signature second)
  | .betaSumLeft context left right result leftCase rightCase value =>
      .betaSumLeft (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature right) (embedK1pType signature result)
        (embedK1pTerm signature leftCase) (embedK1pTerm signature rightCase)
        (embedK1pTerm signature value)
  | .betaSumRight context left right result leftCase rightCase value =>
      .betaSumRight (embedK1pContext signature context) (embedK1pType signature left)
        (embedK1pType signature right) (embedK1pType signature result)
        (embedK1pTerm signature leftCase) (embedK1pTerm signature rightCase)
        (embedK1pTerm signature value)
  | .betaIdentity context type value motive reflexiveCase =>
      .betaIdentity (embedK1pContext signature context) (embedK1pType signature type)
        (embedK1pTerm signature value) (embedK1pType signature motive)
        (embedK1pTerm signature reflexiveCase)
  | .betaW context code result step layer =>
      .betaW (embedK1pContext signature context) (embedK1pPolynomial signature code)
        (embedK1pType signature result) (embedK1pTerm signature step) (embedK1pTerm signature layer)
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      .betaPolynomialMapConstant (embedK1pContext signature context)
        (embedK1pType signature constant) (embedK1pType signature source)
        (embedK1pType signature target) (embedK1pTerm signature function) (embedK1pTerm signature layer)
  | .betaPolynomialMapRecursive context source target function layer =>
      .betaPolynomialMapRecursive (embedK1pContext signature context)
        (embedK1pType signature source) (embedK1pType signature target)
        (embedK1pTerm signature function) (embedK1pTerm signature layer)
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      .betaPolynomialMapSumLeft (embedK1pContext signature context)
        (embedK1pPolynomial signature left) (embedK1pPolynomial signature right)
        (embedK1pType signature source) (embedK1pType signature target)
        (embedK1pTerm signature function) (embedK1pTerm signature layer)
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      .betaPolynomialMapSumRight (embedK1pContext signature context)
        (embedK1pPolynomial signature left) (embedK1pPolynomial signature right)
        (embedK1pType signature source) (embedK1pType signature target)
        (embedK1pTerm signature function) (embedK1pTerm signature layer)
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      .betaPolynomialMapProduct (embedK1pContext signature context)
        (embedK1pType signature domain) (embedK1pPolynomial signature body)
        (embedK1pType signature source) (embedK1pType signature target)
        (embedK1pTerm signature function) (embedK1pTerm signature layer)

set_option linter.defProp false in
def embedK1pRelationArguments_formationPremises
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope arity : Nat} (context : K1pContext base.signature scope)
    (arguments : K1pRelationArguments base.signature scope arity) :
    List.map (embedK1pJudgment signature)
        (arguments.formationPremises context) =
      (embedK1pRelationArguments signature arguments).formationPremises
        (embedK1pContext signature context) :=
  match arguments with
  | .nil => rfl
  | .cons _domain _term tail =>
      congrArg (List.cons _ ∘ List.cons _)
        (embedK1pRelationArguments_formationPremises signature context tail)

theorem embedK1pIdentityMotiveContext
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1pContext base.signature scope)
    (domain : K1pRawType base.signature scope)
    (left : K1pRawTerm base.signature scope) :
    embedK1pContext signature
        (K1pRuleSupport.identityMotiveContext context domain left) =
      K1qRuleSupport.identityMotiveContext
        (embedK1pContext signature context) (embedK1pType signature domain)
        (embedK1pTerm signature left) := by
  unfold K1pRuleSupport.identityMotiveContext
    K1qRuleSupport.identityMotiveContext
  dsimp only
  rw [embedK1pContext_append, embedK1pContext_append]
  change _ =
    ((embedK1pContext signature context).append
      (embedK1pType signature domain)).append
        ((K1qRawType.rename (K1qRenaming.weaken scope)
          (embedK1pType signature domain)).identity
          (K1qRawTerm.rename (K1qRenaming.weaken scope)
            (embedK1pTerm signature left))
          (K1qRawTerm.variable ⟨0, Nat.zero_lt_succ scope⟩))
  rw [embedK1pType]
  rw [embedK1pType_rename, embedK1pTerm_rename]
  rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]
  rw [embedK1pTerm]

theorem embedK1pIdentityReflexiveType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (motive : K1pRawType base.signature (scope + 2))
    (left : K1pRawTerm base.signature scope) :
    embedK1pType signature
        (K1pRuleSupport.identityReflexiveType motive left) =
      K1qRuleSupport.identityReflexiveType (embedK1pType signature motive)
        (embedK1pTerm signature left) := by
  unfold K1pRuleSupport.identityReflexiveType
    K1qRuleSupport.identityReflexiveType
  exact embedK1pType_instantiateTwo signature motive left (.refl left)

theorem embedK1pIdentityResultType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (motive : K1pRawType base.signature (scope + 2))
    (right proof : K1pRawTerm base.signature scope) :
    embedK1pType signature
        (K1pRuleSupport.identityResultType motive right proof) =
      K1qRuleSupport.identityResultType (embedK1pType signature motive)
        (embedK1pTerm signature right) (embedK1pTerm signature proof) := by
  unfold K1pRuleSupport.identityResultType
    K1qRuleSupport.identityResultType
  exact embedK1pType_instantiateTwo signature motive right proof

theorem embedK1pWRecursiveFunction
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (code : K1pPolynomialCode base.signature scope)
    (result : K1pRawType base.signature scope)
    (step : K1pRawTerm base.signature scope) :
    embedK1pTerm signature
        (K1pRuleSupport.wRecursiveFunction code result step) =
      K1qRuleSupport.wRecursiveFunction (embedK1pPolynomial signature code)
        (embedK1pType signature result) (embedK1pTerm signature step) := by
  unfold K1pRuleSupport.wRecursiveFunction
    K1qRuleSupport.wRecursiveFunction
  simp only [embedK1pTerm, embedK1pType]
  rw [embedK1pPolynomial_rename, embedK1pType_rename,
    embedK1pTerm_rename]
  rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]

theorem embedK1pPolynomialProductMapResult
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (domain : K1pRawType base.signature scope)
    (body : K1pPolynomialCode base.signature (scope + 1))
    (source target : K1pRawType base.signature scope)
    (function layer : K1pRawTerm base.signature scope) :
    embedK1pTerm signature
        (K1pRuleSupport.polynomialProductMapResult
          domain body source target function layer) =
      K1qRuleSupport.polynomialProductMapResult
        (embedK1pType signature domain) (embedK1pPolynomial signature body)
        (embedK1pType signature source) (embedK1pType signature target)
        (embedK1pTerm signature function) (embedK1pTerm signature layer) := by
  unfold K1pRuleSupport.polynomialProductMapResult
    K1qRuleSupport.polynomialProductMapResult
  simp only [embedK1pTerm, embedK1pType]
  rw [embedK1pType_rename, embedK1pType_rename,
    embedK1pTerm_rename, embedK1pTerm_rename]
  rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]

theorem embedK1pRuleCode_premises
    {base : ReconstructibleTheory} {signature : K1qSignature base}
    (code : K1pRuleCode base.signature) :
    List.map (embedK1pJudgment (signature := signature)) code.premises =
      (embedK1pRuleCode (signature := signature) code).premises := by
  cases code <;>
    dsimp only [K1pRuleCode.premises, K1pRuleCode.formationPrefix,
      K1pRuleCode.specificPremises, K1qRuleCode.premises,
      K1qRuleCode.formationPrefix, K1qRuleCode.specificPremises,
      embedK1pRuleCode, embedK1pJudgment, List.map,
      embedK1pContext, embedK1pType, embedK1pTerm,
      embedK1pRelationArguments, embedK1pPolynomial,
      List.append]
  all_goals
    repeat
      first
      | rw [List.map_cons]
      | rw [List.map_nil]
      | rw [List.nil_append]
      | rw [List.cons_append]
      | rw [embedK1pJudgment]
      | rw [embedK1pContext]
      | rw [embedK1pType]
      | rw [embedK1pTerm]
      | rw [embedK1pPolynomial]
      | rw [embedK1pContext_append]
      | rw [embedK1pContext_lookup]
      | rw [embedK1pType_instantiate]
      | rw [embedK1pTerm_instantiate]
      | rw [embedK1pPolynomial_action]
      | rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]
      | rw [embedK1pRelationArguments_formationPremises]
      | rw [embedK1pIdentityMotiveContext]
      | rw [embedK1pIdentityReflexiveType]
      | rw [embedK1pIdentityResultType]
      | rw [embedK1pWRecursiveFunction]
      | rw [embedK1pPolynomialProductMapResult]
      | rw [embedK1pType_rename]
      | rw [embedK1pTerm_rename]
      | rw [embedK1pPolynomial_rename]
      | rfl

theorem embedK1pRuleCode_conclusion
    {base : ReconstructibleTheory} {signature : K1qSignature base}
    (code : K1pRuleCode base.signature) :
    embedK1pJudgment (signature := signature) code.conclusion =
      (embedK1pRuleCode (signature := signature) code).conclusion := by
  cases code <;>
    dsimp only [K1pRuleCode.conclusion, K1qRuleCode.conclusion,
      embedK1pRuleCode, embedK1pJudgment, embedK1pContext,
      embedK1pType, embedK1pTerm, embedK1pPolynomial,
      List.map, List.append]
  all_goals
    repeat
      first
      | rw [embedK1pJudgment]
      | rw [embedK1pContext]
      | rw [embedK1pType]
      | rw [embedK1pTerm]
      | rw [embedK1pPolynomial]
      | rw [embedK1pContext_append]
      | rw [embedK1pContext_lookup]
      | rw [embedK1pType_instantiate]
      | rw [embedK1pTerm_instantiate]
      | rw [embedK1pPolynomial_action]
      | rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]
      | rw [embedK1pIdentityResultType]
      | rw [embedK1pWRecursiveFunction]
      | rw [embedK1pPolynomialProductMapResult]
      | rw [embedK1pType_rename]
      | rw [embedK1pTerm_rename]
      | rw [embedK1pPolynomial_rename]
      | rfl

/-- Direct rule morphism from the closed base into its quotient extension. -/
def k1pK1qRuleEmbedding (theory : K1qTheory) :
    TheoryMorphism theory.base.ruleSystem theory.ruleSystem where
  mapJudgment := embedK1pJudgment theory.signature
  mapRule := fun rule =>
    K1qChecking.acceptedRule theory.signature
      (embedK1pRuleCode rule.1)
  premisesExact rule := embedK1pRuleCode_premises rule.1
  conclusionExact rule := embedK1pRuleCode_conclusion rule.1

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pRelationArguments_formationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pIdentityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pIdentityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pIdentityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pWRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pPolynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pRuleCode_premises
#print axioms ConstitutiveSearch.TheoryReconstruction.embedK1pRuleCode_conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pK1qRuleEmbedding
/- AXIOM_AUDIT_END -/
