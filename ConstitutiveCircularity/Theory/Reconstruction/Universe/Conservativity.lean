import ConstitutiveCircularity.Theory.Core.CertifiedRuleCompilation
import ConstitutiveCircularity.Theory.Construction.ConservativeTranslation
import ConstitutiveCircularity.Theory.Reconstruction.FormationInversion
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Erasure

/-!
# Total reflection of canonical-universe derivations

Every inherited rule is erased to its exact base rule.  Every canonical
universe rule is compiled to a base derivation while consuming its ordered
premise derivations.  Reflection is recursive over arbitrary extended
derivations, not only over embedded source derivations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

/-- Structural erasure of the 60 inherited rule codes.  Canonical-universe
rules return `none` and are compiled separately below. -/
def eraseK1uBaseRuleCode
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    K1uRuleCode signature → Option (K1pRuleCode base.signature)
  | .contextEmpty => some .contextEmpty
  | .contextExtend context type => some (.contextExtend
      (eraseK1uContext signature context) (eraseK1uType signature type))
  | .typeEmpty context => some (.typeEmpty (eraseK1uContext signature context))
  | .typeUnit context => some (.typeUnit (eraseK1uContext signature context))
  | .typePi context domain codomain => some (.typePi
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain))
  | .typeSigma context domain codomain => some (.typeSigma
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain))
  | .typeSum context left right => some (.typeSum
      (eraseK1uContext signature context) (eraseK1uType signature left)
      (eraseK1uType signature right))
  | .typeIdentity context type left right => some (.typeIdentity
      (eraseK1uContext signature context) (eraseK1uType signature type)
      (eraseK1uTerm signature left) (eraseK1uTerm signature right))
  | .typeRelation context symbol arguments => some (.typeRelation
      (eraseK1uContext signature context) symbol
      (eraseK1uRelationArguments signature arguments))
  | .polynomialConstant context type => some (.polynomialConstant
      (eraseK1uContext signature context) (eraseK1uType signature type))
  | .polynomialRecursive context => some (.polynomialRecursive
      (eraseK1uContext signature context))
  | .polynomialSum context left right => some (.polynomialSum
      (eraseK1uContext signature context) (eraseK1uPolynomial signature left)
      (eraseK1uPolynomial signature right))
  | .polynomialProduct context domain body => some (.polynomialProduct
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uPolynomial signature body))
  | .typeW context code => some (.typeW
      (eraseK1uContext signature context) (eraseK1uPolynomial signature code))
  | .variable context index => some (.variable
      (eraseK1uContext signature context) index)
  | .emptyElim context result absurd => some (.emptyElim
      (eraseK1uContext signature context) (eraseK1uType signature result)
      (eraseK1uTerm signature absurd))
  | .unitIntro context => some (.unitIntro (eraseK1uContext signature context))
  | .unitElim context result case scrutinee => some (.unitElim
      (eraseK1uContext signature context) (eraseK1uType signature result)
      (eraseK1uTerm signature case) (eraseK1uTerm signature scrutinee))
  | .abstraction context domain codomain body => some (.abstraction
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain) (eraseK1uTerm signature body))
  | .application context domain codomain function argument => some (.application
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain) (eraseK1uTerm signature function)
      (eraseK1uTerm signature argument))
  | .sigmaPair context domain codomain first second => some (.sigmaPair
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain) (eraseK1uTerm signature first)
      (eraseK1uTerm signature second))
  | .sigmaFirst context domain codomain pair => some (.sigmaFirst
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain) (eraseK1uTerm signature pair))
  | .sigmaSecond context domain codomain pair => some (.sigmaSecond
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain) (eraseK1uTerm signature pair))
  | .sumLeft context left right value => some (.sumLeft
      (eraseK1uContext signature context) (eraseK1uType signature left)
      (eraseK1uType signature right) (eraseK1uTerm signature value))
  | .sumRight context left right value => some (.sumRight
      (eraseK1uContext signature context) (eraseK1uType signature left)
      (eraseK1uType signature right) (eraseK1uTerm signature value))
  | .sumElim context left right result scrutinee leftCase rightCase =>
      some (.sumElim (eraseK1uContext signature context)
        (eraseK1uType signature left) (eraseK1uType signature right)
        (eraseK1uType signature result) (eraseK1uTerm signature scrutinee)
        (eraseK1uTerm signature leftCase) (eraseK1uTerm signature rightCase))
  | .refl context type value => some (.refl
      (eraseK1uContext signature context) (eraseK1uType signature type)
      (eraseK1uTerm signature value))
  | .identityElim context type left right proof motive reflexiveCase =>
      some (.identityElim (eraseK1uContext signature context)
        (eraseK1uType signature type) (eraseK1uTerm signature left)
        (eraseK1uTerm signature right) (eraseK1uTerm signature proof)
        (eraseK1uType signature motive)
        (eraseK1uTerm signature reflexiveCase))
  | .wSup context code layer => some (.wSup
      (eraseK1uContext signature context) (eraseK1uPolynomial signature code)
      (eraseK1uTerm signature layer))
  | .polynomialMap context code source target function layer =>
      some (.polynomialMap (eraseK1uContext signature context)
        (eraseK1uPolynomial signature code) (eraseK1uType signature source)
        (eraseK1uType signature target) (eraseK1uTerm signature function)
        (eraseK1uTerm signature layer))
  | .wRec context code result step tree => some (.wRec
      (eraseK1uContext signature context) (eraseK1uPolynomial signature code)
      (eraseK1uType signature result) (eraseK1uTerm signature step)
      (eraseK1uTerm signature tree))
  | .typeReflexivity context type => some (.typeReflexivity
      (eraseK1uContext signature context) (eraseK1uType signature type))
  | .typeSymmetry context left right => some (.typeSymmetry
      (eraseK1uContext signature context) (eraseK1uType signature left)
      (eraseK1uType signature right))
  | .typeTransitivity context left middle right => some (.typeTransitivity
      (eraseK1uContext signature context) (eraseK1uType signature left)
      (eraseK1uType signature middle) (eraseK1uType signature right))
  | .termReflexivity context term type => some (.termReflexivity
      (eraseK1uContext signature context) (eraseK1uTerm signature term)
      (eraseK1uType signature type))
  | .termSymmetry context left right type => some (.termSymmetry
      (eraseK1uContext signature context) (eraseK1uTerm signature left)
      (eraseK1uTerm signature right) (eraseK1uType signature type))
  | .termTransitivity context left middle right type => some (.termTransitivity
      (eraseK1uContext signature context) (eraseK1uTerm signature left)
      (eraseK1uTerm signature middle) (eraseK1uTerm signature right)
      (eraseK1uType signature type))
  | .conversion context term source target => some (.conversion
      (eraseK1uContext signature context) (eraseK1uTerm signature term)
      (eraseK1uType signature source) (eraseK1uType signature target))
  | .typeSigmaCongruence context domain left right =>
      some (.typeSigmaCongruence (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uType signature left)
        (eraseK1uType signature right))
  | .sigmaPairCongruence context domain codomain first left right =>
      some (.sigmaPairCongruence (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uType signature codomain)
        (eraseK1uTerm signature first) (eraseK1uTerm signature left)
        (eraseK1uTerm signature right))
  | .typePiCongruence context domain left right =>
      some (.typePiCongruence (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uType signature left)
        (eraseK1uType signature right))
  | .piAbstractionCongruence context domain left right codomain =>
      some (.piAbstractionCongruence (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uTerm signature left)
        (eraseK1uTerm signature right) (eraseK1uType signature codomain))
  | .piApplicationCongruence context left right argument domain codomain =>
      some (.piApplicationCongruence (eraseK1uContext signature context)
        (eraseK1uTerm signature left) (eraseK1uTerm signature right)
        (eraseK1uTerm signature argument) (eraseK1uType signature domain)
        (eraseK1uType signature codomain))
  | .sumLeftCongruence context leftType rightType left right =>
      some (.sumLeftCongruence (eraseK1uContext signature context)
        (eraseK1uType signature leftType) (eraseK1uType signature rightType)
        (eraseK1uTerm signature left) (eraseK1uTerm signature right))
  | .sumRightCongruence context leftType rightType left right =>
      some (.sumRightCongruence (eraseK1uContext signature context)
        (eraseK1uType signature leftType) (eraseK1uType signature rightType)
        (eraseK1uTerm signature left) (eraseK1uTerm signature right))
  | .nondependentApplicationArgumentCongruence
      context domain result function left right =>
      some (.nondependentApplicationArgumentCongruence
        (eraseK1uContext signature context) (eraseK1uType signature domain)
        (eraseK1uType signature result) (eraseK1uTerm signature function)
        (eraseK1uTerm signature left) (eraseK1uTerm signature right))
  | .betaUnit context result case => some (.betaUnit
      (eraseK1uContext signature context) (eraseK1uType signature result)
      (eraseK1uTerm signature case))
  | .betaPi context domain codomain body argument => some (.betaPi
      (eraseK1uContext signature context) (eraseK1uType signature domain)
      (eraseK1uType signature codomain) (eraseK1uTerm signature body)
      (eraseK1uTerm signature argument))
  | .betaPiTypedEndpoints context domain codomain body argument =>
      some (.betaPiTypedEndpoints (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uType signature codomain)
        (eraseK1uTerm signature body) (eraseK1uTerm signature argument))
  | .betaSigmaFirst context domain codomain first second =>
      some (.betaSigmaFirst (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uType signature codomain)
        (eraseK1uTerm signature first) (eraseK1uTerm signature second))
  | .betaSigmaSecond context domain codomain first second =>
      some (.betaSigmaSecond (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uType signature codomain)
        (eraseK1uTerm signature first) (eraseK1uTerm signature second))
  | .betaSumLeft context left right result leftCase rightCase value =>
      some (.betaSumLeft (eraseK1uContext signature context)
        (eraseK1uType signature left) (eraseK1uType signature right)
        (eraseK1uType signature result) (eraseK1uTerm signature leftCase)
        (eraseK1uTerm signature rightCase) (eraseK1uTerm signature value))
  | .betaSumRight context left right result leftCase rightCase value =>
      some (.betaSumRight (eraseK1uContext signature context)
        (eraseK1uType signature left) (eraseK1uType signature right)
        (eraseK1uType signature result) (eraseK1uTerm signature leftCase)
        (eraseK1uTerm signature rightCase) (eraseK1uTerm signature value))
  | .betaIdentity context type value motive reflexiveCase =>
      some (.betaIdentity (eraseK1uContext signature context)
        (eraseK1uType signature type) (eraseK1uTerm signature value)
        (eraseK1uType signature motive)
        (eraseK1uTerm signature reflexiveCase))
  | .betaW context code result step layer => some (.betaW
      (eraseK1uContext signature context) (eraseK1uPolynomial signature code)
      (eraseK1uType signature result) (eraseK1uTerm signature step)
      (eraseK1uTerm signature layer))
  | .betaPolynomialMapConstant context constant source target function layer =>
      some (.betaPolynomialMapConstant (eraseK1uContext signature context)
        (eraseK1uType signature constant) (eraseK1uType signature source)
        (eraseK1uType signature target) (eraseK1uTerm signature function)
        (eraseK1uTerm signature layer))
  | .betaPolynomialMapRecursive context source target function layer =>
      some (.betaPolynomialMapRecursive (eraseK1uContext signature context)
        (eraseK1uType signature source) (eraseK1uType signature target)
        (eraseK1uTerm signature function) (eraseK1uTerm signature layer))
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      some (.betaPolynomialMapSumLeft (eraseK1uContext signature context)
        (eraseK1uPolynomial signature left) (eraseK1uPolynomial signature right)
        (eraseK1uType signature source) (eraseK1uType signature target)
        (eraseK1uTerm signature function) (eraseK1uTerm signature layer))
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      some (.betaPolynomialMapSumRight (eraseK1uContext signature context)
        (eraseK1uPolynomial signature left) (eraseK1uPolynomial signature right)
        (eraseK1uType signature source) (eraseK1uType signature target)
        (eraseK1uTerm signature function) (eraseK1uTerm signature layer))
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      some (.betaPolynomialMapProduct (eraseK1uContext signature context)
        (eraseK1uType signature domain) (eraseK1uPolynomial signature body)
        (eraseK1uType signature source) (eraseK1uType signature target)
        (eraseK1uTerm signature function) (eraseK1uTerm signature layer))
  | .typeUniverse _ _ | .typeEl _ _ _ | .codeEmpty _ _ | .codeUnit _ _
  | .codeSum _ _ _ _ | .codePi _ _ _ _ | .codeSigma _ _ _ _
  | .codeIdentity _ _ _ _ _ | .codeLift _ _ _ | .codeLowerUniverse _ _
  | .quote _ _ _ | .elEmptyCompute _ _ | .elUnitCompute _ _
  | .elSumCompute _ _ _ _ | .elPiCompute _ _ _ _
  | .elSigmaCompute _ _ _ _ | .elIdentityCompute _ _ _ _ _
  | .elLiftCompute _ _ _ | .elLowerUniverseCompute _ _ => none

theorem eraseK1uBaseRuleCode_premises
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    (code : K1uRuleCode signature) (baseCode : K1pRuleCode base.signature)
    (exact : eraseK1uBaseRuleCode signature code = some baseCode) :
    List.map (eraseK1uJudgment signature) code.premises =
      baseCode.premises := by
  cases code <;>
    dsimp only [eraseK1uBaseRuleCode] at exact
  all_goals cases exact
  all_goals
    dsimp only [K1uRuleCode.premises, K1uRuleCode.formationPrefix,
      K1uRuleCode.specificPremises, K1pRuleCode.premises,
      K1pRuleCode.formationPrefix, K1pRuleCode.specificPremises,
      eraseK1uJudgment, eraseK1uContext, eraseK1uType, eraseK1uTerm,
      eraseK1uRelationArguments, eraseK1uPolynomial,
      List.map, List.append]
  all_goals
    repeat
      first
      | rw [List.map_cons]
      | rw [List.map_nil]
      | rw [List.nil_append]
      | rw [List.cons_append]
      | rw [eraseK1uJudgment]
      | rw [eraseK1uContext]
      | rw [eraseK1uType]
      | rw [eraseK1uTerm]
      | rw [eraseK1uPolynomial]
      | rw [eraseK1uContext_append]
      | rw [eraseK1uType_instantiate]
      | rw [eraseK1uTerm_instantiate]
      | rw [eraseK1uPolynomial_action]
      | rw [eraseK1uRelationArguments_formationPremises]
      | rw [eraseK1uIdentityMotiveContext]
      | rw [eraseK1uIdentityReflexiveType]
      | rw [eraseK1uIdentityResultType]
      | rw [eraseK1uWRecursiveFunction]
      | rw [eraseK1uPolynomialProductMapResult]
      | rw [eraseK1uType_rename]
      | rw [eraseK1uTerm_rename]
      | rw [eraseK1uPolynomial_rename]
      | rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]
      | rfl
  all_goals
    first
    | rfl
    | exact congrArg
        (fun lookup =>
          [K1pJudgment.wellFormedContext
              (eraseK1uContext signature _),
            K1pJudgment.wellFormedType
              (eraseK1uContext signature _) lookup])
        (k1uLookupErasureReceipt signature _ _).lookupExact

theorem eraseK1uBaseRuleCode_conclusion
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    (code : K1uRuleCode signature) (baseCode : K1pRuleCode base.signature)
    (exact : eraseK1uBaseRuleCode signature code = some baseCode) :
    eraseK1uJudgment signature code.conclusion = baseCode.conclusion := by
  cases code <;>
    dsimp only [eraseK1uBaseRuleCode] at exact
  all_goals cases exact
  all_goals
    dsimp only [K1uRuleCode.conclusion, K1pRuleCode.conclusion,
      eraseK1uJudgment, eraseK1uContext, eraseK1uType, eraseK1uTerm,
      eraseK1uPolynomial, List.map, List.append]
  all_goals
    repeat
      first
      | rw [eraseK1uJudgment]
      | rw [eraseK1uContext]
      | rw [eraseK1uType]
      | rw [eraseK1uTerm]
      | rw [eraseK1uPolynomial]
      | rw [eraseK1uContext_append]
      | rw [eraseK1uType_instantiate]
      | rw [eraseK1uTerm_instantiate]
      | rw [eraseK1uPolynomial_action]
      | rw [eraseK1uIdentityResultType]
      | rw [eraseK1uWRecursiveFunction]
      | rw [eraseK1uPolynomialProductMapResult]
      | rw [eraseK1uType_rename]
      | rw [eraseK1uTerm_rename]
      | rw [eraseK1uPolynomial_rename]
      | rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]
      | rfl
  all_goals
    first
    | rfl
    | exact congrArg
        (fun lookup =>
          K1pJudgment.hasType (eraseK1uContext signature _)
            (.variable _) lookup)
        (k1uLookupErasureReceipt signature _ _).lookupExact

/-- Apply an exact erased base rule to the recursively reflected premises. -/
def realizeK1uBaseRule
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    (code : K1uRuleCode signature) (baseCode : K1pRuleCode base.signature)
    (exact : eraseK1uBaseRuleCode signature code = some baseCode)
    (premises : K1pChecking.DerivationList base.signature
      (List.map (eraseK1uJudgment signature) code.premises)) :
    K1pChecking.Derivation base.signature
      (eraseK1uJudgment signature code.conclusion) :=
  transportK1pDerivation
    (eraseK1uBaseRuleCode_conclusion signature code baseCode exact).symm
    (.apply (K1pChecking.acceptedRule base.signature baseCode)
      (CheckedRuleSystem.DerivationList.transport
        (system := k1pRuleSystem base.signature)
        (eraseK1uBaseRuleCode_premises signature code baseCode exact)
        premises))

/-- Base type reflexivity applied to the exact formation receipt that it
consumes. -/
def k1uErasedTypeReflexivity
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {type : K1pRawType signature scope}
    (formation : K1pChecking.Derivation signature
      (.wellFormedType context type)) :
    K1pChecking.Derivation signature (.equalType context type type) :=
  .apply
    (K1pChecking.acceptedRule signature (.typeReflexivity context type))
    (.cons formation .nil)

/-- Join two reflexive witnesses through the base transitivity rule.  Both
endpoint formation receipts occur in the resulting derivation. -/
def k1uErasedTypeReflexivityFromBoth
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {type : K1pRawType signature scope}
    (leftFormation rightFormation : K1pChecking.Derivation signature
      (.wellFormedType context type)) :
    K1pChecking.Derivation signature (.equalType context type type) :=
  .apply
    (K1pChecking.acceptedRule signature
      (.typeTransitivity context type type type))
    (.cons leftFormation
      (.cons rightFormation
        (.cons (k1uErasedTypeReflexivity leftFormation)
          (.cons (k1uErasedTypeReflexivity rightFormation) .nil))))

/-- Sequence a received formation authority before a second derived
formation.  This is used only where erasure identifies two source-side
formation obligations with the same base obligation. -/
def k1uSequenceTypeFormation
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {first second : K1pRawType signature scope}
    (received : K1pChecking.Derivation signature
      (.wellFormedType context first))
    (produced : K1pChecking.Derivation signature
      (.wellFormedType context second)) :
    K1pChecking.Derivation signature (.wellFormedType context second) :=
  let exposed := exposeK1pDerivation received
  match exposed with
  | ⟨_rule, _exact, _premises⟩ => produced

/-- Erasure of quotation uses the received context, universe formation and
code formation: the code receipt supplies one context authority, while the
explicit context receipt constructs the unit formation consumed by the
introduction rule. -/
def realizeK1uQuote
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1uContext signature scope)
    {level : TowerLevel} (code : K1uCanonicalCode signature scope level)
    (contextFormation : K1pChecking.Derivation base.signature
      (.wellFormedContext (eraseK1uContext signature context)))
    (universeFormation : K1pChecking.Derivation base.signature
      (.wellFormedType (eraseK1uContext signature context) .unit))
    (codeFormation : K1pChecking.Derivation base.signature
      (.wellFormedType (eraseK1uContext signature context)
        (eraseK1uCanonicalCode signature code))) :
    K1pChecking.Derivation base.signature
      (eraseK1uJudgment signature
        (K1uRuleCode.conclusion (.quote context level code))) :=
  let contextFromCode :=
    (k1pFormationInversion base.signature).contextOfType codeFormation
  let unitFromContext : K1pChecking.Derivation base.signature
      (.wellFormedType (eraseK1uContext signature context) .unit) :=
    .apply
      (K1pChecking.acceptedRule base.signature
        (.typeUnit (eraseK1uContext signature context)))
      (.cons contextFormation .nil)
  .apply
    (K1pChecking.acceptedRule base.signature
      (.unitIntro (eraseK1uContext signature context)))
    (.cons contextFromCode (.cons
      (k1uSequenceTypeFormation universeFormation unitFromContext) .nil))

/-- Exhaustive compilation of every canonical-universe rule. -/
def realizeK1uUniverseRule
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    (code : K1uRuleCode signature)
    (noBase : eraseK1uBaseRuleCode signature code = none)
    (premises : K1pChecking.DerivationList base.signature
      (List.map (eraseK1uJudgment signature) code.premises)) :
    K1pChecking.Derivation base.signature
      (eraseK1uJudgment signature code.conclusion) := by
  cases code
  case typeUniverse context level =>
      exact match premises with
      | .cons contextFormation .nil =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeUnit (eraseK1uContext signature context)))
            (.cons contextFormation .nil)
  case typeEl context level code =>
      exact match premises with
      | .cons _contextFormation (.cons codeFormation .nil) => codeFormation
  case codeEmpty context level =>
      exact match premises with
      | .cons contextFormation .nil =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeEmpty (eraseK1uContext signature context)))
            (.cons contextFormation .nil)
  case codeUnit context level =>
      exact match premises with
      | .cons contextFormation .nil =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeUnit (eraseK1uContext signature context)))
            (.cons contextFormation .nil)
  case codeSum context level left right =>
      exact match premises with
      | .cons contextFormation
          (.cons leftFormation (.cons rightFormation .nil)) =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeSum (eraseK1uContext signature context)
                (eraseK1uCanonicalCode signature left)
                (eraseK1uCanonicalCode signature right)))
            (.cons contextFormation
              (.cons leftFormation (.cons rightFormation .nil)))
  case codePi context level domain codomain =>
      exact match premises with
      | .cons contextFormation
          (.cons domainFormation (.cons codomainFormation .nil)) =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typePi (eraseK1uContext signature context)
                (eraseK1uCanonicalCode signature domain)
                (eraseK1uCanonicalCode signature codomain)))
            (.cons contextFormation
              (.cons domainFormation (.cons codomainFormation .nil)))
  case codeSigma context level domain codomain =>
      exact match premises with
      | .cons contextFormation
          (.cons domainFormation (.cons codomainFormation .nil)) =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeSigma (eraseK1uContext signature context)
                (eraseK1uCanonicalCode signature domain)
                (eraseK1uCanonicalCode signature codomain)))
            (.cons contextFormation
              (.cons domainFormation (.cons codomainFormation .nil)))
  case codeIdentity context level domain left right =>
      exact match premises with
      | .cons contextFormation
          (.cons domainFormation
            (.cons leftTyping (.cons rightTyping .nil))) =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeIdentity (eraseK1uContext signature context)
                (eraseK1uCanonicalCode signature domain)
                (eraseK1uTerm signature left) (eraseK1uTerm signature right)))
            (.cons contextFormation
              (.cons domainFormation
                (.cons leftTyping (.cons rightTyping .nil))))
  case codeLift context lower code =>
      exact match premises with
      | .cons _contextFormation (.cons codeFormation .nil) => codeFormation
  case codeLowerUniverse context lower =>
      exact match premises with
      | .cons contextFormation .nil =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeUnit (eraseK1uContext signature context)))
            (.cons contextFormation .nil)
  case quote context level code =>
      exact match premises with
      | .cons contextFormation
          (.cons universeFormation (.cons codeFormation .nil)) =>
          realizeK1uQuote signature context code contextFormation
            universeFormation codeFormation
  case elEmptyCompute context level =>
      exact match premises with
      | .cons leftFormation (.cons rightFormation .nil) =>
          k1uErasedTypeReflexivityFromBoth leftFormation rightFormation
  case elUnitCompute context level =>
      exact match premises with
      | .cons leftFormation (.cons rightFormation .nil) =>
          k1uErasedTypeReflexivityFromBoth leftFormation rightFormation
  case elSumCompute context level left right =>
      exact match premises with
      | .cons leftEndpoint (.cons rightEndpoint
          (.cons leftFormation (.cons rightFormation .nil))) =>
          let formed : K1pChecking.Derivation base.signature
              (.wellFormedType (eraseK1uContext signature context)
                (.sum (eraseK1uCanonicalCode signature left)
                  (eraseK1uCanonicalCode signature right))) :=
            .apply
              (K1pChecking.acceptedRule base.signature
                (.typeSum (eraseK1uContext signature context)
                  (eraseK1uCanonicalCode signature left)
                  (eraseK1uCanonicalCode signature right)))
              (.cons
                ((k1pFormationInversion base.signature).contextOfType
                  leftEndpoint)
                (.cons leftFormation (.cons rightFormation .nil)))
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeTransitivity (eraseK1uContext signature context)
                (.sum (eraseK1uCanonicalCode signature left)
                  (eraseK1uCanonicalCode signature right))
                (.sum (eraseK1uCanonicalCode signature left)
                  (eraseK1uCanonicalCode signature right))
                (.sum (eraseK1uCanonicalCode signature left)
                  (eraseK1uCanonicalCode signature right))))
            (.cons leftEndpoint (.cons rightEndpoint
              (.cons (k1uErasedTypeReflexivity formed)
                (.cons (k1uErasedTypeReflexivity rightEndpoint) .nil))))
  case elPiCompute context level domain codomain =>
      exact match premises with
      | .cons leftEndpoint (.cons rightEndpoint
          (.cons domainFormation (.cons codomainFormation .nil))) =>
          let formed : K1pChecking.Derivation base.signature
              (.wellFormedType (eraseK1uContext signature context)
                (.pi (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))) :=
            .apply
              (K1pChecking.acceptedRule base.signature
                (.typePi (eraseK1uContext signature context)
                  (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain)))
              (.cons
                ((k1pFormationInversion base.signature).contextOfType
                  leftEndpoint)
                (.cons domainFormation (.cons codomainFormation .nil)))
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeTransitivity (eraseK1uContext signature context)
                (.pi (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))
                (.pi (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))
                (.pi (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))))
            (.cons leftEndpoint (.cons rightEndpoint
              (.cons (k1uErasedTypeReflexivity formed)
                (.cons (k1uErasedTypeReflexivity rightEndpoint) .nil))))
  case elSigmaCompute context level domain codomain =>
      exact match premises with
      | .cons leftEndpoint (.cons rightEndpoint
          (.cons domainFormation (.cons codomainFormation .nil))) =>
          let formed : K1pChecking.Derivation base.signature
              (.wellFormedType (eraseK1uContext signature context)
                (.sigma (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))) :=
            .apply
              (K1pChecking.acceptedRule base.signature
                (.typeSigma (eraseK1uContext signature context)
                  (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain)))
              (.cons
                ((k1pFormationInversion base.signature).contextOfType
                  leftEndpoint)
                (.cons domainFormation (.cons codomainFormation .nil)))
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeTransitivity (eraseK1uContext signature context)
                (.sigma (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))
                (.sigma (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))
                (.sigma (eraseK1uCanonicalCode signature domain)
                  (eraseK1uCanonicalCode signature codomain))))
            (.cons leftEndpoint (.cons rightEndpoint
              (.cons (k1uErasedTypeReflexivity formed)
                (.cons (k1uErasedTypeReflexivity rightEndpoint) .nil))))
  case elIdentityCompute context level domain left right =>
      exact match premises with
      | .cons leftEndpoint (.cons rightEndpoint
          (.cons domainFormation
            (.cons leftTyping (.cons rightTyping .nil)))) =>
          let formed : K1pChecking.Derivation base.signature
              (.wellFormedType (eraseK1uContext signature context)
                (.identity (eraseK1uCanonicalCode signature domain)
                  (eraseK1uTerm signature left) (eraseK1uTerm signature right))) :=
            .apply
              (K1pChecking.acceptedRule base.signature
                (.typeIdentity (eraseK1uContext signature context)
                  (eraseK1uCanonicalCode signature domain)
                  (eraseK1uTerm signature left) (eraseK1uTerm signature right)))
              (.cons
                ((k1pFormationInversion base.signature).contextOfType
                  leftEndpoint)
                (.cons domainFormation
                  (.cons leftTyping (.cons rightTyping .nil))))
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeTransitivity (eraseK1uContext signature context)
                (.identity (eraseK1uCanonicalCode signature domain)
                  (eraseK1uTerm signature left) (eraseK1uTerm signature right))
                (.identity (eraseK1uCanonicalCode signature domain)
                  (eraseK1uTerm signature left) (eraseK1uTerm signature right))
                (.identity (eraseK1uCanonicalCode signature domain)
                  (eraseK1uTerm signature left) (eraseK1uTerm signature right))))
            (.cons leftEndpoint (.cons rightEndpoint
              (.cons (k1uErasedTypeReflexivity formed)
                (.cons (k1uErasedTypeReflexivity rightEndpoint) .nil))))
  case elLiftCompute context lower code =>
      exact match premises with
      | .cons leftEndpoint (.cons rightEndpoint
          (.cons codeFormation .nil)) =>
          .apply
            (K1pChecking.acceptedRule base.signature
              (.typeTransitivity (eraseK1uContext signature context)
                (eraseK1uCanonicalCode signature code)
                (eraseK1uCanonicalCode signature code)
                (eraseK1uCanonicalCode signature code)))
            (.cons leftEndpoint (.cons rightEndpoint
              (.cons (k1uErasedTypeReflexivity codeFormation)
                (.cons (k1uErasedTypeReflexivity rightEndpoint) .nil))))
  case elLowerUniverseCompute context lower =>
      exact match premises with
      | .cons leftFormation (.cons rightFormation .nil) =>
          k1uErasedTypeReflexivityFromBoth leftFormation rightFormation
  all_goals
    change some _ = none at noBase
    contradiction

/-- Total closed realization of every `K1u` rule after exact erasure of its
ordered premises. -/
def realizeK1uRule
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    (code : K1uRuleCode signature)
    (premises : K1pChecking.DerivationList base.signature
      (List.map (eraseK1uJudgment signature) code.premises)) :
    K1pChecking.Derivation base.signature
      (eraseK1uJudgment signature code.conclusion) :=
  match exact : eraseK1uBaseRuleCode signature code with
  | some baseCode =>
      realizeK1uBaseRule signature code baseCode exact premises
  | none => realizeK1uUniverseRule signature code exact premises

/-- The intermediate checked system whose rule applications retain every
mapped `K1u` premise as an exact open leaf. -/
abbrev k1uPremiseRetainingSystem
    {base : ReconstructibleTheory} (signature : K1uSignature base) :=
  CheckedRuleSystem.premiseRetainingSystem
    (k1uRuleSystem signature) (k1pRuleSystem base.signature)
    (eraseK1uJudgment signature)

/-- Position-preserving translation of every accepted `K1u` rule into the
premise-retaining compiled system. -/
def k1uDerivedRuleTranslation
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    DerivedRuleTranslation (k1uRuleSystem signature)
      (k1uPremiseRetainingSystem signature) :=
  CheckedRuleSystem.PremiseRetaining.translation

/-- Extensional compiler from retained `K1u` macro-rules to `K1p`. -/
def k1uPremiseRetainingCompiler
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    CheckedRuleSystem.PremiseRetainingCompiler
      (k1uRuleSystem signature) (k1pRuleSystem base.signature)
      (eraseK1uJudgment signature) where
  realizeRule rule premises := realizeK1uRule signature rule.1 premises

/-- Retain the complete ordered premise provenance of a universe derivation. -/
def retainK1uDerivation
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {judgment : K1uJudgment signature}
    (derivation : K1uChecking.Derivation signature judgment) :
    (k1uPremiseRetainingSystem signature).Derivation
      (eraseK1uJudgment signature judgment) :=
  (k1uDerivedRuleTranslation signature).mapDerivation derivation

/-- Ordered-list counterpart of `retainK1uDerivation`. -/
def retainK1uDerivationList
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {judgments : List (K1uJudgment signature)}
    (derivations : K1uChecking.DerivationList signature judgments) :
    (k1uPremiseRetainingSystem signature).DerivationList
      (judgments.map (eraseK1uJudgment signature)) :=
  (k1uDerivedRuleTranslation signature).mapDerivationList derivations

/-- Compile a provenance-retaining universe derivation to its extensional
`K1p` readout. -/
def compileRetainedK1uDerivation
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {judgment : K1pJudgment base.signature}
    (derivation : (k1uPremiseRetainingSystem signature).Derivation judgment) :
    K1pChecking.Derivation base.signature judgment :=
  (k1uPremiseRetainingCompiler signature).mapDerivation derivation

/-- Ordered-list counterpart of `compileRetainedK1uDerivation`. -/
def compileRetainedK1uDerivationList
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {judgments : List (K1pJudgment base.signature)}
    (derivations :
      (k1uPremiseRetainingSystem signature).DerivationList judgments) :
    K1pChecking.DerivationList base.signature judgments :=
  (k1uPremiseRetainingCompiler signature).mapDerivationList derivations

/-- Reflect an ordered `K1u` derivation list through the mandatory retained
provenance layer and its explicit extensional compiler. -/
def reflectK1uDerivationList
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {judgments : List (K1uJudgment signature)}
    (derivations : K1uChecking.DerivationList signature judgments) :
    K1pChecking.DerivationList base.signature
      (judgments.map (eraseK1uJudgment signature)) :=
  compileRetainedK1uDerivationList signature
    (retainK1uDerivationList signature derivations)

/-- Reflect every universe derivation through the premise-retaining compiled
system.  The final `K1p` derivation is an extensional readout. -/
def reflectK1uDerivation
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {judgment : K1uJudgment signature}
    (derivation : K1uChecking.Derivation signature judgment) :
    K1pChecking.Derivation base.signature
      (eraseK1uJudgment signature judgment) :=
  compileRetainedK1uDerivation signature
    (retainK1uDerivation signature derivation)

/-- Total conservativity of the canonical Tarski fragment over `K1p`. -/
def k1uConservativeTranslation (theory : K1uTheory) :
    ConservativeTranslation theory.base.ruleSystem theory.ruleSystem where
  forward := k1pK1uRuleEmbedding theory
  reflectDerivation := fun {judgment} derivation =>
    transportK1pDerivation
      (eraseK1uJudgment_embedK1p theory.signature judgment)
      (reflectK1uDerivation theory.signature derivation)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uBaseRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uBaseRuleCode_premises
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uBaseRuleCode_conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1uBaseRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uErasedTypeReflexivity
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSequenceTypeFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1uQuote
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1uUniverseRule
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1uRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uPremiseRetainingSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uDerivedRuleTranslation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uPremiseRetainingCompiler
#print axioms ConstitutiveSearch.TheoryReconstruction.retainK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.retainK1uDerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.compileRetainedK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.compileRetainedK1uDerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK1uDerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConservativeTranslation
/- AXIOM_AUDIT_END -/
