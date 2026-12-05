import ConstitutiveCircularity.Theory.Construction.ConservativeTranslation
import ConstitutiveCircularity.Theory.Reconstruction.Functoriality

/-!
# Relative reconstruction coverage of the closed `K1p` fragment

The certificate stores laws only. Every function mentioned by those laws is
the canonical producer, projection, morphism, checker or history constructor
defined earlier in the dependency chain.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open TheoryCore

def k1pConservativeTranslation (theory : ReconstructibleTheory) :
    ConservativeTranslation theory.ruleSystem
      (k1pConstitutedRuleSystem theory.signature) where
  forward := k1pEncodingMorphism theory
  reflectDerivation := reflectDerivation

structure K1pReconstructionCoverage
    (theory : ReconstructibleTheory) : Type 1 where
  contextSourceReturn :
    {scope : Nat} → (context : K1pContext theory.signature scope) →
      projectContext (constituteContext context) = context
  contextTargetReturn :
    {scope : Nat} → (context : ConstitutedContext theory.signature scope) →
      constituteContext (projectContext context) = context
  typeSourceReturn :
    {scope : Nat} → (type : K1pRawType theory.signature scope) →
      projectType (constituteType type) = type
  typeTargetReturn :
    {scope : Nat} → (type : ConstitutedType theory.signature scope) →
      constituteType (projectType type) = type
  termSourceReturn :
    {scope : Nat} → (term : K1pRawTerm theory.signature scope) →
      projectTerm (constituteTerm term) = term
  termTargetReturn :
    {scope : Nat} → (term : ConstitutedTerm theory.signature scope) →
      constituteTerm (projectTerm term) = term
  polynomialSourceReturn :
    {scope : Nat} → (code : K1pPolynomialCode theory.signature scope) →
      projectPolynomial (constitutePolynomial code) = code
  polynomialTargetReturn :
    {scope : Nat} → (code : ConstitutedPolynomial theory.signature scope) →
      constitutePolynomial (projectPolynomial code) = code
  judgmentSourceReturn :
    (judgment : K1pJudgment theory.signature) →
      projectJudgment (constituteJudgment judgment) = judgment
  judgmentTargetReturn :
    (judgment : K1pConstitutedJudgment theory.signature) →
      constituteJudgment (projectJudgment judgment) = judgment
  ruleSourceReturn :
    (rule : K1pRuleCode theory.signature) →
      projectRuleCode (constituteRuleCode rule) = rule
  ruleTargetReturn :
    (rule : K1pConstitutedRuleCode theory.signature) →
      constituteRuleCode (projectRuleCode rule) = rule
  acceptedRuleSourceReturn :
    (rule : theory.ruleSystem.Rule) →
      projectAcceptedRule (constituteAcceptedRule rule) = rule
  acceptedRuleTargetReturn :
    (rule : (k1pConstitutedRuleSystem theory.signature).Rule) →
      constituteAcceptedRule (projectAcceptedRule rule) = rule
  rawCodeSourceReturn :
    (code : K1pChecking.RawDerivationCode theory.signature) →
      projectRawDerivationCode (constituteRawDerivationCode code) = code
  rawCodeTargetReturn :
    (code : K1pConstitutedChecking.RawDerivationCode theory.signature) →
      constituteRawDerivationCode (projectRawDerivationCode code) = code
  derivationSourceReturn :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
      TheoryMorphism.transportDerivation
          (project_constituteJudgment judgment)
          ((k1pReflectionMorphism theory).mapDerivation
            ((k1pEncodingMorphism theory).mapDerivation derivation)) =
        derivation
  derivationTargetReturn :
    {judgment : K1pConstitutedJudgment theory.signature} →
      (derivation :
        K1pConstitutedChecking.Derivation theory.signature judgment) →
      TheoryMorphism.transportDerivation
          (constitute_projectJudgment judgment)
          ((k1pEncodingMorphism theory).mapDerivation
            ((k1pReflectionMorphism theory).mapDerivation derivation)) =
        derivation
  arbitraryTargetReflection :
    {judgment : K1pJudgment theory.signature} →
      (derivation :
        K1pConstitutedChecking.Derivation theory.signature
          (constituteJudgment judgment)) →
      reflectDerivation derivation =
        (k1pConservativeTranslation theory).reflectDerivation derivation
  forwardChecker :
    (code : K1pChecking.RawDerivationCode theory.signature) →
      (k1pConstitutedRuleSystem theory.signature).checkDerivation
          (constituteRawDerivationCode code) =
        Option.map (k1pEncodingMorphism theory).mapCheckedDerivation
          ((k1pRuleSystem theory.signature).checkDerivation code)
  backwardChecker :
    (code : K1pConstitutedChecking.RawDerivationCode theory.signature) →
      (k1pRuleSystem theory.signature).checkDerivation
          (projectRawDerivationCode code) =
        Option.map (k1pReflectionMorphism theory).mapCheckedDerivation
          ((k1pConstitutedRuleSystem theory.signature).checkDerivation code)
  historyProduced :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
        K1pConstitutedDerivationHistory theory derivation
  sourceHistoryProduced :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
        K1pSourceDerivationHistory theory derivation
  sourceHistoryMapped :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
        K1pMappedSourceDerivationHistory theory derivation
  mappedHistoryRootExact :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
      HEq
        ((mappedSourceDerivationHistory derivation).nodes.get
          (mappedSourceDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (constituteJudgment judgment)
          (constituteDerivation derivation))
  mappedPremiseReferenceExact :
    {source : List theory.ruleSystem.CheckedDerivation} →
      (reference : CheckedPremiseReference theory.ruleSystem source) →
      HEq
        ((source.map
          (k1pEncodingMorphism theory).mapCheckedDerivation).get
            (mapSourcePremiseReference reference).slot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (constituteJudgment reference.judgment)
          (constituteDerivation reference.derivation))
  historyRootExact :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
      HEq
        ((constitutedDerivationHistory derivation).nodeChecked
          (constitutedDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (constituteJudgment judgment)
          (constituteDerivation derivation))
  historyRootReflects :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
      reflectDerivation
          (TheoryMorphism.transportDerivation
            (checkedJudgmentExactOfHEq
              (constitutedDerivationHistory_rootExact derivation))
            ((constitutedDerivationHistory derivation).nodeChecked
              (constitutedDerivationHistory derivation).rootSlot).derivation) =
        derivation
  sourceCompositeExact :
    {judgment : K1pJudgment theory.signature} →
      (derivation : K1pChecking.Derivation theory.signature judgment) →
      HEq ((sourceComposite theory).mapDerivation derivation) derivation
  targetCompositeExact :
    {judgment : K1pConstitutedJudgment theory.signature} →
      (derivation :
        K1pConstitutedChecking.Derivation theory.signature judgment) →
      HEq ((targetComposite theory).mapDerivation derivation) derivation

def reconstructionCoverage
    (theory : ReconstructibleTheory) :
    K1pReconstructionCoverage theory where
  contextSourceReturn := project_constituteContext
  contextTargetReturn := constitute_projectContext
  typeSourceReturn := project_constituteType
  typeTargetReturn := constitute_projectType
  termSourceReturn := project_constituteTerm
  termTargetReturn := constitute_projectTerm
  polynomialSourceReturn := project_constitutePolynomial
  polynomialTargetReturn := constitute_projectPolynomial
  judgmentSourceReturn := project_constituteJudgment
  judgmentTargetReturn := constitute_projectJudgment
  ruleSourceReturn := project_constituteRuleCode
  ruleTargetReturn := constitute_projectRuleCode
  acceptedRuleSourceReturn := project_constituteAcceptedRule
  acceptedRuleTargetReturn := constitute_projectAcceptedRule
  rawCodeSourceReturn := project_constituteRawDerivationCode
  rawCodeTargetReturn := constitute_projectRawDerivationCode
  derivationSourceReturn := sourceDerivationRoundTrip
  derivationTargetReturn := targetDerivationRoundTrip
  arbitraryTargetReflection := fun _ => rfl
  forwardChecker := forwardCheckerNaturality theory
  backwardChecker := backwardCheckerNaturality theory
  historyProduced := constitutedDerivationHistory
  sourceHistoryProduced := sourceDerivationHistory
  sourceHistoryMapped := mappedSourceDerivationHistory
  mappedHistoryRootExact := mappedSourceDerivationHistory_rootExact
  mappedPremiseReferenceExact := mapSourcePremiseReference_exact
  historyRootExact := constitutedDerivationHistory_rootExact
  historyRootReflects := constitutedDerivationHistory_rootReflects
  sourceCompositeExact := sourceComposite_derivation
  targetCompositeExact := targetComposite_derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pConservativeTranslation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pReconstructionCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.reconstructionCoverage
/- AXIOM_AUDIT_END -/
