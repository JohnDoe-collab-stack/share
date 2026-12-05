import ConstitutiveCircularity.Theory.Construction.ConservativeTranslation
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Functoriality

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

def k1qConstitutedConservativeTranslation (theory : K1qTheory) :
    ConservativeTranslation theory.ruleSystem
      (k1qConstitutedRuleSystem theory.objectSignature) where
  forward := k1qEncodingMorphism theory
  reflectDerivation := reflectK1qConstitutedDerivation

structure K1qReconstructionCoverage
    (theory : K1qTheory) : Type 1 where
  contextSourceReturn :
    {scope : Nat} → (context : K1qContext theory.signature scope) →
      projectK1qContext (@constituteK1qContext theory.objectSignature _ context) = context
  contextTargetReturn :
    {scope : Nat} → (context : K1qConstitutedContext theory.objectSignature scope) →
      constituteK1qContext (projectK1qContext context) = context
  typeSourceReturn :
    {scope : Nat} → (type : K1qRawType theory.signature scope) →
      projectK1qType (@constituteK1qType theory.objectSignature _ type) = type
  typeTargetReturn :
    {scope : Nat} → (type : K1qConstitutedType theory.objectSignature scope) →
      constituteK1qType (projectK1qType type) = type
  termSourceReturn :
    {scope : Nat} → (term : K1qRawTerm theory.signature scope) →
      projectK1qTerm (@constituteK1qTerm theory.objectSignature _ term) = term
  termTargetReturn :
    {scope : Nat} → (term : K1qConstitutedTerm theory.objectSignature scope) →
      constituteK1qTerm (projectK1qTerm term) = term
  polynomialSourceReturn :
    {scope : Nat} → (code : K1qPolynomialCode theory.signature scope) →
      projectK1qPolynomial (@constituteK1qPolynomial theory.objectSignature _ code) = code
  polynomialTargetReturn :
    {scope : Nat} → (code : K1qConstitutedPolynomial theory.objectSignature scope) →
      constituteK1qPolynomial (projectK1qPolynomial code) = code
  judgmentSourceReturn :
    (judgment : K1qJudgment theory.signature) →
      projectK1qJudgment (@constituteK1qJudgment theory.objectSignature judgment) = judgment
  judgmentTargetReturn :
    (judgment : K1qConstitutedJudgment theory.objectSignature) →
      constituteK1qJudgment (projectK1qJudgment judgment) = judgment
  ruleSourceReturn :
    (rule : K1qRuleCode theory.signature) →
      projectK1qRuleCode (@constituteK1qRuleCode theory.objectSignature rule) = rule
  ruleTargetReturn :
    (rule : K1qConstitutedRuleCode theory.objectSignature) →
      constituteK1qRuleCode (projectK1qRuleCode rule) = rule
  acceptedRuleSourceReturn :
    (rule : theory.ruleSystem.Rule) →
      projectK1qAcceptedRule (@constituteK1qAcceptedRule theory.objectSignature rule) = rule
  acceptedRuleTargetReturn :
    (rule : (k1qConstitutedRuleSystem theory.objectSignature).Rule) →
      constituteK1qAcceptedRule (projectK1qAcceptedRule rule) = rule
  rawCodeSourceReturn :
    (code : K1qChecking.RawDerivationCode theory.signature) →
      projectK1qRawDerivationCode (@constituteK1qRawDerivationCode theory.objectSignature code) = code
  rawCodeTargetReturn :
    (code : K1qConstitutedChecking.RawDerivationCode theory.objectSignature) →
      constituteK1qRawDerivationCode (projectK1qRawDerivationCode code) = code
  derivationSourceReturn :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
      TheoryMorphism.transportDerivation
          (@project_constituteK1qJudgment theory.objectSignature judgment)
          ((k1qReflectionMorphism theory).mapDerivation
            ((k1qEncodingMorphism theory).mapDerivation derivation)) =
        derivation
  derivationTargetReturn :
    {judgment : K1qConstitutedJudgment theory.objectSignature} →
      (derivation :
        K1qConstitutedChecking.Derivation theory.objectSignature judgment) →
      TheoryMorphism.transportDerivation
          (@constitute_projectK1qJudgment theory.objectSignature judgment)
          ((k1qEncodingMorphism theory).mapDerivation
            ((k1qReflectionMorphism theory).mapDerivation derivation)) =
        derivation
  arbitraryTargetReflection :
    {judgment : K1qJudgment theory.signature} →
      (derivation :
        K1qConstitutedChecking.Derivation theory.objectSignature
          (@constituteK1qJudgment theory.objectSignature judgment)) →
      reflectK1qConstitutedDerivation derivation =
        (k1qConstitutedConservativeTranslation theory).reflectDerivation derivation
  forwardChecker :
    (code : K1qChecking.RawDerivationCode theory.signature) →
      (k1qConstitutedRuleSystem theory.objectSignature).checkDerivation
          (@constituteK1qRawDerivationCode theory.objectSignature code) =
        Option.map (k1qEncodingMorphism theory).mapCheckedDerivation
          ((k1qRuleSystem theory.signature).checkDerivation code)
  backwardChecker :
    (code : K1qConstitutedChecking.RawDerivationCode theory.objectSignature) →
      (k1qRuleSystem theory.signature).checkDerivation
          (projectK1qRawDerivationCode code) =
        Option.map (k1qReflectionMorphism theory).mapCheckedDerivation
          ((k1qConstitutedRuleSystem theory.objectSignature).checkDerivation code)
  historyProduced :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
        K1qConstitutedDerivationHistory theory derivation
  sourceHistoryProduced :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
        K1qSourceDerivationHistory theory derivation
  sourceHistoryMapped :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
        K1qMappedSourceDerivationHistory theory derivation
  mappedHistoryRootExact :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
      HEq
        ((k1qMappedSourceDerivationHistory derivation).nodes.get
          (k1qMappedSourceDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1qJudgment theory.objectSignature judgment)
          (constituteK1qDerivation derivation))
  mappedPremiseReferenceExact :
    {source : List theory.ruleSystem.CheckedDerivation} →
      (reference : CheckedPremiseReference theory.ruleSystem source) →
      HEq
        ((source.map
          (k1qEncodingMorphism theory).mapCheckedDerivation).get
            (mapK1qSourcePremiseReference reference).slot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1qJudgment theory.objectSignature reference.judgment)
          (@constituteK1qDerivation theory reference.judgment
            reference.derivation))
  historyRootExact :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
      HEq
        ((k1qConstitutedDerivationHistory derivation).nodeChecked
          (k1qConstitutedDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1qJudgment theory.objectSignature judgment)
          (constituteK1qDerivation derivation))
  historyRootReflects :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
      reflectK1qConstitutedDerivation
          (TheoryMorphism.transportDerivation
            (checkedJudgmentExactOfHEq
              (k1qConstitutedDerivationHistory_rootExact derivation))
            ((k1qConstitutedDerivationHistory derivation).nodeChecked
              (k1qConstitutedDerivationHistory derivation).rootSlot).derivation) =
        derivation
  sourceCompositeExact :
    {judgment : K1qJudgment theory.signature} →
      (derivation : K1qChecking.Derivation theory.signature judgment) →
      HEq ((k1qSourceComposite theory).mapDerivation derivation) derivation
  targetCompositeExact :
    {judgment : K1qConstitutedJudgment theory.objectSignature} →
      (derivation :
        K1qConstitutedChecking.Derivation theory.objectSignature judgment) →
      HEq ((k1qTargetComposite theory).mapDerivation derivation) derivation

def k1qReconstructionCoverage
    (theory : K1qTheory) :
    K1qReconstructionCoverage theory where
  contextSourceReturn := fun context =>
    @project_constituteK1qContext theory.objectSignature _ context
  contextTargetReturn := fun context =>
    @constitute_projectK1qContext theory.objectSignature _ context
  typeSourceReturn := fun type =>
    @project_constituteK1qType theory.objectSignature _ type
  typeTargetReturn := fun type =>
    @constitute_projectK1qType theory.objectSignature _ type
  termSourceReturn := fun term =>
    @project_constituteK1qTerm theory.objectSignature _ term
  termTargetReturn := fun term =>
    @constitute_projectK1qTerm theory.objectSignature _ term
  polynomialSourceReturn := fun code =>
    @project_constituteK1qPolynomial theory.objectSignature _ code
  polynomialTargetReturn := fun code =>
    @constitute_projectK1qPolynomial theory.objectSignature _ code
  judgmentSourceReturn := fun judgment =>
    @project_constituteK1qJudgment theory.objectSignature judgment
  judgmentTargetReturn := fun judgment =>
    @constitute_projectK1qJudgment theory.objectSignature judgment
  ruleSourceReturn := fun rule =>
    @project_constituteK1qRuleCode theory.objectSignature rule
  ruleTargetReturn := fun rule =>
    @constitute_projectK1qRuleCode theory.objectSignature rule
  acceptedRuleSourceReturn := fun rule =>
    @project_constituteK1qAcceptedRule theory.objectSignature rule
  acceptedRuleTargetReturn := fun rule =>
    @constitute_projectK1qAcceptedRule theory.objectSignature rule
  rawCodeSourceReturn := fun code =>
    @project_constituteK1qRawDerivationCode theory.objectSignature code
  rawCodeTargetReturn := fun code =>
    @constitute_projectK1qRawDerivationCode theory.objectSignature code
  derivationSourceReturn := k1qSourceDerivationRoundTrip
  derivationTargetReturn := k1qTargetDerivationRoundTrip
  arbitraryTargetReflection := fun _ => rfl
  forwardChecker := k1qForwardCheckerNaturality theory
  backwardChecker := k1qBackwardCheckerNaturality theory
  historyProduced := k1qConstitutedDerivationHistory
  sourceHistoryProduced := k1qSourceDerivationHistory
  sourceHistoryMapped := k1qMappedSourceDerivationHistory
  mappedHistoryRootExact := k1qMappedSourceDerivationHistory_rootExact
  mappedPremiseReferenceExact := mapK1qSourcePremiseReference_exact
  historyRootExact := k1qConstitutedDerivationHistory_rootExact
  historyRootReflects := k1qConstitutedDerivationHistory_rootReflects
  sourceCompositeExact := k1qSourceComposite_derivation
  targetCompositeExact := k1qTargetComposite_derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedConservativeTranslation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qReconstructionCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qReconstructionCoverage
/- AXIOM_AUDIT_END -/
