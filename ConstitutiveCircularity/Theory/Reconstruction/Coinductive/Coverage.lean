import ConstitutiveCircularity.Theory.Construction.ConservativeTranslation
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Functoriality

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

def k1InfinityConstitutedConservativeTranslation (theory : K1InfinityTheory) :
    ConservativeTranslation theory.ruleSystem
      (k1InfinityConstitutedRuleSystem theory.objectSignature) where
  forward := k1InfinityEncodingMorphism theory
  reflectDerivation := reflectK1InfinityDerivation

structure K1InfinityReconstructionCoverage
    (theory : K1InfinityTheory) : Type 1 where
  contextSourceReturn :
    {scope : Nat} → (context : K1InfinityContext theory.signature scope) →
      projectK1InfinityContext (@constituteK1InfinityContext theory.objectSignature _ context) = context
  contextTargetReturn :
    {scope : Nat} → (context : K1InfinityConstitutedContext theory.objectSignature scope) →
      constituteK1InfinityContext (projectK1InfinityContext context) = context
  typeSourceReturn :
    {scope : Nat} → (type : K1InfinityRawType theory.signature scope) →
      projectK1InfinityType (@constituteK1InfinityType theory.objectSignature _ type) = type
  typeTargetReturn :
    {scope : Nat} → (type : K1InfinityConstitutedType theory.objectSignature scope) →
      constituteK1InfinityType (projectK1InfinityType type) = type
  termSourceReturn :
    {scope : Nat} → (term : K1InfinityRawTerm theory.signature scope) →
      projectK1InfinityTerm (@constituteK1InfinityTerm theory.objectSignature _ term) = term
  termTargetReturn :
    {scope : Nat} → (term : K1InfinityConstitutedTerm theory.objectSignature scope) →
      constituteK1InfinityTerm (projectK1InfinityTerm term) = term
  polynomialSourceReturn :
    {scope : Nat} → (code : K1InfinityPolynomialCode theory.signature scope) →
      projectK1InfinityPolynomial (@constituteK1InfinityPolynomial theory.objectSignature _ code) = code
  polynomialTargetReturn :
    {scope : Nat} → (code : K1InfinityConstitutedPolynomial theory.objectSignature scope) →
      constituteK1InfinityPolynomial (projectK1InfinityPolynomial code) = code
  judgmentSourceReturn :
    (judgment : K1InfinityJudgment theory.signature) →
      projectK1InfinityJudgment (@constituteK1InfinityJudgment theory.objectSignature judgment) = judgment
  judgmentTargetReturn :
    (judgment : K1InfinityConstitutedJudgment theory.objectSignature) →
      constituteK1InfinityJudgment (projectK1InfinityJudgment judgment) = judgment
  ruleSourceReturn :
    (rule : K1InfinityRuleCode theory.signature) →
      projectK1InfinityConstitutedRuleCode (@constituteK1InfinityRuleCode theory.objectSignature rule) = rule
  ruleTargetReturn :
    (rule : K1InfinityConstitutedRuleCode theory.objectSignature) →
      constituteK1InfinityRuleCode (projectK1InfinityConstitutedRuleCode rule) = rule
  acceptedRuleSourceReturn :
    (rule : theory.ruleSystem.Rule) →
      projectK1InfinityAcceptedRule (@constituteK1InfinityAcceptedRule theory.objectSignature rule) = rule
  acceptedRuleTargetReturn :
    (rule : (k1InfinityConstitutedRuleSystem theory.objectSignature).Rule) →
      constituteK1InfinityAcceptedRule (projectK1InfinityAcceptedRule rule) = rule
  rawCodeSourceReturn :
    (code : K1InfinityChecking.RawDerivationCode theory.signature) →
      projectK1InfinityRawDerivationCode (@constituteK1InfinityRawDerivationCode theory.objectSignature code) = code
  rawCodeTargetReturn :
    (code : K1InfinityConstitutedChecking.RawDerivationCode theory.objectSignature) →
      constituteK1InfinityRawDerivationCode (projectK1InfinityRawDerivationCode code) = code
  derivationSourceReturn :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
      TheoryMorphism.transportDerivation
          (@project_constituteK1InfinityJudgment theory.objectSignature judgment)
          ((k1InfinityReflectionMorphism theory).mapDerivation
            ((k1InfinityEncodingMorphism theory).mapDerivation derivation)) =
        derivation
  derivationTargetReturn :
    {judgment : K1InfinityConstitutedJudgment theory.objectSignature} →
      (derivation :
        K1InfinityConstitutedChecking.Derivation theory.objectSignature judgment) →
      TheoryMorphism.transportDerivation
          (@constitute_projectK1InfinityJudgment theory.objectSignature judgment)
          ((k1InfinityEncodingMorphism theory).mapDerivation
            ((k1InfinityReflectionMorphism theory).mapDerivation derivation)) =
        derivation
  arbitraryTargetReflection :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation :
        K1InfinityConstitutedChecking.Derivation theory.objectSignature
          (@constituteK1InfinityJudgment theory.objectSignature judgment)) →
      reflectK1InfinityDerivation derivation =
        (k1InfinityConstitutedConservativeTranslation theory).reflectDerivation derivation
  forwardChecker :
    (code : K1InfinityChecking.RawDerivationCode theory.signature) →
      (k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation
          (@constituteK1InfinityRawDerivationCode theory.objectSignature code) =
        Option.map (k1InfinityEncodingMorphism theory).mapCheckedDerivation
          ((k1InfinityRuleSystem theory.signature).checkDerivation code)
  backwardChecker :
    (code : K1InfinityConstitutedChecking.RawDerivationCode theory.objectSignature) →
      (k1InfinityRuleSystem theory.signature).checkDerivation
          (projectK1InfinityRawDerivationCode code) =
        Option.map (k1InfinityReflectionMorphism theory).mapCheckedDerivation
          ((k1InfinityConstitutedRuleSystem theory.objectSignature).checkDerivation code)
  historyProduced :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
        K1InfinityConstitutedDerivationHistory theory derivation
  sourceHistoryProduced :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
        K1InfinitySourceDerivationHistory theory derivation
  sourceHistoryMapped :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
        K1InfinityMappedSourceDerivationHistory theory derivation
  mappedHistoryRootExact :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
      HEq
        ((k1InfinityMappedSourceDerivationHistory derivation).nodes.get
          (k1InfinityMappedSourceDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1InfinityJudgment theory.objectSignature judgment)
          (constituteK1InfinityDerivation derivation))
  mappedPremiseReferenceExact :
    {source : List theory.ruleSystem.CheckedDerivation} →
      (reference : CheckedPremiseReference theory.ruleSystem source) →
      HEq
        ((source.map
          (k1InfinityEncodingMorphism theory).mapCheckedDerivation).get
            (mapK1InfinitySourcePremiseReference reference).slot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1InfinityJudgment theory.objectSignature reference.judgment)
          (@constituteK1InfinityDerivation theory reference.judgment
            reference.derivation))
  historyRootExact :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
      HEq
        ((k1InfinityConstitutedDerivationHistory derivation).nodeChecked
          (k1InfinityConstitutedDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1InfinityJudgment theory.objectSignature judgment)
          (constituteK1InfinityDerivation derivation))
  historyRootReflects :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
      reflectK1InfinityDerivation
          (TheoryMorphism.transportDerivation
            (checkedJudgmentExactOfHEq
              (k1InfinityConstitutedDerivationHistory_rootExact derivation))
            ((k1InfinityConstitutedDerivationHistory derivation).nodeChecked
              (k1InfinityConstitutedDerivationHistory derivation).rootSlot).derivation) =
        derivation
  sourceCompositeExact :
    {judgment : K1InfinityJudgment theory.signature} →
      (derivation : K1InfinityChecking.Derivation theory.signature judgment) →
      HEq ((k1InfinitySourceComposite theory).mapDerivation derivation) derivation
  targetCompositeExact :
    {judgment : K1InfinityConstitutedJudgment theory.objectSignature} →
      (derivation :
        K1InfinityConstitutedChecking.Derivation theory.objectSignature judgment) →
      HEq ((k1InfinityTargetComposite theory).mapDerivation derivation) derivation

def k1InfinityReconstructionCoverage
    (theory : K1InfinityTheory) :
    K1InfinityReconstructionCoverage theory where
  contextSourceReturn := fun context =>
    @project_constituteK1InfinityContext theory.objectSignature _ context
  contextTargetReturn := fun context =>
    @constitute_projectK1InfinityContext theory.objectSignature _ context
  typeSourceReturn := fun type =>
    @project_constituteK1InfinityType theory.objectSignature _ type
  typeTargetReturn := fun type =>
    @constitute_projectK1InfinityType theory.objectSignature _ type
  termSourceReturn := fun term =>
    @project_constituteK1InfinityTerm theory.objectSignature _ term
  termTargetReturn := fun term =>
    @constitute_projectK1InfinityTerm theory.objectSignature _ term
  polynomialSourceReturn := fun code =>
    @project_constituteK1InfinityPolynomial theory.objectSignature _ code
  polynomialTargetReturn := fun code =>
    @constitute_projectK1InfinityPolynomial theory.objectSignature _ code
  judgmentSourceReturn := fun judgment =>
    @project_constituteK1InfinityJudgment theory.objectSignature judgment
  judgmentTargetReturn := fun judgment =>
    @constitute_projectK1InfinityJudgment theory.objectSignature judgment
  ruleSourceReturn := fun rule =>
    @project_constituteK1InfinityRuleCode theory.objectSignature rule
  ruleTargetReturn := fun rule =>
    @constitute_projectK1InfinityConstitutedRuleCode theory.objectSignature rule
  acceptedRuleSourceReturn := fun rule =>
    @project_constituteK1InfinityAcceptedRule theory.objectSignature rule
  acceptedRuleTargetReturn := fun rule =>
    @constitute_projectK1InfinityAcceptedRule theory.objectSignature rule
  rawCodeSourceReturn := fun code =>
    @project_constituteK1InfinityRawDerivationCode theory.objectSignature code
  rawCodeTargetReturn := fun code =>
    @constitute_projectK1InfinityRawDerivationCode theory.objectSignature code
  derivationSourceReturn := k1InfinitySourceDerivationRoundTrip
  derivationTargetReturn := k1InfinityTargetDerivationRoundTrip
  arbitraryTargetReflection := fun _ => rfl
  forwardChecker := k1InfinityForwardCheckerNaturality theory
  backwardChecker := k1InfinityBackwardCheckerNaturality theory
  historyProduced := k1InfinityConstitutedDerivationHistory
  sourceHistoryProduced := k1InfinitySourceDerivationHistory
  sourceHistoryMapped := k1InfinityMappedSourceDerivationHistory
  mappedHistoryRootExact := k1InfinityMappedSourceDerivationHistory_rootExact
  mappedPremiseReferenceExact := mapK1InfinitySourcePremiseReference_exact
  historyRootExact := k1InfinityConstitutedDerivationHistory_rootExact
  historyRootReflects := k1InfinityConstitutedDerivationHistory_rootReflects
  sourceCompositeExact := k1InfinitySourceComposite_derivation
  targetCompositeExact := k1InfinityTargetComposite_derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedConservativeTranslation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityReconstructionCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityReconstructionCoverage
/- AXIOM_AUDIT_END -/
