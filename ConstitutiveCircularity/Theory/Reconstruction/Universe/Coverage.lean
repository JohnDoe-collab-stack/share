import ConstitutiveCircularity.Theory.Construction.ConservativeTranslation
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Functoriality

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

def k1uConstitutedConservativeTranslation (theory : K1uTheory) :
    ConservativeTranslation theory.ruleSystem
      (k1uConstitutedRuleSystem theory.objectSignature) where
  forward := k1uEncodingMorphism theory
  reflectDerivation := reflectK1uConstitutedDerivation

structure K1uReconstructionCoverage
    (theory : K1uTheory) : Type 1 where
  contextSourceReturn :
    {scope : Nat} → (context : K1uContext theory.signature scope) →
      projectK1uContext (@constituteK1uContext theory.objectSignature _ context) = context
  contextTargetReturn :
    {scope : Nat} → (context : K1uConstitutedContext theory.objectSignature scope) →
      constituteK1uContext (projectK1uContext context) = context
  typeSourceReturn :
    {scope : Nat} → (type : K1uRawType theory.signature scope) →
      projectK1uType (@constituteK1uType theory.objectSignature _ type) = type
  typeTargetReturn :
    {scope : Nat} → (type : K1uConstitutedType theory.objectSignature scope) →
      constituteK1uType (projectK1uType type) = type
  termSourceReturn :
    {scope : Nat} → (term : K1uRawTerm theory.signature scope) →
      projectK1uTerm (@constituteK1uTerm theory.objectSignature _ term) = term
  termTargetReturn :
    {scope : Nat} → (term : K1uConstitutedTerm theory.objectSignature scope) →
      constituteK1uTerm (projectK1uTerm term) = term
  polynomialSourceReturn :
    {scope : Nat} → (code : K1uPolynomialCode theory.signature scope) →
      projectK1uPolynomial (@constituteK1uPolynomial theory.objectSignature _ code) = code
  polynomialTargetReturn :
    {scope : Nat} → (code : K1uConstitutedPolynomial theory.objectSignature scope) →
      constituteK1uPolynomial (projectK1uPolynomial code) = code
  judgmentSourceReturn :
    (judgment : K1uJudgment theory.signature) →
      projectK1uJudgment (@constituteK1uJudgment theory.objectSignature judgment) = judgment
  judgmentTargetReturn :
    (judgment : K1uConstitutedJudgment theory.objectSignature) →
      constituteK1uJudgment (projectK1uJudgment judgment) = judgment
  ruleSourceReturn :
    (rule : K1uRuleCode theory.signature) →
      projectK1uRuleCode (@constituteK1uRuleCode theory.objectSignature rule) = rule
  ruleTargetReturn :
    (rule : K1uConstitutedRuleCode theory.objectSignature) →
      constituteK1uRuleCode (projectK1uRuleCode rule) = rule
  acceptedRuleSourceReturn :
    (rule : theory.ruleSystem.Rule) →
      projectK1uAcceptedRule (@constituteK1uAcceptedRule theory.objectSignature rule) = rule
  acceptedRuleTargetReturn :
    (rule : (k1uConstitutedRuleSystem theory.objectSignature).Rule) →
      constituteK1uAcceptedRule (projectK1uAcceptedRule rule) = rule
  rawCodeSourceReturn :
    (code : K1uChecking.RawDerivationCode theory.signature) →
      projectK1uRawDerivationCode (@constituteK1uRawDerivationCode theory.objectSignature code) = code
  rawCodeTargetReturn :
    (code : K1uConstitutedChecking.RawDerivationCode theory.objectSignature) →
      constituteK1uRawDerivationCode (projectK1uRawDerivationCode code) = code
  derivationSourceReturn :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
      TheoryMorphism.transportDerivation
          (@project_constituteK1uJudgment theory.objectSignature judgment)
          ((k1uReflectionMorphism theory).mapDerivation
            ((k1uEncodingMorphism theory).mapDerivation derivation)) =
        derivation
  derivationTargetReturn :
    {judgment : K1uConstitutedJudgment theory.objectSignature} →
      (derivation :
        K1uConstitutedChecking.Derivation theory.objectSignature judgment) →
      TheoryMorphism.transportDerivation
          (@constitute_projectK1uJudgment theory.objectSignature judgment)
          ((k1uEncodingMorphism theory).mapDerivation
            ((k1uReflectionMorphism theory).mapDerivation derivation)) =
        derivation
  arbitraryTargetReflection :
    {judgment : K1uJudgment theory.signature} →
      (derivation :
        K1uConstitutedChecking.Derivation theory.objectSignature
          (@constituteK1uJudgment theory.objectSignature judgment)) →
      reflectK1uConstitutedDerivation derivation =
        (k1uConstitutedConservativeTranslation theory).reflectDerivation derivation
  forwardChecker :
    (code : K1uChecking.RawDerivationCode theory.signature) →
      (k1uConstitutedRuleSystem theory.objectSignature).checkDerivation
          (@constituteK1uRawDerivationCode theory.objectSignature code) =
        Option.map (k1uEncodingMorphism theory).mapCheckedDerivation
          ((k1uRuleSystem theory.signature).checkDerivation code)
  backwardChecker :
    (code : K1uConstitutedChecking.RawDerivationCode theory.objectSignature) →
      (k1uRuleSystem theory.signature).checkDerivation
          (projectK1uRawDerivationCode code) =
        Option.map (k1uReflectionMorphism theory).mapCheckedDerivation
          ((k1uConstitutedRuleSystem theory.objectSignature).checkDerivation code)
  historyProduced :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
        K1uConstitutedDerivationHistory theory derivation
  sourceHistoryProduced :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
        K1uSourceDerivationHistory theory derivation
  sourceHistoryMapped :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
        K1uMappedSourceDerivationHistory theory derivation
  mappedHistoryRootExact :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
      HEq
        ((k1uMappedSourceDerivationHistory derivation).nodes.get
          (k1uMappedSourceDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1uJudgment theory.objectSignature judgment)
          (constituteK1uDerivation derivation))
  mappedPremiseReferenceExact :
    {source : List theory.ruleSystem.CheckedDerivation} →
      (reference : CheckedPremiseReference theory.ruleSystem source) →
      HEq
        ((source.map
          (k1uEncodingMorphism theory).mapCheckedDerivation).get
            (mapK1uSourcePremiseReference reference).slot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1uJudgment theory.objectSignature reference.judgment)
          (@constituteK1uDerivation theory reference.judgment
            reference.derivation))
  historyRootExact :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
      HEq
        ((k1uConstitutedDerivationHistory derivation).nodeChecked
          (k1uConstitutedDerivationHistory derivation).rootSlot)
        (CheckedRuleSystem.CheckedDerivation.mk
          (@constituteK1uJudgment theory.objectSignature judgment)
          (constituteK1uDerivation derivation))
  historyRootReflects :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
      reflectK1uConstitutedDerivation
          (TheoryMorphism.transportDerivation
            (checkedJudgmentExactOfHEq
              (k1uConstitutedDerivationHistory_rootExact derivation))
            ((k1uConstitutedDerivationHistory derivation).nodeChecked
              (k1uConstitutedDerivationHistory derivation).rootSlot).derivation) =
        derivation
  sourceCompositeExact :
    {judgment : K1uJudgment theory.signature} →
      (derivation : K1uChecking.Derivation theory.signature judgment) →
      HEq ((k1uSourceComposite theory).mapDerivation derivation) derivation
  targetCompositeExact :
    {judgment : K1uConstitutedJudgment theory.objectSignature} →
      (derivation :
        K1uConstitutedChecking.Derivation theory.objectSignature judgment) →
      HEq ((k1uTargetComposite theory).mapDerivation derivation) derivation

def k1uReconstructionCoverage
    (theory : K1uTheory) :
    K1uReconstructionCoverage theory where
  contextSourceReturn := fun context =>
    @project_constituteK1uContext theory.objectSignature _ context
  contextTargetReturn := fun context =>
    @constitute_projectK1uContext theory.objectSignature _ context
  typeSourceReturn := fun type =>
    @project_constituteK1uType theory.objectSignature _ type
  typeTargetReturn := fun type =>
    @constitute_projectK1uType theory.objectSignature _ type
  termSourceReturn := fun term =>
    @project_constituteK1uTerm theory.objectSignature _ term
  termTargetReturn := fun term =>
    @constitute_projectK1uTerm theory.objectSignature _ term
  polynomialSourceReturn := fun code =>
    @project_constituteK1uPolynomial theory.objectSignature _ code
  polynomialTargetReturn := fun code =>
    @constitute_projectK1uPolynomial theory.objectSignature _ code
  judgmentSourceReturn := fun judgment =>
    @project_constituteK1uJudgment theory.objectSignature judgment
  judgmentTargetReturn := fun judgment =>
    @constitute_projectK1uJudgment theory.objectSignature judgment
  ruleSourceReturn := fun rule =>
    @project_constituteK1uRuleCode theory.objectSignature rule
  ruleTargetReturn := fun rule =>
    @constitute_projectK1uRuleCode theory.objectSignature rule
  acceptedRuleSourceReturn := fun rule =>
    @project_constituteK1uAcceptedRule theory.objectSignature rule
  acceptedRuleTargetReturn := fun rule =>
    @constitute_projectK1uAcceptedRule theory.objectSignature rule
  rawCodeSourceReturn := fun code =>
    @project_constituteK1uRawDerivationCode theory.objectSignature code
  rawCodeTargetReturn := fun code =>
    @constitute_projectK1uRawDerivationCode theory.objectSignature code
  derivationSourceReturn := k1uSourceDerivationRoundTrip
  derivationTargetReturn := k1uTargetDerivationRoundTrip
  arbitraryTargetReflection := fun _ => rfl
  forwardChecker := k1uForwardCheckerNaturality theory
  backwardChecker := k1uBackwardCheckerNaturality theory
  historyProduced := k1uConstitutedDerivationHistory
  sourceHistoryProduced := k1uSourceDerivationHistory
  sourceHistoryMapped := k1uMappedSourceDerivationHistory
  mappedHistoryRootExact := k1uMappedSourceDerivationHistory_rootExact
  mappedPremiseReferenceExact := mapK1uSourcePremiseReference_exact
  historyRootExact := k1uConstitutedDerivationHistory_rootExact
  historyRootReflects := k1uConstitutedDerivationHistory_rootReflects
  sourceCompositeExact := k1uSourceComposite_derivation
  targetCompositeExact := k1uTargetComposite_derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedConservativeTranslation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uReconstructionCoverage
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uReconstructionCoverage
/- AXIOM_AUDIT_END -/
