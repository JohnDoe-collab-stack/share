import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Encoding

/-! # Projection and reflection of constituted `K1Infinity` derivations -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

def projectK1InfinityAcceptedRule
    {signature : K1InfinityObjectSignature}
    (rule : (k1InfinityConstitutedRuleSystem signature).Rule) :
    (k1InfinityRuleSystem signature.extension).Rule :=
  ⟨projectK1InfinityConstitutedRuleCode
    ((k1InfinityConstitutedRuleSystem signature).encodeRule rule), rfl⟩

theorem projectK1InfinityAcceptedRule_code
    {signature : K1InfinityObjectSignature}
    (rule : (k1InfinityConstitutedRuleSystem signature).Rule) :
    (k1InfinityRuleSystem signature.extension).encodeRule
        (projectK1InfinityAcceptedRule rule) =
      projectK1InfinityConstitutedRuleCode
        ((k1InfinityConstitutedRuleSystem signature).encodeRule rule) :=
  rfl

def k1InfinityReflectionMorphism (theory : K1InfinityTheory) :
    TheoryMorphism (k1InfinityConstitutedRuleSystem theory.objectSignature)
      theory.ruleSystem where
  mapJudgment := @projectK1InfinityJudgment theory.objectSignature
  mapRule := @projectK1InfinityAcceptedRule theory.objectSignature
  premisesExact rule :=
    @premises_projectK1InfinityConstitutedRuleCode theory.objectSignature
      ((k1InfinityConstitutedRuleSystem theory.objectSignature).encodeRule rule)
  conclusionExact rule :=
    @conclusion_projectK1InfinityConstitutedRuleCode theory.objectSignature
      ((k1InfinityConstitutedRuleSystem theory.objectSignature).encodeRule rule)

def reflectK1InfinityDerivation
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityConstitutedChecking.Derivation theory.objectSignature
      (constituteK1InfinityJudgment judgment)) :
    K1InfinityChecking.Derivation theory.signature judgment :=
  TheoryMorphism.transportDerivation
    (by
      change @projectK1InfinityJudgment theory.objectSignature
          (@constituteK1InfinityJudgment theory.objectSignature judgment) = judgment
      exact @project_constituteK1InfinityJudgment theory.objectSignature judgment)
    ((k1InfinityReflectionMorphism theory).mapDerivation derivation)

mutual
  def projectK1InfinityRawDerivationCode
      {signature : K1InfinityObjectSignature} :
      K1InfinityConstitutedChecking.RawDerivationCode signature →
        K1InfinityChecking.RawDerivationCode signature.extension
    | .apply rule children =>
        .apply (projectK1InfinityConstitutedRuleCode rule)
          (projectK1InfinityRawDerivationCodeList children)

  def projectK1InfinityRawDerivationCodeList
      {signature : K1InfinityObjectSignature} :
      List (K1InfinityConstitutedChecking.RawDerivationCode signature) →
        List (K1InfinityChecking.RawDerivationCode signature.extension)
    | [] => []
    | head :: tail =>
        projectK1InfinityRawDerivationCode head ::
          projectK1InfinityRawDerivationCodeList tail
end

theorem projectK1InfinityRawDerivationCodeList_map
    {signature : K1InfinityObjectSignature}
    (codes :
      List (K1InfinityConstitutedChecking.RawDerivationCode signature)) :
    projectK1InfinityRawDerivationCodeList codes =
      codes.map projectK1InfinityRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg
        (List.cons (projectK1InfinityRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityReflectionMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
