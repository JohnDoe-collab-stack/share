import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ConstitutedChecking

/-! # Canonical encoding into the constituted `K1Infinity` target -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Exact object-signature package calculated from the received coinductive
theory. -/
abbrev K1InfinityTheory.objectSignature
    (theory : K1InfinityTheory) : K1InfinityObjectSignature :=
  { base := theory.base, extension := theory.signature }

def constituteK1InfinityAcceptedRule
    {signature : K1InfinityObjectSignature}
    (rule : (k1InfinityRuleSystem signature.extension).Rule) :
    (k1InfinityConstitutedRuleSystem signature).Rule :=
  ⟨constituteK1InfinityRuleCode
    ((k1InfinityRuleSystem signature.extension).encodeRule rule), rfl⟩

theorem constituteK1InfinityAcceptedRule_code
    {signature : K1InfinityObjectSignature}
    (rule : (k1InfinityRuleSystem signature.extension).Rule) :
    (k1InfinityConstitutedRuleSystem signature).encodeRule
        (constituteK1InfinityAcceptedRule rule) =
      constituteK1InfinityRuleCode
        ((k1InfinityRuleSystem signature.extension).encodeRule rule) :=
  rfl

/-- The sole forward morphism from the extended source to its constituted
target. -/
def k1InfinityEncodingMorphism (theory : K1InfinityTheory) :
    TheoryMorphism theory.ruleSystem
      (k1InfinityConstitutedRuleSystem theory.objectSignature) where
  mapJudgment := @constituteK1InfinityJudgment theory.objectSignature
  mapRule := @constituteK1InfinityAcceptedRule theory.objectSignature
  premisesExact rule := by
    exact (@premises_constituteK1InfinityRuleCode theory.objectSignature
      ((k1InfinityRuleSystem theory.signature).encodeRule rule)).symm
  conclusionExact rule := by
    exact (@conclusion_constituteK1InfinityRuleCode theory.objectSignature
      ((k1InfinityRuleSystem theory.signature).encodeRule rule)).symm

def constituteK1InfinityDerivation
    {theory : K1InfinityTheory}
    {judgment : K1InfinityJudgment theory.signature}
    (derivation : K1InfinityChecking.Derivation theory.signature judgment) :
    K1InfinityConstitutedChecking.Derivation theory.objectSignature
      (constituteK1InfinityJudgment judgment) :=
  (k1InfinityEncodingMorphism theory).mapDerivation derivation

mutual
  def constituteK1InfinityRawDerivationCode
      {signature : K1InfinityObjectSignature} :
      K1InfinityChecking.RawDerivationCode signature.extension →
        K1InfinityConstitutedChecking.RawDerivationCode signature
    | .apply rule children =>
        .apply (constituteK1InfinityRuleCode rule)
          (constituteK1InfinityRawDerivationCodeList children)

  def constituteK1InfinityRawDerivationCodeList
      {signature : K1InfinityObjectSignature} :
      List (K1InfinityChecking.RawDerivationCode signature.extension) →
        List (K1InfinityConstitutedChecking.RawDerivationCode signature)
    | [] => []
    | head :: tail =>
        constituteK1InfinityRawDerivationCode head ::
          constituteK1InfinityRawDerivationCodeList tail
end

theorem constituteK1InfinityRawDerivationCodeList_map
    {signature : K1InfinityObjectSignature}
    (codes : List (K1InfinityChecking.RawDerivationCode signature.extension)) :
    constituteK1InfinityRawDerivationCodeList codes =
      codes.map constituteK1InfinityRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg
        (List.cons (constituteK1InfinityRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTheory.objectSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityEncodingMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
