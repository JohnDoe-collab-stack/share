import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Encoding

/-!
# Canonical projection and reflection of constituted `K1p` derivations

Every target rule projects to the unique source rule calculated from its
constituted objects.  Reflection accepts an arbitrary target derivation of an
encoded conclusion; it does not require evidence that the derivation was
previously produced by the forward map.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Project a constituted accepted rule to the source accepted rule calculated
from its exact code. -/
def projectK1qAcceptedRule
    {signature : K1qObjectSignature}
    (rule : (k1qConstitutedRuleSystem signature).Rule) :
    (k1qRuleSystem signature.extension).Rule :=
  ⟨projectK1qRuleCode
    ((k1qConstitutedRuleSystem signature).encodeRule rule), rfl⟩

theorem projectK1qAcceptedRule_code
    {signature : K1qObjectSignature}
    (rule : (k1qConstitutedRuleSystem signature).Rule) :
    (k1qRuleSystem signature.extension).encodeRule
        (projectK1qAcceptedRule rule) =
      projectK1qRuleCode
        ((k1qConstitutedRuleSystem signature).encodeRule rule) :=
  rfl

/-- The sole backward morphism from the constituted target to its source. -/
def k1qReflectionMorphism (theory : K1qTheory) :
    TheoryMorphism (k1qConstitutedRuleSystem theory.objectSignature)
      theory.ruleSystem where
  mapJudgment := @projectK1qJudgment theory.objectSignature
  mapRule := @projectK1qAcceptedRule theory.objectSignature
  premisesExact rule :=
    @premises_projectK1qRuleCode theory.objectSignature
      ((k1qConstitutedRuleSystem theory.objectSignature).encodeRule rule)
  conclusionExact rule :=
    @conclusion_projectK1qRuleCode theory.objectSignature
      ((k1qConstitutedRuleSystem theory.objectSignature).encodeRule rule)

/-- Reflect any target derivation of an encoded source conclusion. -/
def reflectK1qConstitutedDerivation
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qConstitutedChecking.Derivation theory.objectSignature
      (constituteK1qJudgment judgment)) :
    K1qChecking.Derivation theory.signature judgment :=
  TheoryMorphism.transportDerivation
    (by
      change @projectK1qJudgment theory.objectSignature
          (@constituteK1qJudgment theory.objectSignature judgment) = judgment
      exact @project_constituteK1qJudgment theory.objectSignature judgment)
    ((k1qReflectionMorphism theory).mapDerivation derivation)

mutual
  /-- Executable projection of a raw target derivation code. -/
  def projectK1qRawDerivationCode
      {signature : K1qObjectSignature} :
      K1qConstitutedChecking.RawDerivationCode signature →
      K1qChecking.RawDerivationCode signature.extension
    | .apply rule children =>
        .apply (projectK1qRuleCode rule)
          (projectK1qRawDerivationCodeList children)

  /-- Ordered executable projection of raw derivation-code lists. -/
  def projectK1qRawDerivationCodeList
      {signature : K1qObjectSignature} :
      List (K1qConstitutedChecking.RawDerivationCode signature) →
        List (K1qChecking.RawDerivationCode signature.extension)
    | [] => []
    | head :: tail =>
        projectK1qRawDerivationCode head :: projectK1qRawDerivationCodeList tail
end

theorem projectK1qRawDerivationCodeList_map
    {signature : K1qObjectSignature}
    (codes : List (K1qConstitutedChecking.RawDerivationCode signature)) :
    projectK1qRawDerivationCodeList codes =
      codes.map projectK1qRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg (List.cons (projectK1qRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qReflectionMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK1qConstitutedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
