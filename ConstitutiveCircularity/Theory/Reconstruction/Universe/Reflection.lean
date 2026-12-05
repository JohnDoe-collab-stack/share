import ConstitutiveCircularity.Theory.Reconstruction.Universe.Encoding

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
def projectK1uAcceptedRule
    {signature : K1uObjectSignature}
    (rule : (k1uConstitutedRuleSystem signature).Rule) :
    (k1uRuleSystem signature.extension).Rule :=
  ⟨projectK1uRuleCode rule.1,
    by
      change k1uRuleWellFormed signature.extension
        (projectK1uRuleCode rule.1) = true
      exact (constitutedRuleWellFormed_project rule.1).symm.trans rule.2⟩

theorem projectK1uAcceptedRule_code
    {signature : K1uObjectSignature}
    (rule : (k1uConstitutedRuleSystem signature).Rule) :
    (k1uRuleSystem signature.extension).encodeRule
        (projectK1uAcceptedRule rule) =
      projectK1uRuleCode
        ((k1uConstitutedRuleSystem signature).encodeRule rule) :=
  rfl

/-- The sole backward morphism from the constituted target to its source. -/
def k1uReflectionMorphism (theory : K1uTheory) :
    TheoryMorphism (k1uConstitutedRuleSystem theory.objectSignature)
      theory.ruleSystem where
  mapJudgment := @projectK1uJudgment theory.objectSignature
  mapRule := @projectK1uAcceptedRule theory.objectSignature
  premisesExact rule :=
    @premises_projectK1uRuleCode theory.objectSignature
      ((k1uConstitutedRuleSystem theory.objectSignature).encodeRule rule)
  conclusionExact rule :=
    @conclusion_projectK1uRuleCode theory.objectSignature
      ((k1uConstitutedRuleSystem theory.objectSignature).encodeRule rule)

/-- Reflect any target derivation of an encoded source conclusion. -/
def reflectK1uConstitutedDerivation
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uConstitutedChecking.Derivation theory.objectSignature
      (constituteK1uJudgment judgment)) :
    K1uChecking.Derivation theory.signature judgment :=
  TheoryMorphism.transportDerivation
    (by
      change @projectK1uJudgment theory.objectSignature
          (@constituteK1uJudgment theory.objectSignature judgment) = judgment
      exact @project_constituteK1uJudgment theory.objectSignature judgment)
    ((k1uReflectionMorphism theory).mapDerivation derivation)

mutual
  /-- Executable projection of a raw target derivation code. -/
  def projectK1uRawDerivationCode
      {signature : K1uObjectSignature} :
      K1uConstitutedChecking.RawDerivationCode signature →
      K1uChecking.RawDerivationCode signature.extension
    | .apply rule children =>
        .apply (projectK1uRuleCode rule)
          (projectK1uRawDerivationCodeList children)

  /-- Ordered executable projection of raw derivation-code lists. -/
  def projectK1uRawDerivationCodeList
      {signature : K1uObjectSignature} :
      List (K1uConstitutedChecking.RawDerivationCode signature) →
        List (K1uChecking.RawDerivationCode signature.extension)
    | [] => []
    | head :: tail =>
        projectK1uRawDerivationCode head :: projectK1uRawDerivationCodeList tail
end

theorem projectK1uRawDerivationCodeList_map
    {signature : K1uObjectSignature}
    (codes : List (K1uConstitutedChecking.RawDerivationCode signature)) :
    projectK1uRawDerivationCodeList codes =
      codes.map projectK1uRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg (List.cons (projectK1uRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uReflectionMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK1uConstitutedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
