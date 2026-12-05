import ConstitutiveCircularity.Theory.Reconstruction.Encoding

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
def projectAcceptedRule
    {signature : K1pBindingSignature}
    (rule : (k1pConstitutedRuleSystem signature).Rule) :
    (k1pRuleSystem signature).Rule :=
  ⟨projectRuleCode
    ((k1pConstitutedRuleSystem signature).encodeRule rule), rfl⟩

theorem projectAcceptedRule_code
    {signature : K1pBindingSignature}
    (rule : (k1pConstitutedRuleSystem signature).Rule) :
    (k1pRuleSystem signature).encodeRule (projectAcceptedRule rule) =
      projectRuleCode
        ((k1pConstitutedRuleSystem signature).encodeRule rule) :=
  rfl

/-- The sole backward morphism from the constituted target to its source. -/
def k1pReflectionMorphism (theory : ReconstructibleTheory) :
    TheoryMorphism (k1pConstitutedRuleSystem theory.signature)
      theory.ruleSystem where
  mapJudgment := projectJudgment
  mapRule := projectAcceptedRule
  premisesExact rule :=
    premises_projectRuleCode
      ((k1pConstitutedRuleSystem theory.signature).encodeRule rule)
  conclusionExact rule :=
    conclusion_projectRuleCode
      ((k1pConstitutedRuleSystem theory.signature).encodeRule rule)

/-- Reflect any target derivation of an encoded source conclusion. -/
def reflectDerivation
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment judgment)) :
    K1pChecking.Derivation theory.signature judgment :=
  TheoryMorphism.transportDerivation
    (project_constituteJudgment judgment)
    ((k1pReflectionMorphism theory).mapDerivation derivation)

mutual
  /-- Executable projection of a raw target derivation code. -/
  def projectRawDerivationCode
      {signature : K1pBindingSignature} :
      K1pConstitutedChecking.RawDerivationCode signature →
        K1pChecking.RawDerivationCode signature
    | .apply rule children =>
        .apply (projectRuleCode rule)
          (projectRawDerivationCodeList children)

  /-- Ordered executable projection of raw derivation-code lists. -/
  def projectRawDerivationCodeList
      {signature : K1pBindingSignature} :
      List (K1pConstitutedChecking.RawDerivationCode signature) →
        List (K1pChecking.RawDerivationCode signature)
    | [] => []
    | head :: tail =>
        projectRawDerivationCode head :: projectRawDerivationCodeList tail
end

theorem projectRawDerivationCodeList_map
    {signature : K1pBindingSignature}
    (codes : List (K1pConstitutedChecking.RawDerivationCode signature)) :
    projectRawDerivationCodeList codes =
      codes.map projectRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg (List.cons (projectRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.projectAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.projectAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pReflectionMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.projectRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
