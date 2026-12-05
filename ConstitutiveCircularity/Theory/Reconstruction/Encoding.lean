import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Reconstruction.ReconstructibleTheory
import ConstitutiveCircularity.Theory.Reconstruction.ConstitutedChecking

/-!
# Canonical encoding into the constituted `K1p` target

Rules, judgments and derivations are transported by one calculated
`TheoryMorphism`.  Raw derivation codes receive a separate executable map for
checker naturality, but proof terms are translated only by `mapDerivation`.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Produce the constituted accepted rule corresponding to the received
source rule. -/
def constituteAcceptedRule
    {signature : K1pBindingSignature}
    (rule : (k1pRuleSystem signature).Rule) :
    (k1pConstitutedRuleSystem signature).Rule :=
  ⟨constituteRuleCode ((k1pRuleSystem signature).encodeRule rule), rfl⟩

theorem constituteAcceptedRule_code
    {signature : K1pBindingSignature}
    (rule : (k1pRuleSystem signature).Rule) :
    (k1pConstitutedRuleSystem signature).encodeRule
        (constituteAcceptedRule rule) =
      constituteRuleCode ((k1pRuleSystem signature).encodeRule rule) :=
  rfl

/-- The sole forward morphism from a reconstructible source to its constituted
target. -/
def k1pEncodingMorphism (theory : ReconstructibleTheory) :
    TheoryMorphism theory.ruleSystem
      (k1pConstitutedRuleSystem theory.signature) where
  mapJudgment := constituteJudgment
  mapRule := constituteAcceptedRule
  premisesExact rule := by
    exact (premises_constituteRuleCode
      ((k1pRuleSystem theory.signature).encodeRule rule)).symm
  conclusionExact rule := by
    exact (conclusion_constituteRuleCode
      ((k1pRuleSystem theory.signature).encodeRule rule)).symm

/-- Derivation translation is exactly the recursive action of the canonical
forward morphism. -/
def constituteDerivation
    {theory : ReconstructibleTheory}
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment judgment) :=
  (k1pEncodingMorphism theory).mapDerivation derivation

mutual
  /-- Executable translation of a raw source derivation code. -/
  def constituteRawDerivationCode
      {signature : K1pBindingSignature} :
      K1pChecking.RawDerivationCode signature →
        K1pConstitutedChecking.RawDerivationCode signature
    | .apply rule children =>
        .apply (constituteRuleCode rule)
          (constituteRawDerivationCodeList children)

  /-- Ordered executable translation of raw derivation-code lists. -/
  def constituteRawDerivationCodeList
      {signature : K1pBindingSignature} :
      List (K1pChecking.RawDerivationCode signature) →
        List (K1pConstitutedChecking.RawDerivationCode signature)
    | [] => []
    | head :: tail =>
        constituteRawDerivationCode head ::
          constituteRawDerivationCodeList tail
end

theorem constituteRawDerivationCodeList_map
    {signature : K1pBindingSignature}
    (codes : List (K1pChecking.RawDerivationCode signature)) :
    constituteRawDerivationCodeList codes =
      codes.map constituteRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg (List.cons (constituteRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pEncodingMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
