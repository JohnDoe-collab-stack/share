import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Theory
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ConstitutedChecking

/-!
# Canonical encoding into the constituted `K1p` target

Rules, judgments and derivations are transported by one calculated
`TheoryMorphism`.  Raw derivation codes receive a separate executable map for
checker naturality, but proof terms are translated only by `mapDerivation`.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Target-grammar index calculated from one quotient theory. -/
abbrev K1qTheory.objectSignature (theory : K1qTheory) : K1qObjectSignature :=
  ⟨theory.base, theory.signature⟩

/-- Produce the constituted accepted rule corresponding to the received
source rule. -/
def constituteK1qAcceptedRule
    {signature : K1qObjectSignature}
    (rule : (k1qRuleSystem signature.extension).Rule) :
    (k1qConstitutedRuleSystem signature).Rule :=
  ⟨constituteK1qRuleCode
      ((k1qRuleSystem signature.extension).encodeRule rule), rfl⟩

theorem constituteK1qAcceptedRule_code
    {signature : K1qObjectSignature}
    (rule : (k1qRuleSystem signature.extension).Rule) :
    (k1qConstitutedRuleSystem signature).encodeRule
        (constituteK1qAcceptedRule rule) =
      constituteK1qRuleCode
        ((k1qRuleSystem signature.extension).encodeRule rule) :=
  rfl

/-- The sole forward morphism from a reconstructible source to its constituted
target. -/
def k1qEncodingMorphism (theory : K1qTheory) :
    TheoryMorphism theory.ruleSystem
      (k1qConstitutedRuleSystem theory.objectSignature) where
  mapJudgment := @constituteK1qJudgment theory.objectSignature
  mapRule := @constituteK1qAcceptedRule theory.objectSignature
  premisesExact rule := by
    exact (@premises_constituteK1qRuleCode theory.objectSignature
      ((k1qRuleSystem theory.signature).encodeRule rule)).symm
  conclusionExact rule := by
    exact (@conclusion_constituteK1qRuleCode theory.objectSignature
      ((k1qRuleSystem theory.signature).encodeRule rule)).symm

/-- Derivation translation is exactly the recursive action of the canonical
forward morphism. -/
def constituteK1qDerivation
    {theory : K1qTheory}
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    K1qConstitutedChecking.Derivation theory.objectSignature
      (constituteK1qJudgment judgment) :=
  (k1qEncodingMorphism theory).mapDerivation derivation

mutual
  /-- Executable translation of a raw source derivation code. -/
  def constituteK1qRawDerivationCode
      {signature : K1qObjectSignature} :
      K1qChecking.RawDerivationCode signature.extension →
        K1qConstitutedChecking.RawDerivationCode signature
    | .apply rule children =>
        .apply (constituteK1qRuleCode rule)
          (constituteK1qRawDerivationCodeList children)

  /-- Ordered executable translation of raw derivation-code lists. -/
  def constituteK1qRawDerivationCodeList
      {signature : K1qObjectSignature} :
      List (K1qChecking.RawDerivationCode signature.extension) →
        List (K1qConstitutedChecking.RawDerivationCode signature)
    | [] => []
    | head :: tail =>
        constituteK1qRawDerivationCode head ::
          constituteK1qRawDerivationCodeList tail
end

theorem constituteK1qRawDerivationCodeList_map
    {signature : K1qObjectSignature}
    (codes : List (K1qChecking.RawDerivationCode signature.extension)) :
    constituteK1qRawDerivationCodeList codes =
      codes.map constituteK1qRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg (List.cons (constituteK1qRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qTheory.objectSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qEncodingMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
