import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Theory
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ConstitutedChecking

/-!
# Canonical encoding into the constituted `K1p` target

Rules, judgments and derivations are transported by one calculated
`TheoryMorphism`.  Raw derivation codes receive a separate executable map for
checker naturality, but proof terms are translated only by `mapDerivation`.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Target-grammar index calculated from one canonical-universe theory. -/
abbrev K1uTheory.objectSignature (theory : K1uTheory) : K1uObjectSignature :=
  ⟨theory.base, theory.signature⟩

/-- Produce the constituted accepted rule corresponding to the received
source rule. -/
def constituteK1uAcceptedRule
    {signature : K1uObjectSignature}
    (rule : (k1uRuleSystem signature.extension).Rule) :
    (k1uConstitutedRuleSystem signature).Rule :=
  ⟨constituteK1uRuleCode rule.1,
    by
      change k1uConstitutedRuleWellFormed signature
        (constituteK1uRuleCode rule.1) = true
      exact (constitutedRuleWellFormed_constitute rule.1).trans rule.2⟩

theorem constituteK1uAcceptedRule_code
    {signature : K1uObjectSignature}
    (rule : (k1uRuleSystem signature.extension).Rule) :
    (k1uConstitutedRuleSystem signature).encodeRule
        (constituteK1uAcceptedRule rule) =
      constituteK1uRuleCode
        ((k1uRuleSystem signature.extension).encodeRule rule) :=
  rfl

/-- The sole forward morphism from a reconstructible source to its constituted
target. -/
def k1uEncodingMorphism (theory : K1uTheory) :
    TheoryMorphism theory.ruleSystem
      (k1uConstitutedRuleSystem theory.objectSignature) where
  mapJudgment := @constituteK1uJudgment theory.objectSignature
  mapRule := @constituteK1uAcceptedRule theory.objectSignature
  premisesExact rule := by
    exact (@premises_constituteK1uRuleCode theory.objectSignature
      ((k1uRuleSystem theory.signature).encodeRule rule)).symm
  conclusionExact rule := by
    exact (@conclusion_constituteK1uRuleCode theory.objectSignature
      ((k1uRuleSystem theory.signature).encodeRule rule)).symm

/-- Derivation translation is exactly the recursive action of the canonical
forward morphism. -/
def constituteK1uDerivation
    {theory : K1uTheory}
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    K1uConstitutedChecking.Derivation theory.objectSignature
      (constituteK1uJudgment judgment) :=
  (k1uEncodingMorphism theory).mapDerivation derivation

mutual
  /-- Executable translation of a raw source derivation code. -/
  def constituteK1uRawDerivationCode
      {signature : K1uObjectSignature} :
      K1uChecking.RawDerivationCode signature.extension →
        K1uConstitutedChecking.RawDerivationCode signature
    | .apply rule children =>
        .apply (constituteK1uRuleCode rule)
          (constituteK1uRawDerivationCodeList children)

  /-- Ordered executable translation of raw derivation-code lists. -/
  def constituteK1uRawDerivationCodeList
      {signature : K1uObjectSignature} :
      List (K1uChecking.RawDerivationCode signature.extension) →
        List (K1uConstitutedChecking.RawDerivationCode signature)
    | [] => []
    | head :: tail =>
        constituteK1uRawDerivationCode head ::
          constituteK1uRawDerivationCodeList tail
end

theorem constituteK1uRawDerivationCodeList_map
    {signature : K1uObjectSignature}
    (codes : List (K1uChecking.RawDerivationCode signature.extension)) :
    constituteK1uRawDerivationCodeList codes =
      codes.map constituteK1uRawDerivationCode := by
  induction codes with
  | nil => rfl
  | cons head tail ih =>
      exact congrArg (List.cons (constituteK1uRawDerivationCode head)) ih

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uAcceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uTheory.objectSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uAcceptedRule_code
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uEncodingMorphism
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uRawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uRawDerivationCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uRawDerivationCodeList_map
/- AXIOM_AUDIT_END -/
