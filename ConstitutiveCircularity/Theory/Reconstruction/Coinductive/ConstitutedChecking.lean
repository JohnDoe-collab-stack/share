import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ConstitutedRuleCode

/-! # Executable checking of constituted `K1Infinity` rules -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The unique checked-rule authority of the constituted target. -/
def k1InfinityConstitutedRuleSystem (signature : K1InfinityObjectSignature) :
    CheckedRuleSystem (K1InfinityConstitutedJudgment signature) where
  judgmentEquality := k1InfinityConstitutedJudgmentEquality
  RawRuleCode := K1InfinityConstitutedRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := k1InfinityConstitutedPremises
  rawConclusion := k1InfinityConstitutedConclusion

namespace K1InfinityConstitutedChecking

variable (signature : K1InfinityObjectSignature)

abbrev Rule : Type := (k1InfinityConstitutedRuleSystem signature).Rule

abbrev Derivation
    (judgment : K1InfinityConstitutedJudgment signature) : Type :=
  (k1InfinityConstitutedRuleSystem signature).Derivation judgment

abbrev DerivationList
    (judgments : List (K1InfinityConstitutedJudgment signature)) : Type :=
  (k1InfinityConstitutedRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1InfinityConstitutedRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1InfinityConstitutedRuleSystem signature).CheckedDerivation

def acceptedRule (code : K1InfinityConstitutedRuleCode signature) :
    Rule signature :=
  ⟨code, rfl⟩

theorem checkRule_exact (code : K1InfinityConstitutedRuleCode signature) :
    (k1InfinityConstitutedRuleSystem signature).checkRule code =
      some (acceptedRule signature code) :=
  rfl

def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1InfinityConstitutedRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1InfinityConstitutedJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1InfinityConstitutedRuleSystem signature).encodeDerivationCode
          derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1InfinityConstitutedRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1InfinityConstitutedRuleSystem signature).encodeDerivationCode
        checked.derivation = code :=
  (k1InfinityConstitutedRuleSystem signature).checkDerivation_some_encode
    code checked accepted

end K1InfinityConstitutedChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
