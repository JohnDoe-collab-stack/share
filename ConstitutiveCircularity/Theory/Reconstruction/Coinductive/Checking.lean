import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.RuleCode
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.SyntaxEncoding

/-!
# Executable checking for the reified `K₁∞` rules

The raw rule carrier is the closed enumeration of the 60 inherited rules and
the seven coinductive rules.  Premises and conclusion are calculated from the
received code; no rule stores either of them freely.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The checked rule authority calculated from a `K₁∞` signature. -/
def k1InfinityRuleSystem
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    CheckedRuleSystem (K1InfinityJudgment signature) where
  judgmentEquality := k1InfinityJudgmentEquality
  RawRuleCode := K1InfinityRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := K1InfinityRuleCode.premises
  rawConclusion := K1InfinityRuleCode.conclusion

namespace K1InfinityChecking

variable {base : ReconstructibleTheory} (signature : K1InfinitySignature base)

abbrev Rule : Type := (k1InfinityRuleSystem signature).Rule

abbrev Derivation (judgment : K1InfinityJudgment signature) : Type :=
  (k1InfinityRuleSystem signature).Derivation judgment

abbrev DerivationList (judgments : List (K1InfinityJudgment signature)) : Type :=
  (k1InfinityRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1InfinityRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1InfinityRuleSystem signature).CheckedDerivation

/-- Every reified rule code is accepted because its carrier is closed. -/
def acceptedRule (code : K1InfinityRuleCode signature) : Rule signature :=
  ⟨code, rfl⟩

theorem checkRule_exact (code : K1InfinityRuleCode signature) :
    (k1InfinityRuleSystem signature).checkRule code =
      some (acceptedRule signature code) :=
  rfl

/-- Executable derivation checking calculated by the common core checker. -/
def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1InfinityRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1InfinityJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1InfinityRuleSystem signature).encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1InfinityRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1InfinityRuleSystem signature).encodeDerivationCode checked.derivation = code :=
  (k1InfinityRuleSystem signature).checkDerivation_some_encode code checked accepted

end K1InfinityChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
