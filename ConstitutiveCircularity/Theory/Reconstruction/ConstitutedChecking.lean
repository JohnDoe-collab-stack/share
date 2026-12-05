import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.ConstitutedRuleCode

/-!
# Executable checking of constituted `K1p` rules

The target checker is calculated from the closed constituted rule enumeration.
It stores no independent acceptance predicate or source checker.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The unique checked-rule authority of the constituted `K1p` target. -/
def k1pConstitutedRuleSystem (signature : K1pBindingSignature) :
    CheckedRuleSystem (K1pConstitutedJudgment signature) where
  judgmentEquality := constitutedJudgmentEquality
  RawRuleCode := K1pConstitutedRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := constitutedPremises
  rawConclusion := constitutedConclusion

namespace K1pConstitutedChecking

variable (signature : K1pBindingSignature)

abbrev Rule : Type := (k1pConstitutedRuleSystem signature).Rule

abbrev Derivation (judgment : K1pConstitutedJudgment signature) : Type :=
  (k1pConstitutedRuleSystem signature).Derivation judgment

abbrev DerivationList
    (judgments : List (K1pConstitutedJudgment signature)) : Type :=
  (k1pConstitutedRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1pConstitutedRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1pConstitutedRuleSystem signature).CheckedDerivation

/-- Every target rule code is accepted because the inductive enumeration is
closed and exhaustive. -/
def acceptedRule (code : K1pConstitutedRuleCode signature) : Rule signature :=
  ⟨code, rfl⟩

theorem checkRule_exact (code : K1pConstitutedRuleCode signature) :
    (k1pConstitutedRuleSystem signature).checkRule code =
      some (acceptedRule signature code) :=
  rfl

/-- Executable target checking through the common core checker. -/
def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1pConstitutedRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1pConstitutedJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1pConstitutedRuleSystem signature).encodeDerivationCode
          derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1pConstitutedRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1pConstitutedRuleSystem signature).encodeDerivationCode
        checked.derivation = code :=
  (k1pConstitutedRuleSystem signature).checkDerivation_some_encode
    code checked accepted

end K1pConstitutedChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pConstitutedRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
