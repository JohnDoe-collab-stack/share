import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ConstitutedRuleCode

/-!
# Executable checking of constituted `K1p` rules

The target checker is calculated from the closed constituted rule enumeration.
It stores no independent acceptance predicate or source checker.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The unique checked-rule authority of the constituted `K1p` target. -/
def k1qConstitutedRuleSystem (signature : K1qObjectSignature) :
    CheckedRuleSystem (K1qConstitutedJudgment signature) where
  judgmentEquality := k1qConstitutedJudgmentEquality
  RawRuleCode := K1qConstitutedRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := k1qConstitutedPremises
  rawConclusion := k1qConstitutedConclusion

namespace K1qConstitutedChecking

variable (signature : K1qObjectSignature)

abbrev Rule : Type := (k1qConstitutedRuleSystem signature).Rule

abbrev Derivation (judgment : K1qConstitutedJudgment signature) : Type :=
  (k1qConstitutedRuleSystem signature).Derivation judgment

abbrev DerivationList
    (judgments : List (K1qConstitutedJudgment signature)) : Type :=
  (k1qConstitutedRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1qConstitutedRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1qConstitutedRuleSystem signature).CheckedDerivation

/-- Every target rule code is accepted because the inductive enumeration is
closed and exhaustive. -/
def acceptedRule (code : K1qConstitutedRuleCode signature) : Rule signature :=
  ⟨code, rfl⟩

theorem checkRule_exact (code : K1qConstitutedRuleCode signature) :
    (k1qConstitutedRuleSystem signature).checkRule code =
      some (acceptedRule signature code) :=
  rfl

/-- Executable target checking through the common core checker. -/
def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1qConstitutedRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1qConstitutedJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1qConstitutedRuleSystem signature).encodeDerivationCode
          derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1qConstitutedRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1qConstitutedRuleSystem signature).encodeDerivationCode
        checked.derivation = code :=
  (k1qConstitutedRuleSystem signature).checkDerivation_some_encode
    code checked accepted

end K1qConstitutedChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
