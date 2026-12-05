import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.RuleCode
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.SyntaxEncoding

/-!
# Executable checking for the reified `K1q` rules

The raw rule carrier is already the positive enumeration of all accepted
rules.  Consequently `ruleWellFormed` performs no second classification: every
inhabitant is accepted, and no constructor can inject an arbitrary premise
list or conclusion.  Premises and conclusion are calculated directly from the
same received code.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The unique checked rule authority calculated from a `K1q` signature. -/
def k1qRuleSystem {base : ReconstructibleTheory}
    (signature : K1qSignature base) :
    CheckedRuleSystem (K1qJudgment signature) where
  judgmentEquality := k1qJudgmentEquality
  RawRuleCode := K1qRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := K1qRuleCode.premises
  rawConclusion := K1qRuleCode.conclusion

namespace K1qChecking

variable {base : ReconstructibleTheory} (signature : K1qSignature base)

abbrev Rule : Type := (k1qRuleSystem signature).Rule

abbrev Derivation (judgment : K1qJudgment signature) : Type :=
  (k1qRuleSystem signature).Derivation judgment

abbrev DerivationList (judgments : List (K1qJudgment signature)) : Type :=
  (k1qRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1qRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1qRuleSystem signature).CheckedDerivation

/-- Every reified rule code is accepted because its inductive carrier is the
closed rule enumeration. -/
def acceptedRule (code : K1qRuleCode signature) : Rule signature :=
  ⟨code, rfl⟩

theorem checkRule_exact (code : K1qRuleCode signature) :
    (k1qRuleSystem signature).checkRule code =
      some (acceptedRule signature code) :=
  rfl

/-- Executable derivation checking calculated by the common core checker. -/
def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1qRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1qJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1qRuleSystem signature).encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1qRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1qRuleSystem signature).encodeDerivationCode checked.derivation = code :=
  (k1qRuleSystem signature).checkDerivation_some_encode code checked accepted

end K1qChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
