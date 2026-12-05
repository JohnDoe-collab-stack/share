import ConstitutiveCircularity.Theory.Core.DerivationCode
import ConstitutiveCircularity.Theory.Reconstruction.RuleCode
import ConstitutiveCircularity.Theory.Reconstruction.SyntaxEncoding

/-!
# Executable checking for the reified `K1p` rules

The raw rule carrier is already the positive enumeration of all accepted
rules.  Consequently `ruleWellFormed` performs no second classification: every
inhabitant is accepted, and no constructor can inject an arbitrary premise
list or conclusion.  Premises and conclusion are calculated directly from the
same received code.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The unique checked rule authority calculated from a `K1p` signature. -/
def k1pRuleSystem (signature : K1pBindingSignature) :
    CheckedRuleSystem (K1pJudgment signature) where
  judgmentEquality := k1pJudgmentEquality
  RawRuleCode := K1pRuleCode signature
  ruleWellFormed := fun _ => true
  rawPremises := K1pRuleCode.premises
  rawConclusion := K1pRuleCode.conclusion

namespace K1pChecking

variable (signature : K1pBindingSignature)

abbrev Rule : Type := (k1pRuleSystem signature).Rule

abbrev Derivation (judgment : K1pJudgment signature) : Type :=
  (k1pRuleSystem signature).Derivation judgment

abbrev DerivationList (judgments : List (K1pJudgment signature)) : Type :=
  (k1pRuleSystem signature).DerivationList judgments

abbrev RawDerivationCode : Type :=
  (k1pRuleSystem signature).RawDerivationCode

abbrev CheckedDerivation : Type :=
  (k1pRuleSystem signature).CheckedDerivation

/-- Every reified rule code is accepted because its inductive carrier is the
closed rule enumeration. -/
def acceptedRule (code : K1pRuleCode signature) : Rule signature :=
  ⟨code, rfl⟩

theorem checkRule_exact (code : K1pRuleCode signature) :
    (k1pRuleSystem signature).checkRule code =
      some (acceptedRule signature code) :=
  rfl

/-- Executable derivation checking calculated by the common core checker. -/
def checkDerivation (code : RawDerivationCode signature) :
    Option (CheckedDerivation signature) :=
  (k1pRuleSystem signature).checkDerivation code

theorem checkDerivation_encode
    {judgment : K1pJudgment signature}
    (derivation : Derivation signature judgment) :
    checkDerivation signature
        ((k1pRuleSystem signature).encodeDerivationCode derivation) =
      some ⟨judgment, derivation⟩ :=
  (k1pRuleSystem signature).checkDerivation_encode derivation

theorem acceptedDerivation_returns_receivedCode
    (code : RawDerivationCode signature)
    (checked : CheckedDerivation signature)
    (accepted : checkDerivation signature code = some checked) :
    (k1pRuleSystem signature).encodeDerivationCode checked.derivation = code :=
  (k1pRuleSystem signature).checkDerivation_some_encode code checked accepted

end K1pChecking
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pRuleSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.Rule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.Derivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.DerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.RawDerivationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.CheckedDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.acceptedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.checkRule_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.checkDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.checkDerivation_encode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pChecking.acceptedDerivation_returns_receivedCode
/- AXIOM_AUDIT_END -/
