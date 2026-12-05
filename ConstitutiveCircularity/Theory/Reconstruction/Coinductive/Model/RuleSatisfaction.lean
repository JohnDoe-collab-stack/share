import ConstitutiveCircularity.Theory.Model.CheckedRuleModel
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.Interpretation

/-!
# Rule satisfaction and `K1Infinity` models

Rule satisfaction consumes the ordered witnesses of the calculated premises
and produces the witness of the calculated conclusion.  Source and target
models fix their satisfaction families to the interpretation of exact
formations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

def K1InfinityRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (code : K1InfinityRuleCode theory.signature) : Type v :=
  CheckedSatisfactionList
      (K1InfinitySourceJudgmentSatisfaction interpretation)
      (K1InfinityRuleCode.premises code) →
    K1InfinitySourceJudgmentSatisfaction interpretation
      (K1InfinityRuleCode.conclusion code)

def K1InfinityTargetRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (code : K1InfinityConstitutedRuleCode theory.objectSignature) : Type v :=
  CheckedSatisfactionList
      (K1InfinityTargetJudgmentSatisfaction interpretation)
      (k1InfinityConstitutedPremises code) →
    K1InfinityTargetJudgmentSatisfaction interpretation
      (k1InfinityConstitutedConclusion code)

/-- Transport a source-rule correction along exact equality of its closed
rule code. -/
def transportK1InfinityRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {left right : K1InfinityRuleCode theory.signature}
    (exact : left = right) :
    K1InfinityRuleSatisfaction interpretation left →
      K1InfinityRuleSatisfaction interpretation right :=
  exact ▸ id

/-- Transport a target-rule correction along exact equality of its closed
constituted rule code. -/
def transportK1InfinityTargetRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {left right : K1InfinityConstitutedRuleCode theory.objectSignature}
    (exact : left = right) :
    K1InfinityTargetRuleSatisfaction interpretation left →
      K1InfinityTargetRuleSatisfaction interpretation right :=
  exact ▸ id

theorem transportK1InfinityRuleSatisfaction_apply
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {left right : K1InfinityRuleCode theory.signature}
    (exact : left = right)
    (sound : K1InfinityRuleSatisfaction interpretation left)
    (premises : CheckedSatisfactionList
      (K1InfinitySourceJudgmentSatisfaction interpretation) right.premises) :
    transportK1InfinityRuleSatisfaction interpretation exact sound premises =
      transportCheckedSatisfaction
        (congrArg K1InfinityRuleCode.conclusion exact)
        (sound
          (CheckedSatisfactionList.transport
            (congrArg K1InfinityRuleCode.premises exact).symm premises)) := by
  cases exact
  rfl

theorem transportK1InfinityTargetRuleSatisfaction_apply
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {left right : K1InfinityConstitutedRuleCode theory.objectSignature}
    (exact : left = right)
    (sound : K1InfinityTargetRuleSatisfaction interpretation left)
    (premises : CheckedSatisfactionList
      (K1InfinityTargetJudgmentSatisfaction interpretation)
      (k1InfinityConstitutedPremises right)) :
    transportK1InfinityTargetRuleSatisfaction interpretation exact sound premises =
      transportCheckedSatisfaction
        (congrArg k1InfinityConstitutedConclusion exact)
        (sound
          (CheckedSatisfactionList.transport
            (congrArg k1InfinityConstitutedPremises exact).symm premises)) := by
  cases exact
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.transportK1InfinityRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.transportK1InfinityTargetRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.transportK1InfinityRuleSatisfaction_apply
#print axioms ConstitutiveSearch.TheoryReconstruction.transportK1InfinityTargetRuleSatisfaction_apply
/- AXIOM_AUDIT_END -/
