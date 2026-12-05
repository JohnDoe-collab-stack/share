import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.BaseSatisfactionCompatibility

/-! # Sound quotient model assembled from base transport and new certificates -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

namespace K1qSourceModel

/-- Exhaustive rule correction.  The `some` branch transports the received
base model; the `none` branch dispatches to the rule-specific semantic
operation while supplying the exact decoded quotient authority. -/
def ruleCodeSound
    {theory : K1qTheory}
    (model : K1qSourceModel.{v} theory)
    (code : K1qRuleCode theory.signature) :
    K1qRuleSatisfaction model.interpretation code :=
  match exact : eraseK1qBaseRuleCode theory.signature code with
  | some baseCode =>
      k1qTransportBaseRuleSound model.interpretation code baseCode exact
  | none => model.newRules.ruleCodeSound code exact

def toCheckedRuleModel
    {theory : K1qTheory}
    (model : K1qSourceModel.{v} theory) :
    CheckedRuleModel.{v} theory.ruleSystem where
  Satisfaction := K1qJudgmentSatisfaction model.interpretation
  ruleSound := fun rule => model.ruleCodeSound rule.1

end K1qSourceModel

def k1qDerivationSatisfaction
    {theory : K1qTheory}
    (model : K1qSourceModel.{v} theory)
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    K1qJudgmentSatisfaction model.interpretation judgment :=
  checkedDerivationSatisfaction model.toCheckedRuleModel derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSourceModel.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSourceModel.toCheckedRuleModel
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qDerivationSatisfaction
/- AXIOM_AUDIT_END -/
