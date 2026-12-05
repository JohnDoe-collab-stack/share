import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.BaseSatisfactionCompatibility

/-! # Sound universe model assembled from base transport and new certificates -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe uCode uElement v

namespace K1uSourceModel

/-- Exhaustive rule correction.  The inherited branch transports the retained
base model; the universe branch consumes the accepted boundedness proof and
dispatches the exact stage, code and decoding authorities stored in the
received interpretation. -/
def ruleCodeSound
    {theory : K1uTheory}
    (model : K1uSourceModel.{uCode, uElement, v} theory)
    (rule : (k1uRuleSystem theory.signature).Rule) :
    K1uRuleSatisfaction model.interpretation rule.1 :=
  match exact : eraseK1uBaseRuleCode theory.signature rule.1 with
  | some baseCode =>
      k1uTransportBaseRuleSound model.interpretation rule.1 baseCode exact
  | none => model.newRules.ruleCodeSound rule exact

def toCheckedRuleModel
    {theory : K1uTheory}
    (model : K1uSourceModel.{uCode, uElement, v} theory) :
    CheckedRuleModel.{v} theory.ruleSystem where
  Satisfaction := K1uJudgmentSatisfaction model.interpretation
  ruleSound := fun rule => model.ruleCodeSound rule

end K1uSourceModel

def k1uDerivationSatisfaction
    {theory : K1uTheory}
    (model : K1uSourceModel.{uCode, uElement, v} theory)
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    K1uJudgmentSatisfaction model.interpretation judgment :=
  checkedDerivationSatisfaction model.toCheckedRuleModel derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSourceModel.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSourceModel.toCheckedRuleModel
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uDerivationSatisfaction
/- AXIOM_AUDIT_END -/
