import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.ModelTransport

/-!
# Pointwise returns of the `K1Infinity` model transports

The return laws are stated pointwise over every retained authority and every
rule code.  They do not appeal to proof irrelevance or function
extensionality.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

@[simp] theorem reduce_extendK1InfinityModel_interpretation
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    (reduceK1InfinityModel
      (extendK1InfinityModel model)).interpretation = model.interpretation :=
  rfl

@[simp] theorem extend_reduceK1InfinityModel_interpretation
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory) :
    (extendK1InfinityModel
      (reduceK1InfinityModel model)).interpretation = model.interpretation :=
  rfl

theorem reduce_extendK1InfinityModel_extendedBaseRules
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    (reduceK1InfinityModel
      (extendK1InfinityModel model)).extendedBaseRules =
        model.extendedBaseRules :=
  rfl

theorem reduce_extendK1InfinityModel_newRules
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    (reduceK1InfinityModel
      (extendK1InfinityModel model)).newRules = model.newRules :=
  rfl

theorem reduce_extendK1InfinityModel_baseCompatibility
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    (reduceK1InfinityModel
      (extendK1InfinityModel model)).baseCompatibility =
        model.baseCompatibility :=
  rfl

theorem reduce_extendK1InfinityModel_ruleCodeSound
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory)
    (code : K1InfinityRuleCode theory.signature) :
    (reduceK1InfinityModel
      (extendK1InfinityModel model)).ruleCodeSound code =
        model.ruleCodeSound code :=
  rfl

theorem extend_reduceK1InfinityModel_sourceRuleCodeSound
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory)
    (code : K1InfinityRuleCode theory.signature) :
    (extendK1InfinityModel
      (reduceK1InfinityModel model)).sourceRuleCodeSound code =
        model.sourceRuleCodeSound code :=
  rfl

theorem extend_reduceK1InfinityModel_ruleCodeSound
    {theory : K1InfinityTheory}
    (model : K1InfinityTargetModel.{v} theory)
    (code : K1InfinityConstitutedRuleCode theory.objectSignature) :
    (extendK1InfinityModel
      (reduceK1InfinityModel model)).ruleCodeSound code =
        model.ruleCodeSound code :=
  rfl

/-- The P12 model received in the environment is retained by the complete
source-target-source model transport. -/
theorem reduce_extendK1InfinityModel_receivedBaseModel
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    ((reduceK1InfinityModel
      (extendK1InfinityModel model)).interpretation.environment.baseModel) =
      model.interpretation.environment.baseModel :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.reduce_extendK1InfinityModel_interpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.extend_reduceK1InfinityModel_interpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.reduce_extendK1InfinityModel_extendedBaseRules
#print axioms ConstitutiveSearch.TheoryReconstruction.reduce_extendK1InfinityModel_newRules
#print axioms ConstitutiveSearch.TheoryReconstruction.reduce_extendK1InfinityModel_baseCompatibility
#print axioms ConstitutiveSearch.TheoryReconstruction.reduce_extendK1InfinityModel_ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.extend_reduceK1InfinityModel_sourceRuleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.extend_reduceK1InfinityModel_ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.reduce_extendK1InfinityModel_receivedBaseModel
/- AXIOM_AUDIT_END -/
