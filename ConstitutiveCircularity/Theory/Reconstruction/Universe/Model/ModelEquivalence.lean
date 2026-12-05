import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.ModelTransport
import ConstitutiveCircularity.Theory.Reconstruction.Universe.RoundTrip

/-! # Pointwise exact returns of universe source and target models -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe uCode uElement v

def k1uSourceModelSatisfactionReturn
    {theory : K1uTheory}
    (model : K1uSourceModel.{uCode, uElement, v} theory)
    (judgment : K1uJudgment theory.signature) :
    ExactTypeTransport
      ((reduceK1uModel (extendK1uModel model)).Satisfaction judgment)
      (model.toCheckedRuleModel.Satisfaction judgment) := by
  change ExactTypeTransport
    (model.toCheckedRuleModel.Satisfaction
      (@projectK1uJudgment theory.objectSignature
        (@constituteK1uJudgment theory.objectSignature judgment)))
    (model.toCheckedRuleModel.Satisfaction judgment)
  exact ExactTypeTransport.ofEquality
    (congrArg model.toCheckedRuleModel.Satisfaction
      (@project_constituteK1uJudgment theory.objectSignature judgment))

def k1uTargetSatisfactionReturn
    {theory : K1uTheory}
    (model : K1uTargetModel.{v} theory)
    (judgment : K1uConstitutedJudgment theory.objectSignature) :
    ExactTypeTransport
      ((CheckedRuleModel.reduct (k1uReflectionMorphism theory)
        (CheckedRuleModel.reduct (k1uEncodingMorphism theory) model)).Satisfaction
          judgment)
      (model.Satisfaction judgment) :=
  ExactTypeTransport.ofEquality
    (congrArg model.Satisfaction
      (constitute_projectK1uJudgment judgment))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uSourceModelSatisfactionReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTargetSatisfactionReturn
/- AXIOM_AUDIT_END -/
