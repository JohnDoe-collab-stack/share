import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.ModelTransport
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.RoundTrip

/-! # Pointwise exact returns of quotient source and target models -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

def k1qSourceModelSatisfactionReturn
    {theory : K1qTheory}
    (model : K1qSourceModel.{v} theory)
    (judgment : K1qJudgment theory.signature) :
    ExactTypeTransport
      ((reduceK1qModel (extendK1qModel model)).Satisfaction judgment)
      (model.toCheckedRuleModel.Satisfaction judgment) := by
  change ExactTypeTransport
    (model.toCheckedRuleModel.Satisfaction
      (@projectK1qJudgment theory.objectSignature
        (@constituteK1qJudgment theory.objectSignature judgment)))
    (model.toCheckedRuleModel.Satisfaction judgment)
  exact ExactTypeTransport.ofEquality
    (congrArg model.toCheckedRuleModel.Satisfaction
      (@project_constituteK1qJudgment theory.objectSignature judgment))

/-- The actual target return is independent of any source semantic authority:
it is the exact object round trip of the target model's own satisfaction. -/
def k1qTargetSatisfactionReturn
    {theory : K1qTheory}
    (model : K1qTargetModel.{v} theory)
    (judgment : K1qConstitutedJudgment theory.objectSignature) :
    ExactTypeTransport
      ((CheckedRuleModel.reduct (k1qReflectionMorphism theory)
        (CheckedRuleModel.reduct (k1qEncodingMorphism theory) model)).Satisfaction
          judgment)
      (model.Satisfaction judgment) :=
  ExactTypeTransport.ofEquality
    (congrArg model.Satisfaction
      (constitute_projectK1qJudgment judgment))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qSourceModelSatisfactionReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTargetSatisfactionReturn
/- AXIOM_AUDIT_END -/
