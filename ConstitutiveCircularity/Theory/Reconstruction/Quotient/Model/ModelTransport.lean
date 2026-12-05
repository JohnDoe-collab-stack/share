import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.Soundness
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Reflection

/-! # Exact contravariant transport of quotient models -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

abbrev K1qTargetModel
    (theory : K1qTheory) :=
  CheckedRuleModel.{v}
    (k1qConstitutedRuleSystem theory.objectSignature)

/-- Extend the source model by projecting every actually received target
rule.  This is the canonical reduct along reflection. -/
@[noinline] def extendK1qModel
    {theory : K1qTheory}
    (model : K1qSourceModel.{v} theory) : K1qTargetModel.{v} theory :=
  CheckedRuleModel.reduct (k1qReflectionMorphism theory)
    model.toCheckedRuleModel

/-- Reduce an arbitrary target model along the canonical encoding. -/
@[noinline] def reduceK1qModel
    {theory : K1qTheory}
    (model : K1qTargetModel.{v} theory) :
    CheckedRuleModel.{v} theory.ruleSystem :=
  CheckedRuleModel.reduct (k1qEncodingMorphism theory) model

def extendK1qReductTransport
    {theory : K1qTheory}
    (model : K1qSourceModel.{v} theory) :
    ExactCheckedModelTransport (k1qReflectionMorphism theory)
      (extendK1qModel model) model.toCheckedRuleModel :=
  CheckedRuleModel.reductExactTransport (k1qReflectionMorphism theory)
    model.toCheckedRuleModel

def reduceK1qReductTransport
    {theory : K1qTheory}
    (model : K1qTargetModel.{v} theory) :
    ExactCheckedModelTransport (k1qEncodingMorphism theory)
      (reduceK1qModel model) model :=
  CheckedRuleModel.reductExactTransport (k1qEncodingMorphism theory) model

theorem extendK1qModel_derivationSatisfaction
    {theory : K1qTheory}
    (model : K1qSourceModel.{v} theory)
    {judgment : K1qConstitutedJudgment theory.objectSignature}
    (derivation : K1qConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    checkedDerivationSatisfaction (extendK1qModel model) derivation =
      checkedDerivationSatisfaction model.toCheckedRuleModel
        ((k1qReflectionMorphism theory).mapDerivation derivation) :=
  CheckedRuleModel.reduct_derivationSatisfaction
    (k1qReflectionMorphism theory) model.toCheckedRuleModel derivation

theorem reduceK1qModel_derivationSatisfaction
    {theory : K1qTheory}
    (model : K1qTargetModel.{v} theory)
    {judgment : K1qJudgment theory.signature}
    (derivation : K1qChecking.Derivation theory.signature judgment) :
    checkedDerivationSatisfaction (reduceK1qModel model) derivation =
      checkedDerivationSatisfaction model
        ((k1qEncodingMorphism theory).mapDerivation derivation) :=
  CheckedRuleModel.reduct_derivationSatisfaction
    (k1qEncodingMorphism theory) model derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qTargetModel
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1qModel
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1qModel
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1qReductTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1qReductTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1qModel_derivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1qModel_derivationSatisfaction
/- AXIOM_AUDIT_END -/
