import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.Soundness
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Reflection

/-! # Exact contravariant transport of canonical-universe models -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe uCode uElement v

abbrev K1uTargetModel (theory : K1uTheory) :=
  CheckedRuleModel.{v} (k1uConstitutedRuleSystem theory.objectSignature)

@[noinline] def extendK1uModel
    {theory : K1uTheory}
    (model : K1uSourceModel.{uCode, uElement, v} theory) :
    K1uTargetModel.{v} theory :=
  CheckedRuleModel.reduct (k1uReflectionMorphism theory)
    model.toCheckedRuleModel

@[noinline] def reduceK1uModel
    {theory : K1uTheory}
    (model : K1uTargetModel.{v} theory) :
    CheckedRuleModel.{v} theory.ruleSystem :=
  CheckedRuleModel.reduct (k1uEncodingMorphism theory) model

def extendK1uReductTransport
    {theory : K1uTheory}
    (model : K1uSourceModel.{uCode, uElement, v} theory) :
    ExactCheckedModelTransport (k1uReflectionMorphism theory)
      (extendK1uModel model) model.toCheckedRuleModel :=
  CheckedRuleModel.reductExactTransport (k1uReflectionMorphism theory)
    model.toCheckedRuleModel

def reduceK1uReductTransport
    {theory : K1uTheory}
    (model : K1uTargetModel.{v} theory) :
    ExactCheckedModelTransport (k1uEncodingMorphism theory)
      (reduceK1uModel model) model :=
  CheckedRuleModel.reductExactTransport (k1uEncodingMorphism theory) model

theorem extendK1uModel_derivationSatisfaction
    {theory : K1uTheory}
    (model : K1uSourceModel.{uCode, uElement, v} theory)
    {judgment : K1uConstitutedJudgment theory.objectSignature}
    (derivation : K1uConstitutedChecking.Derivation
      theory.objectSignature judgment) :
    checkedDerivationSatisfaction (extendK1uModel model) derivation =
      checkedDerivationSatisfaction model.toCheckedRuleModel
        ((k1uReflectionMorphism theory).mapDerivation derivation) :=
  CheckedRuleModel.reduct_derivationSatisfaction
    (k1uReflectionMorphism theory) model.toCheckedRuleModel derivation

theorem reduceK1uModel_derivationSatisfaction
    {theory : K1uTheory}
    (model : K1uTargetModel.{v} theory)
    {judgment : K1uJudgment theory.signature}
    (derivation : K1uChecking.Derivation theory.signature judgment) :
    checkedDerivationSatisfaction (reduceK1uModel model) derivation =
      checkedDerivationSatisfaction model
        ((k1uEncodingMorphism theory).mapDerivation derivation) :=
  CheckedRuleModel.reduct_derivationSatisfaction
    (k1uEncodingMorphism theory) model derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uTargetModel
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1uModel
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1uModel
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1uReductTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1uReductTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1uModel_derivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1uModel_derivationSatisfaction
/- AXIOM_AUDIT_END -/
