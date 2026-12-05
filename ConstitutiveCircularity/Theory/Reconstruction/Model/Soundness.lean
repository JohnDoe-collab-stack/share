import ConstitutiveCircularity.Theory.Reconstruction.Model.Satisfaction

/-!
# Soundness of source and constituted `K1p` models

Soundness is the recursive calculation of the common checked-model kernel,
specialized to the exact source and target satisfaction families.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

def k1pSourceDerivationSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    SourceJudgmentSatisfaction model.interpretation judgment :=
  checkedDerivationSatisfaction model.toCheckedRuleModel derivation

def k1pSourceDerivationListSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgments : List (K1pJudgment theory.signature)}
    (derivations : K1pChecking.DerivationList
      theory.signature judgments) :
    CheckedSatisfactionList
      (SourceJudgmentSatisfaction model.interpretation) judgments :=
  checkedDerivationListSatisfaction model.toCheckedRuleModel derivations

def k1pTargetDerivationSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {judgment : K1pConstitutedJudgment theory.signature}
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) :
    TargetJudgmentSatisfaction model.interpretation judgment :=
  checkedDerivationSatisfaction model.toCheckedRuleModel derivation

def k1pTargetDerivationListSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {judgments : List (K1pConstitutedJudgment theory.signature)}
    (derivations : K1pConstitutedChecking.DerivationList
      theory.signature judgments) :
    CheckedSatisfactionList
      (TargetJudgmentSatisfaction model.interpretation) judgments :=
  checkedDerivationListSatisfaction model.toCheckedRuleModel derivations

def k1pSourceSoundness
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature} :
    K1pChecking.Derivation theory.signature judgment →
      SourceJudgmentSatisfaction model.interpretation judgment :=
  k1pSourceDerivationSatisfaction model

def k1pTargetSoundness
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {judgment : K1pConstitutedJudgment theory.signature} :
    K1pConstitutedChecking.Derivation theory.signature judgment →
      TargetJudgmentSatisfaction model.interpretation judgment :=
  k1pTargetDerivationSatisfaction model

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pSourceDerivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pSourceDerivationListSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pTargetDerivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pTargetDerivationListSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pSourceSoundness
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pTargetSoundness
/- AXIOM_AUDIT_END -/
