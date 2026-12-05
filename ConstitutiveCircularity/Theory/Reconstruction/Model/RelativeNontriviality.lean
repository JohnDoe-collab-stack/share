import ConstitutiveCircularity.Theory.Reconstruction.Reflection
import ConstitutiveCircularity.Theory.Reconstruction.Model.ModelTransport

/-!
# Relative semantic non-triviality of `K1p`

An obstruction is positive data at one received judgment.  It is applied to
the satisfaction calculated from the exact derivation; no global consistency
or completeness claim is inferred from it.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

def K1pSemanticObstruction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    (judgment : K1pJudgment theory.signature) : Type v :=
  SourceJudgmentSatisfaction model.interpretation judgment → Empty

def K1pTargetSemanticObstruction
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    (judgment : K1pConstitutedJudgment theory.signature) : Type v :=
  TargetJudgmentSatisfaction model.interpretation judgment → Empty

def k1pSourceUnderivableOfSemanticObstruction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (obstruction : K1pSemanticObstruction model judgment) :
    K1pChecking.Derivation theory.signature judgment → Empty :=
  fun derivation => obstruction (k1pSourceSoundness model derivation)

def k1pTargetObstructionOfSourceObstruction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (obstruction : K1pSemanticObstruction model judgment) :
    K1pTargetSemanticObstruction (extendK1pModel model)
      (constituteJudgment judgment) :=
  fun satisfaction => obstruction
    ((constituteJudgmentSatisfactionTransport model.interpretation judgment).backward
      satisfaction)

def k1pTargetUnderivableOfSemanticObstruction
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {judgment : K1pConstitutedJudgment theory.signature}
    (obstruction : K1pTargetSemanticObstruction model judgment) :
    K1pConstitutedChecking.Derivation theory.signature judgment → Empty :=
  fun derivation => obstruction (k1pTargetSoundness model derivation)

def k1pConstitutedUnderivableOfSourceObstruction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (obstruction : K1pSemanticObstruction model judgment) :
    K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment judgment) → Empty :=
  fun derivation =>
    k1pSourceUnderivableOfSemanticObstruction model obstruction
      (reflectDerivation derivation)

def k1pConstitutedUnderivableViaExtendedModel
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (obstruction : K1pSemanticObstruction model judgment) :
    K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment judgment) → Empty :=
  k1pTargetUnderivableOfSemanticObstruction (extendK1pModel model)
    (k1pTargetObstructionOfSourceObstruction model obstruction)

def k1pRelativeNontriviality
    (theory : ReconstructibleTheory)
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (obstruction : K1pSemanticObstruction model judgment) :
    ((derivation : K1pChecking.Derivation
      theory.signature judgment) → Empty) ×
    ((derivation : K1pConstitutedChecking.Derivation
      theory.signature (constituteJudgment judgment)) → Empty) :=
  (k1pSourceUnderivableOfSemanticObstruction model obstruction,
    k1pConstitutedUnderivableOfSourceObstruction model obstruction)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSemanticObstruction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTargetSemanticObstruction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pSourceUnderivableOfSemanticObstruction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pTargetObstructionOfSourceObstruction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pTargetUnderivableOfSemanticObstruction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pConstitutedUnderivableOfSourceObstruction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pConstitutedUnderivableViaExtendedModel
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pRelativeNontriviality
/- AXIOM_AUDIT_END -/
