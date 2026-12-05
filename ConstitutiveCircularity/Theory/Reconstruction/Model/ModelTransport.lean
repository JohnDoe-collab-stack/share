import ConstitutiveCircularity.Theory.Reconstruction.Model.Soundness

/-!
# Canonical extension and reduction of `K1p` models

Extension consumes the canonical projection of every received target rule.
Reduction consumes the canonical constitution of every received source rule.
Both keep the exact semantic interpretation and reindex only satisfaction
witnesses.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- Extend a source model to the constituted target by projecting each
received target rule. -/
@[noinline] def extendK1pModel
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory) :
    K1pTargetModel.{v} theory where
  interpretation := model.interpretation
  ruleSound := fun rule =>
    extendProjectedRuleSatisfaction model.interpretation
      ((k1pConstitutedRuleSystem theory.signature).encodeRule rule)
      (model.ruleSound (projectAcceptedRule rule))

/-- Reduce a constituted target model to the source by constituting each
received source rule. -/
@[noinline] def reduceK1pModel
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory) :
    K1pSourceModel.{v} theory where
  interpretation := model.interpretation
  ruleSound := fun rule =>
    reflectConstitutedRuleSatisfaction model.interpretation
      (theory.ruleSystem.encodeRule rule)
      (model.ruleSound (constituteAcceptedRule rule))

/-- The interpretation is retained definitionally by extension. -/
theorem extendK1pModel_interpretation
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory) :
    (extendK1pModel model).interpretation = model.interpretation :=
  rfl

/-- The interpretation is retained definitionally by reduction. -/
theorem reduceK1pModel_interpretation
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory) :
    (reduceK1pModel model).interpretation = model.interpretation :=
  rfl

/-- Transport a source satisfaction into the extended target model. -/
def extendK1pSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature} :
    SourceJudgmentSatisfaction model.interpretation judgment →
      TargetJudgmentSatisfaction
        (extendK1pModel model).interpretation
        (constituteJudgment judgment) :=
  (constituteJudgmentSatisfactionTransport model.interpretation judgment).forward

/-- Transport a constituted satisfaction into the reduced source model. -/
def reduceK1pSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {judgment : K1pConstitutedJudgment theory.signature} :
    TargetJudgmentSatisfaction model.interpretation judgment →
      SourceJudgmentSatisfaction
        (reduceK1pModel model).interpretation
        (projectJudgment judgment) :=
  (projectJudgmentSatisfactionTransport model.interpretation judgment).forward

/-- Exact model transport underlying canonical source-to-target extension. -/
def extendK1pExactTransport
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory) :
    ExactCheckedModelTransport (k1pEncodingMorphism theory)
      model.toCheckedRuleModel
      (extendK1pModel model).toCheckedRuleModel where
  satisfactionAt := constituteJudgmentSatisfactionTransport
    model.interpretation
  ruleSoundAt := by
    intro rule premises
    let code : K1pRuleCode theory.signature :=
      theory.ruleSystem.encodeRule rule
    let returnedRule := projectAcceptedRule (constituteAcceptedRule rule)
    let returnedExact : returnedRule = rule :=
      project_constituteAcceptedRule rule
    have returnedSound :
        model.ruleSound returnedRule =
          transportSourceRuleSatisfaction model.interpretation
            (congrArg theory.ruleSystem.encodeRule returnedExact.symm)
            (model.ruleSound rule) :=
      (transportSourceAcceptedRuleSatisfaction_ruleSound
        model returnedExact.symm).symm
    have returnedCodeExact :
        congrArg theory.ruleSystem.encodeRule returnedExact.symm =
          (project_constituteRuleCode code).symm :=
      Subsingleton.elim _ _
    rw [returnedCodeExact] at returnedSound
    unfold K1pSourceModel.toCheckedRuleModel
      K1pTargetModel.toCheckedRuleModel extendK1pModel k1pEncodingMorphism
    dsimp only
    rw [returnedSound]
    change
      (constituteJudgmentSatisfactionTransport model.interpretation
        code.conclusion).forward (model.ruleSound rule premises) =
        transportCheckedSatisfaction
          (conclusion_constituteRuleCode code)
          (extendProjectedRuleSatisfaction model.interpretation
            (constituteRuleCode code)
            (transportSourceRuleSatisfaction model.interpretation
              (project_constituteRuleCode code).symm
              (model.ruleSound rule))
            (CheckedSatisfactionList.transport
              (premises_constituteRuleCode code).symm
              ((constituteSatisfactionListTransport model.interpretation
                code.premises).forward premises)))
    let targetPremises := CheckedSatisfactionList.transport
      (premises_constituteRuleCode code).symm
      ((constituteSatisfactionListTransport model.interpretation
        code.premises).forward premises)
    have extensionExact := extend_constitutedRuleSatisfaction_at
      model.interpretation code (model.ruleSound rule) premises
    calc
      (constituteJudgmentSatisfactionTransport model.interpretation
          code.conclusion).forward (model.ruleSound rule premises) =
        transportCheckedSatisfaction
          (conclusion_constituteRuleCode code)
          (transportCheckedSatisfaction
            (conclusion_constituteRuleCode code).symm
            ((constituteJudgmentSatisfactionTransport model.interpretation
              code.conclusion).forward
              (model.ruleSound rule premises))) := by
                exact (transportCheckedSatisfaction_forward_reverse
                  (conclusion_constituteRuleCode code)
                  ((constituteJudgmentSatisfactionTransport
                    model.interpretation code.conclusion).forward
                    (model.ruleSound rule premises))).symm
      _ = transportCheckedSatisfaction
          (conclusion_constituteRuleCode code)
          (extendProjectedRuleSatisfaction model.interpretation
            (constituteRuleCode code)
            (transportSourceRuleSatisfaction model.interpretation
              (project_constituteRuleCode code).symm
              (model.ruleSound rule)) targetPremises) := by
                exact congrArg
                  (transportCheckedSatisfaction
                    (conclusion_constituteRuleCode code))
                  extensionExact.symm

/-- Calculated source correction commutes with constitution of the received
derivation. -/
theorem extendK1pModel_derivationSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory)
    {judgment : K1pJudgment theory.signature}
    (derivation : K1pChecking.Derivation theory.signature judgment) :
    extendK1pSatisfaction model
        (k1pSourceDerivationSatisfaction model derivation) =
      k1pTargetDerivationSatisfaction (extendK1pModel model)
        (constituteDerivation derivation) :=
  exactCheckedModelTransport_derivationSatisfaction
    (k1pEncodingMorphism theory) model.toCheckedRuleModel
    (extendK1pModel model).toCheckedRuleModel
    (extendK1pExactTransport model) derivation

/-- Exact model transport underlying canonical target-to-source reduction. -/
def reduceK1pExactTransport
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory) :
    ExactCheckedModelTransport (k1pReflectionMorphism theory)
      model.toCheckedRuleModel
      (reduceK1pModel model).toCheckedRuleModel where
  satisfactionAt := projectJudgmentSatisfactionTransport
    model.interpretation
  ruleSoundAt := by
    intro rule premises
    let code : K1pConstitutedRuleCode theory.signature :=
      (k1pConstitutedRuleSystem theory.signature).encodeRule rule
    let returnedRule := constituteAcceptedRule (projectAcceptedRule rule)
    let returnedExact : returnedRule = rule :=
      constitute_projectAcceptedRule rule
    have returnedSound :
        model.ruleSound returnedRule =
          transportTargetRuleSatisfaction model.interpretation
            (congrArg
              (k1pConstitutedRuleSystem theory.signature).encodeRule
              returnedExact.symm)
            (model.ruleSound rule) :=
      (transportTargetAcceptedRuleSatisfaction_ruleSound
        model returnedExact.symm).symm
    have returnedCodeExact :
        congrArg (k1pConstitutedRuleSystem theory.signature).encodeRule
            returnedExact.symm =
          (constitute_projectRuleCode code).symm :=
      Subsingleton.elim _ _
    rw [returnedCodeExact] at returnedSound
    unfold K1pTargetModel.toCheckedRuleModel
      K1pSourceModel.toCheckedRuleModel reduceK1pModel
      k1pReflectionMorphism
    dsimp only
    rw [returnedSound]
    let sourcePremises := CheckedSatisfactionList.transport
      (premises_projectRuleCode code)
      ((projectSatisfactionListTransport model.interpretation
        (constitutedPremises code)).forward premises)
    have reflected := reflect_transportTargetRuleSatisfaction_at
      model.interpretation code (model.ruleSound rule) sourcePremises
    have projected := projectRuleSatisfaction_atExactPremises
      model.interpretation code (model.ruleSound rule) premises
    calc
      (projectJudgmentSatisfactionTransport model.interpretation
          (constitutedConclusion code)).forward
          (model.ruleSound rule premises) =
        transportCheckedSatisfaction
          (conclusion_projectRuleCode code).symm
          (transportCheckedSatisfaction
            (conclusion_projectRuleCode code)
            ((projectJudgmentSatisfactionTransport model.interpretation
              (constitutedConclusion code)).forward
              (model.ruleSound rule premises))) := by
                exact (transportCheckedSatisfaction_reverse_forward
                  (conclusion_projectRuleCode code)
                  ((projectJudgmentSatisfactionTransport model.interpretation
                    (constitutedConclusion code)).forward
                    (model.ruleSound rule premises))).symm
      _ = transportCheckedSatisfaction
          (conclusion_projectRuleCode code).symm
          (projectRuleSatisfaction model.interpretation code
            (model.ruleSound rule) sourcePremises) := by
              exact congrArg
                (transportCheckedSatisfaction
                  (conclusion_projectRuleCode code).symm)
                projected.symm
      _ = transportCheckedSatisfaction
          (conclusion_projectRuleCode code).symm
          (reflectConstitutedRuleSatisfaction model.interpretation
            (projectRuleCode code)
            (transportTargetRuleSatisfaction model.interpretation
              (constitute_projectRuleCode code).symm
              (model.ruleSound rule)) sourcePremises) := by
              exact congrArg
                (transportCheckedSatisfaction
                  (conclusion_projectRuleCode code).symm)
                reflected.symm

/-- Calculated target correction commutes with reflection of the received
derivation. -/
theorem reduceK1pModel_derivationSatisfaction
    {theory : ReconstructibleTheory}
    (model : K1pTargetModel.{v} theory)
    {judgment : K1pConstitutedJudgment theory.signature}
    (derivation : K1pConstitutedChecking.Derivation
      theory.signature judgment) :
    reduceK1pSatisfaction model
        (k1pTargetDerivationSatisfaction model derivation) =
      k1pSourceDerivationSatisfaction (reduceK1pModel model)
        ((k1pReflectionMorphism theory).mapDerivation derivation) :=
  exactCheckedModelTransport_derivationSatisfaction
    (k1pReflectionMorphism theory) model.toCheckedRuleModel
    (reduceK1pModel model).toCheckedRuleModel
    (reduceK1pExactTransport model) derivation

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1pModel
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1pModel
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1pModel_interpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1pModel_interpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1pSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1pSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1pExactTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1pModel_derivationSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1pExactTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.reduceK1pModel_derivationSatisfaction
/- AXIOM_AUDIT_END -/
