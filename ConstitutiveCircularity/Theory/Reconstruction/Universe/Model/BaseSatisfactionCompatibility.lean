import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.Satisfaction

/-! # Exact compatibility with the retained base satisfaction -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe uCode uElement v

/-- Project the conservative component of every universe premise witness
without losing or permuting an entry. -/
def k1uBasePremiseWitnesses
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory) :
    (judgments : List (K1uJudgment theory.signature)) →
    CheckedSatisfactionList (K1uJudgmentSatisfaction interpretation) judgments →
      CheckedSatisfactionList
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation)
        (judgments.map (eraseK1uJudgment theory.signature))
  | [], _witnesses => ⟨()⟩
  | _head :: tail, witnesses =>
      (witnesses.1,
        k1uBasePremiseWitnesses interpretation tail witnesses.2)

def k1uBaseSatisfactionTransport
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    (judgment : K1pJudgment theory.base.signature) :
    ExactTypeTransport
      (SourceJudgmentSatisfaction
        interpretation.algebra.baseModel.interpretation judgment)
      (K1uJudgmentSatisfaction interpretation
        (embedK1pInK1uJudgment theory.signature judgment)) :=
  ExactTypeTransport.ofEquality
    (congrArg
      (SourceJudgmentSatisfaction
        interpretation.algebra.baseModel.interpretation)
      (eraseK1uJudgment_embedK1p theory.signature judgment).symm)

def k1uBaseSatisfactionListTransport
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    (judgments : List (K1pJudgment theory.base.signature)) :
    ExactTypeTransport
      (CheckedSatisfactionList
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation) judgments)
      (CheckedSatisfactionList (K1uJudgmentSatisfaction interpretation)
        (judgments.map (embedK1pInK1uJudgment theory.signature))) :=
  CheckedSatisfactionList.exactReindex
    (embedK1pInK1uJudgment theory.signature)
    (k1uBaseSatisfactionTransport interpretation) judgments

def k1uTransportBaseRuleSound
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    (code : K1uRuleCode theory.signature)
    (baseCode : K1pRuleCode theory.base.signature)
    (exact : eraseK1uBaseRuleCode theory.signature code = some baseCode) :
    K1uRuleSatisfaction interpretation code :=
  fun premises =>
    let reindexed := k1uBasePremiseWitnesses interpretation code.premises premises
    let basePremises := CheckedSatisfactionList.transport
      (eraseK1uBaseRuleCode_premises theory.signature code baseCode exact)
      reindexed
    let result := interpretation.algebra.baseModel.ruleCodeSound baseCode
      basePremises
    let baseResult := @transportCheckedSatisfaction
        (K1pJudgment theory.base.signature)
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation)
        baseCode.conclusion
        (eraseK1uJudgment theory.signature code.conclusion)
        (eraseK1uBaseRuleCode_conclusion theory.signature code baseCode exact).symm
        result
    baseResult

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uBasePremiseWitnesses
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uBaseSatisfactionTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uBaseSatisfactionListTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uTransportBaseRuleSound
/- AXIOM_AUDIT_END -/
