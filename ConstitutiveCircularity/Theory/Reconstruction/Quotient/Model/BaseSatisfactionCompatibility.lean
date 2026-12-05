import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.Satisfaction

/-!
# Exact compatibility with the retained base satisfaction

The compatibility is two-sided and proof-relevant.  Ordered premise
families are transported without dropping or permuting an entry.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- Reindex every conservative premise witness without dropping or permuting
an entry. -/
def k1qBasePremiseWitnesses
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory) :
    (judgments : List (K1qJudgment theory.signature)) →
    CheckedSatisfactionList (K1qJudgmentSatisfaction interpretation) judgments →
      CheckedSatisfactionList
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation)
        (judgments.map (eraseK1qJudgment theory.signature))
  | [], _witnesses => ⟨()⟩
  | _head :: tail, witnesses =>
      (witnesses.1,
        k1qBasePremiseWitnesses interpretation tail witnesses.2)

def k1qBaseSatisfactionTransport
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (judgment : K1pJudgment theory.base.signature) :
    ExactTypeTransport
      (SourceJudgmentSatisfaction
        interpretation.algebra.baseModel.interpretation judgment)
      (K1qJudgmentSatisfaction interpretation
        (embedK1pJudgment theory.signature judgment)) :=
  ExactTypeTransport.ofEquality
    (congrArg
      (SourceJudgmentSatisfaction
        interpretation.algebra.baseModel.interpretation)
      (eraseK1qJudgment_embedK1p theory.signature judgment).symm)

def k1qBaseSatisfactionListTransport
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (judgments : List (K1pJudgment theory.base.signature)) :
    ExactTypeTransport
      (CheckedSatisfactionList
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation) judgments)
      (CheckedSatisfactionList (K1qJudgmentSatisfaction interpretation)
        (judgments.map (embedK1pJudgment theory.signature))) :=
  CheckedSatisfactionList.exactReindex
    (embedK1pJudgment theory.signature)
    (k1qBaseSatisfactionTransport interpretation) judgments

/-- Correction of one inherited rule is calculated from the exact base rule
selected by erasure. -/
def k1qTransportBaseRuleSound
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (code : K1qRuleCode theory.signature)
    (baseCode : K1pRuleCode theory.base.signature)
    (exact : eraseK1qBaseRuleCode theory.signature code = some baseCode) :
    K1qRuleSatisfaction interpretation code :=
  fun premises =>
    let reindexed := k1qBasePremiseWitnesses interpretation code.premises premises
    let basePremises := CheckedSatisfactionList.transport
      (eraseK1qBaseRuleCode_premises theory.signature code baseCode exact)
      reindexed
    let result := interpretation.algebra.baseModel.ruleCodeSound baseCode
      basePremises
    let baseResult := @transportCheckedSatisfaction
        (K1pJudgment theory.base.signature)
        (SourceJudgmentSatisfaction
          interpretation.algebra.baseModel.interpretation)
        baseCode.conclusion
        (eraseK1qJudgment theory.signature code.conclusion)
        (eraseK1qBaseRuleCode_conclusion theory.signature code baseCode exact).symm
        result
    baseResult

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qBasePremiseWitnesses
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qBaseSatisfactionTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qBaseSatisfactionListTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTransportBaseRuleSound
/- AXIOM_AUDIT_END -/
