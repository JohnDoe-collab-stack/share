import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.BaseRuleEmbedding
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.Satisfaction

/-!
# Compatibility with the received P12 model

Compatibility is a received exact transport for every base judgment.  It is
lifted structurally to ordered premise lists and then used to consume the
actual `ruleSound` witness stored in the received P12 model.  Thus an embedded
base rule is not re-proved independently in the extended semantics.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- Exact satisfaction transport from the received P12 interpretation to the
same judgment embedded in the extended syntax. -/
structure K1InfinityBaseSatisfactionCompatibility
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory) where
  judgmentSatisfaction :
    (judgment : K1pJudgment theory.base.signature) →
      ExactTypeTransport
        (SourceJudgmentSatisfaction
          interpretation.environment.baseModel.interpretation judgment)
        (K1InfinitySourceJudgmentSatisfaction interpretation
          (embedK1pInK1InfinityJudgment theory.signature judgment))

/-- Ordered lifting of base compatibility. -/
def k1InfinityBaseSatisfactionListTransport
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (compatibility : K1InfinityBaseSatisfactionCompatibility interpretation)
    (judgments : List (K1pJudgment theory.base.signature)) :
    ExactTypeTransport
      (CheckedSatisfactionList
        (SourceJudgmentSatisfaction
          interpretation.environment.baseModel.interpretation)
        judgments)
      (CheckedSatisfactionList
        (K1InfinitySourceJudgmentSatisfaction interpretation)
        (judgments.map
          (embedK1pInK1InfinityJudgment theory.signature))) :=
  CheckedSatisfactionList.exactReindex
    (embedK1pInK1InfinityJudgment theory.signature)
    compatibility.judgmentSatisfaction judgments

/-- Correction of one exact embedded P12 rule.  The construction pulls the
extended premise witnesses back through compatibility, invokes the stored
P12 correction, and pushes its conclusion witness forward. -/
def k1InfinityEmbeddedBaseRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (compatibility : K1InfinityBaseSatisfactionCompatibility interpretation)
    (code : K1pRuleCode theory.base.signature) :
    K1InfinityRuleSatisfaction interpretation
      (embedK1pInK1InfinityRuleCode theory.signature code) :=
  fun extendedPremises =>
    let premisesAtImage : CheckedSatisfactionList
        (K1InfinitySourceJudgmentSatisfaction interpretation)
        (code.premises.map
          (embedK1pInK1InfinityJudgment theory.signature)) :=
      CheckedSatisfactionList.transport
        (embedK1pInK1InfinityRuleCode_premises code).symm
        extendedPremises
    let basePremises :=
      (k1InfinityBaseSatisfactionListTransport
        interpretation compatibility code.premises).backward premisesAtImage
    let baseConclusion :=
      interpretation.environment.baseModel.ruleCodeSound code basePremises
    let conclusionAtImage :=
      (compatibility.judgmentSatisfaction code.conclusion).forward
        baseConclusion
    transportCheckedSatisfaction
      (embedK1pInK1InfinityRuleCode_conclusion code)
      conclusionAtImage

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityBaseSatisfactionCompatibility
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityBaseSatisfactionListTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityEmbeddedBaseRuleSatisfaction
/- AXIOM_AUDIT_END -/
