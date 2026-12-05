import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.BaseRuleProjection
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.BaseSatisfactionCompatibility

/-!
# Relative soundness model for `K1Infinity`

The model retains the two rule algebras separately.  Exact base-image
compatibility is a law: on every injected P12 code the 60-branch dispatcher is
the correction obtained by transporting and consuming the received P12
`ruleSound`.  Outside that image the explicit extended operation remains the
authority, while the seven new constructors use the coinductive algebra.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- A relative source model of the whole 67-rule `K1Infinity` system. -/
structure K1InfinitySourceModel (theory : K1InfinityTheory) where
  interpretation : K1InfinityInterpretation.{v} theory
  extendedBaseRules :
    K1InfinityExtendedBaseRuleSemanticAlgebra interpretation
  newRules : K1InfinityNewRuleSemanticAlgebra interpretation
  baseCompatibility :
    K1InfinityBaseSatisfactionCompatibility interpretation
  baseImageExact :
    (code : K1pRuleCode theory.base.signature) →
      k1InfinityRuleSemanticSatisfaction
          interpretation extendedBaseRules newRules
          (embedK1pInK1InfinityRuleCode theory.signature code) =
        k1InfinityEmbeddedBaseRuleSatisfaction
          interpretation baseCompatibility code

namespace K1InfinitySourceModel

/-- Reindex rule correction after independently checking its calculated
premise list and conclusion.  This is deliberately weaker than equality of
raw rule codes and therefore consumes exactly the data on which satisfaction
depends. -/
def reindexRuleSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {left right : K1InfinityRuleCode theory.signature}
    (premisesExact : left.premises = right.premises)
    (conclusionExact : left.conclusion = right.conclusion)
    (sound : K1InfinityRuleSatisfaction interpretation left) :
    K1InfinityRuleSatisfaction interpretation right :=
  fun premises =>
    transportCheckedSatisfaction conclusionExact
      (sound (CheckedSatisfactionList.transport premisesExact.symm premises))

/-- The executable judgment equality returns the canonical reflexive witness
when both inputs are definitionally the same. -/
theorem k1InfinityJudgmentEquality_self
    {theory : K1InfinityTheory}
    (judgment : K1InfinityJudgment theory.signature) :
    k1InfinityJudgmentEquality judgment judgment = isTrue rfl := by
  cases checked : k1InfinityJudgmentEquality judgment judgment with
  | isFalse different => exact False.elim (different rfl)
  | isTrue exact =>
      have proofExact : exact = rfl := Subsingleton.elim _ _
      cases proofExact
      rfl

/-- Rule correction first classifies the exact P12 image.  A successful
classification is accepted only after executable equality checks of the
calculated premise list and conclusion.  Only this branch invokes the received
P12 `ruleSound`; all other 60-shaped rules use the extended algebra, and the
seven coinductive rules use their dedicated algebra. -/
def ruleCodeSound
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory)
    (code : K1InfinityRuleCode theory.signature) :
    K1InfinityRuleSatisfaction model.interpretation code :=
  match projectK1InfinityRuleCodeToK1p theory.signature code with
  | none =>
      k1InfinityRuleSemanticSatisfaction model.interpretation
        model.extendedBaseRules model.newRules code
  | some baseCode =>
      let embedded :=
        embedK1pInK1InfinityRuleCode theory.signature baseCode
      match (k1InfinityRuleSystem theory.signature).judgmentListEquality
          embedded.premises code.premises with
      | isFalse _ =>
          k1InfinityRuleSemanticSatisfaction model.interpretation
            model.extendedBaseRules model.newRules code
      | isTrue premisesExact =>
          match k1InfinityJudgmentEquality
              embedded.conclusion code.conclusion with
          | isFalse _ =>
              k1InfinityRuleSemanticSatisfaction model.interpretation
                model.extendedBaseRules model.newRules code
          | isTrue conclusionExact =>
              reindexRuleSatisfaction model.interpretation
                premisesExact conclusionExact
                (k1InfinityEmbeddedBaseRuleSatisfaction
                  model.interpretation model.baseCompatibility baseCode)

/-- A rule positively classified outside the P12 image is corrected by the
explicit 60+7 semantic dispatcher. -/
theorem ruleCodeSound_of_project_none
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory)
    (code : K1InfinityRuleCode theory.signature)
    (outside :
      projectK1InfinityRuleCodeToK1p theory.signature code = none) :
    model.ruleCodeSound code =
      k1InfinityRuleSemanticSatisfaction model.interpretation
        model.extendedBaseRules model.newRules code := by
  unfold ruleCodeSound
  rw [outside]

/-- On the exact P12 image, source-model correction is definitionally routed
through the model's compatibility law to the received P12 correction. -/
theorem ruleCodeSound_embed_base
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory)
    (code : K1pRuleCode theory.base.signature) :
    model.ruleCodeSound
        (embedK1pInK1InfinityRuleCode theory.signature code) =
      k1InfinityEmbeddedBaseRuleSatisfaction
        model.interpretation model.baseCompatibility code :=
  by
    unfold ruleCodeSound
    rw [project_embed_k1p_ruleCode]
    dsimp only
    rw [(k1InfinityRuleSystem theory.signature).judgmentListEquality_self]
    rw [k1InfinityJudgmentEquality_self]
    rfl

/-- Soundness of one accepted source rule. -/
def ruleSound
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory)
    (rule : theory.ruleSystem.Rule) :
    K1InfinityRuleSatisfaction model.interpretation
      (theory.ruleSystem.encodeRule rule) :=
  model.ruleCodeSound rule.1

/-- Generic checked-rule model exposed only after the split algebra and its
base-image law have been assembled. -/
def toCheckedRuleModel
    {theory : K1InfinityTheory}
    (model : K1InfinitySourceModel.{v} theory) :
    CheckedRuleModel.{v} theory.ruleSystem where
  Satisfaction := K1InfinitySourceJudgmentSatisfaction model.interpretation
  ruleSound := model.ruleSound

end K1InfinitySourceModel

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel.reindexRuleSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel.k1InfinityJudgmentEquality_self
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel.ruleCodeSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel.ruleCodeSound_of_project_none
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel.ruleCodeSound_embed_base
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel.ruleSound
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceModel.toCheckedRuleModel
/- AXIOM_AUDIT_END -/
