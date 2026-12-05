import FirstOrderCompleteness.Derivation.Provable
import FirstOrderCompleteness.Semantics.Context

/-!
# External classical soundness

Every constructor of the finite classical calculus is checked against the
ordinary Tarski clauses.  Classical authority is used only in the explicit
reductio case; models themselves carry no bivalence field.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness.ExternalClassical

open FirstOrderCompleteness

universe uFunction uRelation uTheory uCarrier

/-- Semantic validity of every finite derivation, relative to satisfaction of
    its theory and finite context. -/
theorem derivationSound
    {L : Signature.{uFunction, uRelation}}
    {T : Theory.{uFunction, uRelation, uTheory} L}
    {bound : Nat}
    {context : Context L bound}
    {conclusion : Formula L bound}
    (derivation : Derivation T context conclusion) :
    ∀ (model : TarskiStructure.{uFunction, uRelation, uCarrier} L)
      (assignment : Assignment model bound),
      model.SatisfiesTheory T →
      Context.Satisfied assignment context →
      Formula.Satisfies assignment conclusion := by
  induction derivation with
  | theory axiomWitness =>
      intro model assignment theorySatisfied contextSatisfied
      exact (Formula.satisfies_weakenClosed _ _).mpr
        (theorySatisfied axiomWitness)
  | assumption member =>
      intro model assignment theorySatisfied contextSatisfied
      exact Context.memberSatisfied member contextSatisfied
  | falsumElimination falseDerivation falseIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact False.elim
        (falseIH model assignment theorySatisfied contextSatisfied)
  | conjunctionIntroduction left right leftIH rightIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact ⟨leftIH model assignment theorySatisfied contextSatisfied,
        rightIH model assignment theorySatisfied contextSatisfied⟩
  | conjunctionEliminationLeft conjunction conjunctionIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact (conjunctionIH model assignment theorySatisfied contextSatisfied).1
  | conjunctionEliminationRight conjunction conjunctionIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact (conjunctionIH model assignment theorySatisfied contextSatisfied).2
  | disjunctionIntroductionLeft left leftIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact Or.inl (leftIH model assignment theorySatisfied contextSatisfied)
  | disjunctionIntroductionRight right rightIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact Or.inr (rightIH model assignment theorySatisfied contextSatisfied)
  | disjunctionElimination disjunction leftBranch rightBranch
      disjunctionIH leftIH rightIH =>
      intro model assignment theorySatisfied contextSatisfied
      cases disjunctionIH model assignment theorySatisfied contextSatisfied with
      | inl semanticLeft =>
          exact leftIH model assignment theorySatisfied
            ⟨semanticLeft, contextSatisfied⟩
      | inr semanticRight =>
          exact rightIH model assignment theorySatisfied
            ⟨semanticRight, contextSatisfied⟩
  | implicationIntroduction body bodyIH =>
      intro model assignment theorySatisfied contextSatisfied semanticPremise
      exact bodyIH model assignment theorySatisfied
        ⟨semanticPremise, contextSatisfied⟩
  | implicationElimination implication premise implicationIH premiseIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact implicationIH model assignment theorySatisfied contextSatisfied
        (premiseIH model assignment theorySatisfied contextSatisfied)
  | classicalByContradiction contradiction contradictionIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact Classical.byContradiction (fun notConclusion =>
        contradictionIH model assignment theorySatisfied
          ⟨notConclusion, contextSatisfied⟩)
  | universalIntroduction body bodyIH =>
      intro model assignment theorySatisfied contextSatisfied newest
      exact bodyIH model (Assignment.extend assignment newest) theorySatisfied
        ((Context.renamedSuccessorSatisfied _ _ _).mpr contextSatisfied)
  | universalElimination term universal universalIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact (Formula.satisfies_instantiate _ term assignment).mpr
        (universalIH model assignment theorySatisfied contextSatisfied
          (term.evaluate assignment))
  | existentialIntroduction term body bodyIH =>
      intro model assignment theorySatisfied contextSatisfied
      exact ⟨term.evaluate assignment,
        (Formula.satisfies_instantiate _ term assignment).mp
          (bodyIH model assignment theorySatisfied contextSatisfied)⟩
  | existentialElimination existential branch existentialIH branchIH =>
      intro model assignment theorySatisfied contextSatisfied
      rcases existentialIH model assignment theorySatisfied contextSatisfied with
        ⟨newest, semanticBody⟩
      have semanticRenamedConclusion :=
        branchIH model (Assignment.extend assignment newest) theorySatisfied
          ⟨semanticBody,
            (Context.renamedSuccessorSatisfied _ _ _).mpr contextSatisfied⟩
      have semanticPulledConclusion :=
        (Formula.satisfies_rename _ Fin.succ
          (Assignment.extend assignment newest)).mp
          semanticRenamedConclusion
      exact (Formula.satisfies_eq_of_assignment _
        (Assignment.pull Fin.succ (Assignment.extend assignment newest))
        assignment
        (fun index => rfl)).mp semanticPulledConclusion
  | equalityReflexivity term =>
      intro model assignment theorySatisfied contextSatisfied
      rfl
  | equalityElimination body equality premise equalityIH premiseIH =>
      intro model assignment theorySatisfied contextSatisfied
      have semanticEquality :=
        equalityIH model assignment theorySatisfied contextSatisfied
      have semanticLeft :=
        (Formula.satisfies_instantiate body _ assignment).mp
          (premiseIH model assignment theorySatisfied contextSatisfied)
      have semanticRight :=
        (Formula.satisfies_eq_of_assignment body
          (Assignment.extend assignment (_root_.FirstOrderCompleteness.Term.evaluate assignment _))
          (Assignment.extend assignment (_root_.FirstOrderCompleteness.Term.evaluate assignment _))
          (fun index => by
            cases index with
            | mk value isLt =>
                cases value with
                | zero => exact semanticEquality
                | succ older => rfl)).mp semanticLeft
      exact (Formula.satisfies_instantiate body _ assignment).mpr semanticRight

/-- Positive soundness witness: a derivation is consumed and semantic evidence
    is constructed in `Type`. -/
def externalFirstOrderSoundnessWitness
    {L : Signature.{uFunction, uRelation}}
    {T : Theory.{uFunction, uRelation, uTheory} L}
    {sentence : Sentence L}
    (derivation : Derivation T [] sentence) :
    TarskiConsequenceEvidence.{uFunction, uRelation, uTheory, uCarrier}
      T sentence :=
  ⟨fun model theorySatisfied =>
    derivationSound derivation model (Assignment.empty model)
      theorySatisfied True.intro⟩

/-- Proposition-level correction, projected from the positive witness. -/
theorem firstOrderSoundness
    {L : Signature.{uFunction, uRelation}}
    {T : Theory.{uFunction, uRelation, uTheory} L}
    {sentence : Sentence L} :
    Provable T sentence →
      TarskiConsequence.{uFunction, uRelation, uTheory, uCarrier} T sentence := by
  intro provable
  rcases provable with ⟨derivation⟩
  exact (externalFirstOrderSoundnessWitness derivation).evidence

end FirstOrderCompleteness.ExternalClassical

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.ExternalClassical.derivationSound
#print axioms FirstOrderCompleteness.ExternalClassical.externalFirstOrderSoundnessWitness
#print axioms FirstOrderCompleteness.ExternalClassical.firstOrderSoundness
/- AXIOM_AUDIT_END -/
