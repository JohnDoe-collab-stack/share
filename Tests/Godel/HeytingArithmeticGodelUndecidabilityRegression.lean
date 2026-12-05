import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Undecidability

set_option autoImplicit false

namespace ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression

open ConstitutiveCircularity.Instances.Godel
open ConstitutiveCircularity.Instances.Godel.HeytingArithmetic

theorem negation_raw_is_exact (sentence : Sentence) :
    (Sentence.neg sentence).raw = RawFormula.neg sentence.raw :=
  rfl

theorem negation_models_is_exact (sentence : Sentence) :
    (Sentence.neg sentence).models ↔ (sentence.models → False) :=
  Sentence.neg_models sentence

def exact_negation_forward
    (sentence : Sentence)
    (negatedTruth : haTruth (Sentence.neg sentence))
    (truth : haTruth sentence) : Empty :=
  (heytingArithmeticNegationContract.truthExact sentence).forward
    negatedTruth truth

def exact_negation_backward
    (sentence : Sentence)
    (rejectTruth : haTruth sentence → Empty) :
    haTruth (Sentence.neg sentence) :=
  (heytingArithmeticNegationContract.truthExact sentence).backward rejectTruth

theorem executed_sentence_is_not_provable :
    ¬ Nonempty
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticGodelExecution.witness.production.sentence) :=
  heytingArithmeticGodelNotProvable

theorem executed_negation_is_not_provable :
    ¬ Nonempty
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        (heytingArithmeticNegationContract.negate
          heytingArithmeticGodelExecution.witness.production.sentence)) :=
  heytingArithmeticNegatedGodelNotProvable

theorem executed_sentence_is_propositionally_undecidable :
    ¬ (
      Nonempty
        (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          heytingArithmeticGodelExecution.witness.production.sentence) ∨
      Nonempty
        (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          (heytingArithmeticNegationContract.negate
            heytingArithmeticGodelExecution.witness.production.sentence))) :=
  heytingArithmeticGodelPropositionallyUndecidable

def sentence_unprovability_cannot_produce_negated_proof_to_empty
    (producer :
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          heytingArithmeticGodelExecution.witness.production.sentence → Empty) →
        heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          (heytingArithmeticNegationContract.negate
            heytingArithmeticGodelExecution.witness.production.sentence)) : Empty :=
  heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejectedToEmpty
    producer

theorem sentence_unprovability_cannot_produce_negated_proof
    (producer :
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          heytingArithmeticGodelExecution.witness.production.sentence → Empty) →
        heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          (heytingArithmeticNegationContract.negate
            heytingArithmeticGodelExecution.witness.production.sentence)) : False :=
  heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejected producer

def negated_unprovability_cannot_produce_sentence_proof_to_empty
    (producer :
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          (heytingArithmeticNegationContract.negate
            heytingArithmeticGodelExecution.witness.production.sentence) → Empty) →
        heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          heytingArithmeticGodelExecution.witness.production.sentence) : Empty :=
  heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejectedToEmpty
    producer

theorem negated_unprovability_cannot_produce_sentence_proof
    (producer :
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          (heytingArithmeticNegationContract.negate
            heytingArithmeticGodelExecution.witness.production.sentence) → Empty) →
        heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          heytingArithmeticGodelExecution.witness.production.sentence) : False :=
  heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejected producer

def left_decision_branch_reaches_empty
    (proof :
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticGodelExecution.witness.production.sentence) : Empty :=
  heytingArithmeticGodelDecisionRejectedToEmpty (.inl proof)

def right_decision_branch_reaches_empty
    (proof :
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        (heytingArithmeticNegationContract.negate
          heytingArithmeticGodelExecution.witness.production.sentence)) : Empty :=
  heytingArithmeticGodelDecisionRejectedToEmpty (.inr proof)

def positive_syntactic_completeness_reaches_empty
    (completeness :
      GodelPositiveSyntacticCompleteness
        heytingArithmeticEffectiveGodelSystem.toGodelSyntax
        heytingArithmeticNegationContract) : Empty :=
  heytingArithmeticPositiveSyntacticCompletenessRejectedToEmpty completeness

theorem positive_syntactic_completeness_is_rejected
    (completeness :
      GodelPositiveSyntacticCompleteness
        heytingArithmeticEffectiveGodelSystem.toGodelSyntax
        heytingArithmeticNegationContract) : False :=
  heytingArithmeticPositiveSyntacticCompletenessRejected completeness

theorem propositional_syntactic_completeness_is_rejected :
    ¬ GodelPropositionalSyntacticCompleteness
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax
      heytingArithmeticNegationContract :=
  heytingArithmeticPropositionalSyntacticCompletenessRejected

def explicit_admission_reaches_empty
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : Empty :=
  rejectGodelExplicitAdmissionViaUndecidabilityToEmpty
    heytingArithmeticNegationContract
    heytingArithmeticGodelUndecidability
    admission

def implicit_admission_reaches_empty
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : Empty :=
  rejectGodelImplicitAdmissionViaUndecidabilityToEmpty
    heytingArithmeticNegationContract
    heytingArithmeticGodelUndecidability
    admission

/-- The final package retains the producer in the explicit indexed type. -/
def packaged_explicit_admission_produces_decision
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) :
    RoutedExecutedGodelDecision
      heytingArithmeticGodelExecution.witness
      heytingArithmeticAffirmativeUndecidability.negation .explicit :=
  heytingArithmeticAffirmativeUndecidability.explicitAdmissionDecision admission

/-- The final package retains the producer in the implicit indexed type. -/
def packaged_implicit_admission_produces_decision
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) :
    RoutedExecutedGodelDecision
      heytingArithmeticGodelExecution.witness
      heytingArithmeticAffirmativeUndecidability.negation .implicit :=
  heytingArithmeticAffirmativeUndecidability.implicitAdmissionDecision admission

/-- The packaged explicit decision is consumed before the terminal proposition. -/
def packaged_explicit_admission_reaches_empty
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : Empty :=
  heytingArithmeticAffirmativeUndecidability.explicitAdmissionRejectedToEmpty
    admission

/-- The packaged implicit decision is consumed before the terminal proposition. -/
def packaged_implicit_admission_reaches_empty
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : Empty :=
  heytingArithmeticAffirmativeUndecidability.implicitAdmissionRejectedToEmpty
    admission

theorem explicit_admission_is_rejected
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : False :=
  heytingArithmeticAffirmativeUndecidability.explicitAdmissionRejected admission

theorem implicit_admission_is_rejected
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : False :=
  heytingArithmeticAffirmativeUndecidability.implicitAdmissionRejected admission

def complete_certificate : HeytingArithmeticAffirmativeUndecidability :=
  heytingArithmeticAffirmativeUndecidability

end ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.negation_raw_is_exact
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.negation_models_is_exact
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.exact_negation_forward
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.exact_negation_backward
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.executed_sentence_is_not_provable
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.executed_negation_is_not_provable
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.executed_sentence_is_propositionally_undecidable
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.sentence_unprovability_cannot_produce_negated_proof_to_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.sentence_unprovability_cannot_produce_negated_proof
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.negated_unprovability_cannot_produce_sentence_proof_to_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.negated_unprovability_cannot_produce_sentence_proof
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.left_decision_branch_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.right_decision_branch_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.positive_syntactic_completeness_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.positive_syntactic_completeness_is_rejected
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.propositional_syntactic_completeness_is_rejected
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.explicit_admission_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.implicit_admission_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.packaged_explicit_admission_produces_decision
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.packaged_implicit_admission_produces_decision
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.packaged_explicit_admission_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.packaged_implicit_admission_reaches_empty
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.explicit_admission_is_rejected
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.implicit_admission_is_rejected
#print axioms ConstitutiveCircularity.Tests.Godel.HeytingArithmeticGodelUndecidabilityRegression.complete_certificate
/- AXIOM_AUDIT_END -/
