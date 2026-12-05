import ConstitutiveCircularity.Instances.Godel.AffirmativeUndecidability
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Godel
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Negation

/-!
# Bilateral Gödel undecidability for Heyting arithmetic

The standard-sound HA instance supplies exact object-language negation.  The
same executed sentence, truth witness and checked proof semantics are then
assembled with the generic bilateral certificate and the earlier affirmative
perimetral construction.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Instances.Godel
namespace HeytingArithmetic

/-- Exact semantic negation for the standard-sound HA interpretation. -/
def heytingArithmeticNegationContract :
    GodelNegationContract
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax
      heytingArithmeticEffectiveGodelSystem.toGodelInterpretation :=
  { negate := Sentence.neg
    truthExact := fun sentence =>
      { forward := fun negatedTruth truth => by
          rcases negatedTruth with ⟨negatedModels⟩
          rcases truth with ⟨models⟩
          exact False.elim
            (Sentence.neg_models_forward sentence negatedModels models)
        backward := fun rejectTruth =>
          ⟨Sentence.neg_models_backward sentence (fun models =>
            Empty.elim (rejectTruth ⟨models⟩))⟩ } }

/-- Bilateral undecidability of the already executed HA Gödel sentence. -/
def heytingArithmeticGodelUndecidability :
    ExecutedGodelUndecidabilityCertificate
      heytingArithmeticGodelExecution.witness
      heytingArithmeticNegationContract :=
  executedGodelUndecidabilityCertificate
    heytingArithmeticGodelExecution.witness
    heytingArithmeticNegationContract

/-- No producer can turn the HA certificate of unprovability of `G` into a
    checked proof of its exact negation. -/
def heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejectedToEmpty :
    ((heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticGodelExecution.witness.production.sentence → Empty) →
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        (heytingArithmeticNegationContract.negate
          heytingArithmeticGodelExecution.witness.production.sentence)) → Empty :=
  fun producer =>
    ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovabilityToEmpty
      heytingArithmeticGodelUndecidability producer

/-- The rejected HA producer entails `False` only after producing `Empty`. -/
theorem heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejected :
    ((heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticGodelExecution.witness.production.sentence → Empty) →
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        (heytingArithmeticNegationContract.negate
          heytingArithmeticGodelExecution.witness.production.sentence)) → False :=
  fun producer => Empty.elim
    (heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejectedToEmpty
      producer)

/-- No producer can turn the HA certificate of unprovability of `¬G` into a
    checked proof of `G`. -/
def heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejectedToEmpty :
    ((heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        (heytingArithmeticNegationContract.negate
          heytingArithmeticGodelExecution.witness.production.sentence) → Empty) →
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticGodelExecution.witness.production.sentence) → Empty :=
  fun producer =>
    ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovabilityToEmpty
      heytingArithmeticGodelUndecidability producer

/-- The dual rejected HA producer entails `False` only after `Empty`. -/
theorem heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejected :
    ((heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        (heytingArithmeticNegationContract.negate
          heytingArithmeticGodelExecution.witness.production.sentence) → Empty) →
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticGodelExecution.witness.production.sentence) → False :=
  fun producer => Empty.elim
    (heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejectedToEmpty
      producer)

/-- The executed HA Gödel sentence is not provable. -/
theorem heytingArithmeticGodelNotProvable :
    ¬ Nonempty
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        heytingArithmeticGodelExecution.witness.production.sentence) :=
  heytingArithmeticGodelUndecidability.sentenceNotProvable

/-- The exact negation of the executed HA Gödel sentence is not provable. -/
theorem heytingArithmeticNegatedGodelNotProvable :
    ¬ Nonempty
      (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
        (heytingArithmeticNegationContract.negate
          heytingArithmeticGodelExecution.witness.production.sentence)) :=
  heytingArithmeticGodelUndecidability.negatedSentenceNotProvable

/-- Neither proof branch exists in the standard propositional formulation. -/
theorem heytingArithmeticGodelPropositionallyUndecidable :
    ¬ (
      Nonempty
        (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          heytingArithmeticGodelExecution.witness.production.sentence) ∨
      Nonempty
        (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          (heytingArithmeticNegationContract.negate
            heytingArithmeticGodelExecution.witness.production.sentence))) :=
  heytingArithmeticGodelUndecidability.rejectPropositionalDecision

/-- A positive decision for the executed HA sentence yields `Empty`. -/
def heytingArithmeticGodelDecisionRejectedToEmpty :
    ExecutedGodelDecision
      heytingArithmeticGodelExecution.witness
      heytingArithmeticNegationContract → Empty :=
  heytingArithmeticGodelUndecidability.rejectDecisionToEmpty

/-- A positive decision for the executed HA sentence entails `False`. -/
theorem heytingArithmeticGodelDecisionRejected :
    ExecutedGodelDecision
      heytingArithmeticGodelExecution.witness
      heytingArithmeticNegationContract → False :=
  heytingArithmeticGodelUndecidability.rejectDecision

/-- Positive syntactic completeness for HA yields `Empty` at the Gödel sentence. -/
def heytingArithmeticPositiveSyntacticCompletenessRejectedToEmpty :
    GodelPositiveSyntacticCompleteness
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax
      heytingArithmeticNegationContract → Empty :=
  heytingArithmeticGodelUndecidability.rejectPositiveSyntacticCompletenessToEmpty

/-- Positive syntactic completeness for HA entails `False`. -/
theorem heytingArithmeticPositiveSyntacticCompletenessRejected :
    GodelPositiveSyntacticCompleteness
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax
      heytingArithmeticNegationContract → False :=
  heytingArithmeticGodelUndecidability.rejectPositiveSyntacticCompleteness

/-- Standard propositional syntactic completeness for HA is rejected. -/
theorem heytingArithmeticPropositionalSyntacticCompletenessRejected :
    ¬ GodelPropositionalSyntacticCompleteness
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax
      heytingArithmeticNegationContract :=
  heytingArithmeticGodelUndecidability.rejectPropositionalSyntacticCompleteness

/--
The earlier affirmative construction and the bilateral undecidability results
indexed by the same executed HA witness.
-/
structure HeytingArithmeticAffirmativeUndecidability where
  negation :
    GodelNegationContract
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax
      heytingArithmeticEffectiveGodelSystem.toGodelInterpretation
  undecidability :
    ExecutedGodelUndecidabilityCertificate
      heytingArithmeticGodelExecution.witness negation
  affirmative :
    GodelAffirmativeConstitution heytingArithmeticGodelExecution
  positiveDecisionRejected :
    ExecutedGodelDecision
      heytingArithmeticGodelExecution.witness negation → False
  propositionalDecisionRejected :
    ¬ (
      Nonempty
        (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          heytingArithmeticGodelExecution.witness.production.sentence) ∨
      Nonempty
        (heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
          (negation.negate
            heytingArithmeticGodelExecution.witness.production.sentence)))
  positiveSyntacticCompletenessRejected :
    GodelPositiveSyntacticCompleteness
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax negation → False
  propositionalSyntacticCompletenessRejected :
    ¬ GodelPropositionalSyntacticCompleteness
      heytingArithmeticEffectiveGodelSystem.toGodelSyntax negation
  explicitAdmissionDecision :
    GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution →
      RoutedExecutedGodelDecision
        heytingArithmeticGodelExecution.witness negation .explicit
  implicitAdmissionDecision :
    GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution →
      RoutedExecutedGodelDecision
        heytingArithmeticGodelExecution.witness negation .implicit

/-- The complete HA affirmative-undecidability certificate. -/
def heytingArithmeticAffirmativeUndecidability :
    HeytingArithmeticAffirmativeUndecidability :=
  { negation := heytingArithmeticNegationContract
    undecidability := heytingArithmeticGodelUndecidability
    affirmative := heytingArithmeticAffirmativeConstitution
    positiveDecisionRejected :=
      heytingArithmeticGodelUndecidability.rejectDecision
    propositionalDecisionRejected :=
      heytingArithmeticGodelUndecidability.rejectPropositionalDecision
    positiveSyntacticCompletenessRejected :=
      heytingArithmeticGodelUndecidability.rejectPositiveSyntacticCompleteness
    propositionalSyntacticCompletenessRejected :=
      heytingArithmeticGodelUndecidability.rejectPropositionalSyntacticCompleteness
    explicitAdmissionDecision :=
      godelExplicitAdmissionToDecision heytingArithmeticNegationContract
    implicitAdmissionDecision :=
      godelImplicitAdmissionToDecision heytingArithmeticNegationContract }

/-- Consume the packaged explicit decision route to reach `Empty`. -/
def HeytingArithmeticAffirmativeUndecidability.explicitAdmissionRejectedToEmpty
    (certificate : HeytingArithmeticAffirmativeUndecidability)
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : Empty :=
  certificate.undecidability.rejectDecisionToEmpty
    (certificate.explicitAdmissionDecision admission).toDecision

/-- Consume the packaged implicit decision route to reach `Empty`. -/
def HeytingArithmeticAffirmativeUndecidability.implicitAdmissionRejectedToEmpty
    (certificate : HeytingArithmeticAffirmativeUndecidability)
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : Empty :=
  certificate.undecidability.rejectDecisionToEmpty
    (certificate.implicitAdmissionDecision admission).toDecision

/-- The packaged explicit route entails `False` only after producing `Empty`. -/
theorem HeytingArithmeticAffirmativeUndecidability.explicitAdmissionRejected
    (certificate : HeytingArithmeticAffirmativeUndecidability)
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : False :=
  Empty.elim (certificate.explicitAdmissionRejectedToEmpty admission)

/-- The packaged implicit route entails `False` only after producing `Empty`. -/
theorem HeytingArithmeticAffirmativeUndecidability.implicitAdmissionRejected
    (certificate : HeytingArithmeticAffirmativeUndecidability)
    (admission :
      GodelPositiveSameRegimeAdmission heytingArithmeticGodelExecution) : False :=
  Empty.elim (certificate.implicitAdmissionRejectedToEmpty admission)

end HeytingArithmetic
end ConstitutiveCircularity.Instances.Godel

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticNegationContract
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelUndecidability
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejected
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejected
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelNotProvable
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticNegatedGodelNotProvable
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelPropositionallyUndecidable
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelDecisionRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelDecisionRejected
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticPositiveSyntacticCompletenessRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticPositiveSyntacticCompletenessRejected
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticPropositionalSyntacticCompletenessRejected
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticAffirmativeUndecidability
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.explicitAdmissionRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.implicitAdmissionRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.explicitAdmissionRejected
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.implicitAdmissionRejected
/- AXIOM_AUDIT_END -/
