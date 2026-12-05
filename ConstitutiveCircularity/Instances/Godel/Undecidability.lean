import ConstitutiveCircularity.Continuation.DirectedIncompatibility
import ConstitutiveCircularity.Instances.Godel.Diagonal

/-!
# Constructive bilateral Gödel undecidability

This module adds an exact negation contract downstream of the generic
diagonal production.  It keeps positive decisions in `Type` and exposes the
usual propositional statements only as terminal consequences.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Instances.Godel

/-- Exact semantic negation for a diagonal syntax and interpretation. -/
structure GodelNegationContract
    (coding : GodelDiagonalSyntax)
    {unprovabilityFormula : coding.UnaryFormula}
    (interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula) where
  negate : coding.Sentence → coding.Sentence
  truthExact :
    (sentence : coding.Sentence) →
      ConstitutiveSearch.ContinuationSignatures.BilateralNegationCertificate
        (interpretation.Truth (negate sentence))
        (interpretation.Truth sentence)

/-- Reject simultaneous truth of a sentence and its exact negation. -/
def GodelNegationContract.rejectTruthPair
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (negation : GodelNegationContract coding interpretation)
    (sentence : coding.Sentence) :
    interpretation.Truth (negation.negate sentence) →
      interpretation.Truth sentence → Empty :=
  (negation.truthExact sentence).forward

/-- Construct truth of the exact negation from a rejection of truth. -/
def GodelNegationContract.negatedTruthOfTruthRejection
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (negation : GodelNegationContract coding interpretation)
    (sentence : coding.Sentence) :
    (interpretation.Truth sentence → Empty) →
      interpretation.Truth (negation.negate sentence) :=
  (negation.truthExact sentence).backward

/-- A positive decision for the sentence produced by an executed witness. -/
abbrev ExecutedGodelDecision
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation)
    (negation : GodelNegationContract coding interpretation) : Type _ :=
  Sum
    (coding.Proof witness.production.sentence)
    (coding.Proof (negation.negate witness.production.sentence))

/-- Positive syntactic completeness for every sentence. -/
abbrev GodelPositiveSyntacticCompleteness
    (coding : GodelDiagonalSyntax)
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (negation : GodelNegationContract coding interpretation) : Type _ :=
  (sentence : coding.Sentence) →
    Sum
      (coding.Proof sentence)
      (coding.Proof (negation.negate sentence))

/-- The usual propositional formulation of syntactic completeness. -/
abbrev GodelPropositionalSyntacticCompleteness
    (coding : GodelDiagonalSyntax)
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (negation : GodelNegationContract coding interpretation) : Prop :=
  ∀ sentence : coding.Sentence,
    Nonempty (coding.Proof sentence) ∨
      Nonempty (coding.Proof (negation.negate sentence))

/-- Both proof branches for the executed Gödel sentence are impossible. -/
structure ExecutedGodelUndecidabilityCertificate
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation)
    (negation : GodelNegationContract coding interpretation) where
  sentenceUnprovable : coding.Proof witness.production.sentence → Empty
  negatedSentenceUnprovable :
    coding.Proof (negation.negate witness.production.sentence) → Empty

/-- Construct bilateral undecidability from the existing executed witness. -/
def executedGodelUndecidabilityCertificate
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation)
    (negation : GodelNegationContract coding interpretation) :
    ExecutedGodelUndecidabilityCertificate witness negation :=
  { sentenceUnprovable := witness.unprovable
    negatedSentenceUnprovable := fun proof =>
      negation.rejectTruthPair witness.production.sentence
        (interpretation.proofSound proof) witness.trueWitness }

/-- Reject any producer that turns the constituted unprovability of the
    executed sentence into a proof of its exact negation. -/
def ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovabilityToEmpty
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ((coding.Proof witness.production.sentence → Empty) →
      coding.Proof
        (negation.negate witness.production.sentence)) → Empty :=
  fun producer =>
    certificate.negatedSentenceUnprovable
      (producer certificate.sentenceUnprovable)

/-- The same rejected producer entails `False` only after producing `Empty`. -/
theorem ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovability
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ((coding.Proof witness.production.sentence → Empty) →
      coding.Proof
        (negation.negate witness.production.sentence)) → False :=
  fun producer => Empty.elim
    (certificate.rejectNegatedSentenceProofFromSentenceUnprovabilityToEmpty
      producer)

/-- Reject any producer that turns the constituted unprovability of the exact
    negation into a proof of the executed sentence. -/
def ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovabilityToEmpty
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ((coding.Proof
        (negation.negate witness.production.sentence) → Empty) →
      coding.Proof witness.production.sentence) → Empty :=
  fun producer =>
    certificate.sentenceUnprovable
      (producer certificate.negatedSentenceUnprovable)

/-- The dual rejected producer entails `False` only after producing `Empty`. -/
theorem ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovability
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ((coding.Proof
        (negation.negate witness.production.sentence) → Empty) →
      coding.Proof witness.production.sentence) → False :=
  fun producer => Empty.elim
    (certificate.rejectSentenceProofFromNegatedSentenceUnprovabilityToEmpty
      producer)

/-- The executed sentence has no proof witness. -/
theorem ExecutedGodelUndecidabilityCertificate.sentenceNotProvable
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ¬ Nonempty (coding.Proof witness.production.sentence) := by
  intro proof
  exact Nonempty.elim proof
    (fun value => Empty.elim (certificate.sentenceUnprovable value))

/-- The exact negation of the executed sentence has no proof witness. -/
theorem ExecutedGodelUndecidabilityCertificate.negatedSentenceNotProvable
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ¬ Nonempty
      (coding.Proof (negation.negate witness.production.sentence)) := by
  intro proof
  exact Nonempty.elim proof
    (fun value => Empty.elim (certificate.negatedSentenceUnprovable value))

/-- The standard propositional disjunction of the two branches is rejected. -/
theorem ExecutedGodelUndecidabilityCertificate.rejectPropositionalDecision
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ¬ (
      Nonempty (coding.Proof witness.production.sentence) ∨
      Nonempty
        (coding.Proof (negation.negate witness.production.sentence))) := by
  intro decision
  cases decision with
  | inl proof => exact certificate.sentenceNotProvable proof
  | inr proof => exact certificate.negatedSentenceNotProvable proof

/-- Eliminate a positive decision by consuming the branch it contains. -/
def ExecutedGodelUndecidabilityCertificate.rejectDecisionToEmpty
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ExecutedGodelDecision witness negation → Empty
  | .inl proof => certificate.sentenceUnprovable proof
  | .inr proof => certificate.negatedSentenceUnprovable proof

/-- A positive decision entails `False`. -/
theorem ExecutedGodelUndecidabilityCertificate.rejectDecision
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ExecutedGodelDecision witness negation → False :=
  fun decision => Empty.elim (certificate.rejectDecisionToEmpty decision)

/-- Positive completeness yields a rejected decision at the executed sentence. -/
def ExecutedGodelUndecidabilityCertificate.rejectPositiveSyntacticCompletenessToEmpty
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    GodelPositiveSyntacticCompleteness coding negation → Empty :=
  fun completeness =>
    certificate.rejectDecisionToEmpty
      (completeness witness.production.sentence)

/-- Positive syntactic completeness entails `False`. -/
theorem ExecutedGodelUndecidabilityCertificate.rejectPositiveSyntacticCompleteness
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    GodelPositiveSyntacticCompleteness coding negation → False :=
  fun completeness => Empty.elim
    (certificate.rejectPositiveSyntacticCompletenessToEmpty completeness)

/-- The standard propositional form of syntactic completeness is false. -/
theorem ExecutedGodelUndecidabilityCertificate.rejectPropositionalSyntacticCompleteness
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    (certificate :
      ExecutedGodelUndecidabilityCertificate witness negation) :
    ¬ GodelPropositionalSyntacticCompleteness coding negation := by
  intro completeness
  exact certificate.rejectPropositionalDecision
    (completeness witness.production.sentence)

end ConstitutiveCircularity.Instances.Godel

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.GodelNegationContract
#print axioms ConstitutiveCircularity.Instances.Godel.GodelNegationContract.rejectTruthPair
#print axioms ConstitutiveCircularity.Instances.Godel.GodelNegationContract.negatedTruthOfTruthRejection
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelDecision
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPositiveSyntacticCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.GodelPropositionalSyntacticCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate
#print axioms ConstitutiveCircularity.Instances.Godel.executedGodelUndecidabilityCertificate
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovabilityToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovability
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovabilityToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovability
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.sentenceNotProvable
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.negatedSentenceNotProvable
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectPropositionalDecision
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectDecisionToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectDecision
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectPositiveSyntacticCompletenessToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectPositiveSyntacticCompleteness
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectPropositionalSyntacticCompleteness
/- AXIOM_AUDIT_END -/
