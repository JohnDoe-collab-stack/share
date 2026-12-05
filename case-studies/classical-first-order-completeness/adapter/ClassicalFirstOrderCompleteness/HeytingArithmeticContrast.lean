import ClassicalFirstOrderCompleteness.GodelContrast
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Godel

/-!
# Terminal Foundation–Heyting arithmetic contrast

This module applies the generic Gödel obstruction to the already executed HA
instance.  The historical HA development remains upstream and unchanged.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness.ExternalClassical.FoundationBoundary

open CompletenessTotalization
open ConstitutiveCircularity.Instances.Godel

universe u

/-- The concrete proof predicate checked by the existing HA machine. -/
abbrev HeytingArithmeticDerivable
    (sentence :
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence) : Prop :=
  Nonempty
    (CheckedSentenceProof
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence.quote
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofCheck
      sentence)

/-- The concrete standard-model truth predicate already used by the HA
    execution, lifted into the relational semantic regime. -/
def heytingArithmeticObstructedRegime :
    SemanticRegime
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence :=
  { Holds := fun sentence =>
      Nonempty
        (ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth
          sentence) }

/-- The sentence is the one already produced by the historical HA execution;
    this terminal module does not reconstruct it. -/
def heytingArithmeticProducedSentence :
    ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence :=
  ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelExecution.witness.production.sentence

/-- The concrete truth witness is projected unchanged from the historical HA
    Gödel witness. -/
def heytingArithmeticProducedTruth :
    ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth
      heytingArithmeticProducedSentence :=
  ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelExecution.witness.trueWitness

/-- The concrete non-provability map is projected unchanged from the same
    historical witness. -/
def heytingArithmeticProducedUnprovability :
    ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
      heytingArithmeticProducedSentence → Empty :=
  ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelExecution.witness.unprovable

/-- The concrete HA boundary exposes the already constituted system, checker,
    truth family, produced sentence, truth witness and non-provability map
    together with the rejection they determine.  Its exactness fields prevent
    any replacement of those objects by extensionally unrelated surrogates. -/
structure HeytingArithmeticRelationalTotalizationRejection : Type 1 where
  system : EffectivelyPresentedSoundGodelSystem
  proofCheck : Nat → Nat → Bool
  truth :
    ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence → Type
  sentence :
    ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence
  trueWitness :
    ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth sentence
  unprovable :
    ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
      sentence → Empty
  rejects :
    CompleteRelationalTotalization
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence
      HeytingArithmeticDerivable
      heytingArithmeticObstructedRegime → False
  system_exact :
    system =
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem
  proofCheck_exact :
    proofCheck =
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofCheck
  truth_exact :
    truth = ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth
  sentence_exact : sentence = heytingArithmeticProducedSentence
  trueWitness_exact :
    cast
        (congrArg
          ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth
          sentence_exact)
        trueWitness =
      heytingArithmeticProducedTruth
  unprovable_exact :
    cast
        (congrArg
          (fun candidate =>
            ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem.toGodelSyntax.Proof
              candidate → Empty)
          sentence_exact)
        unprovable =
      heytingArithmeticProducedUnprovability
  rejects_exact :
    rejects =
      rejectGodelRelationalTotalization
        ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelExecution.witness

/-- The totalization rejected by the concrete HA witness has exactly the
    existing checked-proof and standard-truth poles, and retains every object
    from which that rejection is constituted. -/
def rejectHeytingArithmeticRelationalTotalization :
    HeytingArithmeticRelationalTotalizationRejection :=
  { system :=
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticEffectiveGodelSystem
    proofCheck :=
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haProofCheck
    truth := ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.haTruth
    sentence := heytingArithmeticProducedSentence
    trueWitness := heytingArithmeticProducedTruth
    unprovable := heytingArithmeticProducedUnprovability
    rejects :=
      rejectGodelRelationalTotalization
        ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelExecution.witness
    system_exact := rfl
    proofCheck_exact := rfl
    truth_exact := rfl
    sentence_exact := rfl
    trueWitness_exact := rfl
    unprovable_exact := rfl
    rejects_exact := rfl }

/-- The terminal contrast retains the Foundation exact correspondence and the
    concrete HA obstruction in one provenance-preserving type. -/
def heytingArithmeticConstitutedCompletenessContrast
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :
    ConstitutedRelationalCompletenessContrast
      (FoundationSentence L)
      ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Sentence
      (FoundationProvable T)
      (foundationSemanticRegime L T)
      HeytingArithmeticDerivable
      heytingArithmeticObstructedRegime :=
  { completeCase := foundationFirstOrderConstitutedTotalization L T
    obstructedCase := rejectHeytingArithmeticRelationalTotalization.rejects }

end FirstOrderCompleteness.ExternalClassical.FoundationBoundary

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticDerivable
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticObstructedRegime
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedSentence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedTruth
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticProducedUnprovability
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.system
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.proofCheck
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.truth
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.sentence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.trueWitness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.unprovable
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.rejects
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.system_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.proofCheck_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.truth_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.sentence_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.trueWitness_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.unprovable_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.HeytingArithmeticRelationalTotalizationRejection.rejects_exact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectHeytingArithmeticRelationalTotalization
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticConstitutedCompletenessContrast
/- AXIOM_AUDIT_END -/
