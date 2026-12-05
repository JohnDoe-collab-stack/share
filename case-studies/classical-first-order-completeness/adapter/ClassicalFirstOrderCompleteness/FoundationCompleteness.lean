import CompletenessTotalization.RelationalTotalization
import CompletenessTotalization.ConstitutedRelationalTotalization
import Foundation.FirstOrder.Completeness.CounterModel

/-!
# Pinned external instance of Gödel completeness

This adapter consumes the general first-order completeness theorem proved in
the pinned Foundation dependency.  Its semantic pole is Foundation's ordinary
Tarski consequence over nonempty structures; its syntactic pole is the
positive finite `Theory.Proof` object.  The two remain distinct throughout.
-/

set_option autoImplicit false
set_option linter.defProp false

namespace FirstOrderCompleteness.ExternalClassical.FoundationBoundary

universe u

abbrev FoundationLanguage := FFL.FirstOrder.Language

abbrev FoundationSentence (L : FoundationLanguage.{u}) :=
  FFL.FirstOrder.Sentence L

abbrev FoundationTheory (L : FoundationLanguage.{u}) :=
  FFL.FirstOrder.Theory L

abbrev FoundationDerivation
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) :=
  FFL.FirstOrder.Theory.Proof T sentence

/-- Proposition-level derivability is only the `Nonempty` projection of the
    positive Foundation proof object. -/
def FoundationProvable
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) : Prop :=
  Nonempty (FoundationDerivation T sentence)

/-- Ordinary Tarski consequence in the pinned complete first-order engine. -/
abbrev FoundationTarskiConsequence
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) :=
  FFL.FirstOrder.Consequence T sentence

/-- Positive envelope of the exact semantic consequence. -/
structure FoundationTarskiConsequenceEvidence
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) : Type u where
  evidence : FoundationTarskiConsequence T sentence

/-- Correction for the pinned general first-order calculus. -/
theorem foundationFirstOrderSoundness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L} :
    FoundationProvable T sentence →
      FoundationTarskiConsequence T sentence :=
  FFL.FirstOrder.Theory.Proof.complete_iff.mpr

/-- Gödel completeness for arbitrary signatures and theories in the pinned
    general first-order calculus. -/
theorem foundationFirstOrderCompleteness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L} :
    FoundationTarskiConsequence T sentence →
      FoundationProvable T sentence :=
  FFL.FirstOrder.Theory.Proof.complete_iff.mp

/-- Exact bidirectional correspondence, with syntax and semantics retained as
    separate predicates. -/
theorem foundationFirstOrderExact
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L} :
    FoundationProvable T sentence ↔
      FoundationTarskiConsequence T sentence :=
  ⟨foundationFirstOrderSoundness, foundationFirstOrderCompleteness⟩

/-! These public names are assembled before the relational interface.  The
    correspondence below consumes `firstOrderExact`; it is not reconstructed
    independently from Foundation's theorem. -/

theorem firstOrderSoundness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L} :
    FoundationProvable T sentence →
      FoundationTarskiConsequence T sentence :=
  foundationFirstOrderSoundness

theorem firstOrderCompleteness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L} :
    FoundationTarskiConsequence T sentence →
      FoundationProvable T sentence :=
  foundationFirstOrderCompleteness

theorem firstOrderExact
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L} :
    FoundationProvable T sentence ↔
      FoundationTarskiConsequence T sentence :=
  ⟨firstOrderSoundness, firstOrderCompleteness⟩

/-- The semantic regime used to instantiate the local relational interface. -/
def foundationSemanticRegime
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :
    CompletenessTotalization.SemanticRegime (FoundationSentence L) :=
  { Holds := FoundationTarskiConsequence T }

/-- The real first-order exact correspondence as an instance of the existing
    local interface. -/
def foundationFirstOrderExactCorrespondence
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :
    CompletenessTotalization.ExactLogicalCorrespondence
      (FoundationSentence L)
      (FoundationProvable T)
      (foundationSemanticRegime L T) :=
  { sound := firstOrderExact.mp
    complete := firstOrderExact.mpr }

/-- The exact correspondence is retained as the sole constitutive source of
    the Foundation totalization. -/
def foundationFirstOrderConstitutedTotalization
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :
    CompletenessTotalization.ConstitutedRelationalTotalization
      (FoundationSentence L)
      (FoundationProvable T)
      (foundationSemanticRegime L T) :=
  { correspondence := foundationFirstOrderExactCorrespondence L T }

/-- Relational totalization is computed strictly after, and only from, the
    retained exact correspondence. -/
def foundationFirstOrderRelationalTotalization
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :
    CompletenessTotalization.CompleteRelationalTotalization
      (FoundationSentence L)
      (FoundationProvable T)
      (foundationSemanticRegime L T) :=
  (foundationFirstOrderConstitutedTotalization L T).asTotalization

/-- A positive proof object produces positive semantic evidence. -/
def externalFoundationFirstOrderSoundnessWitness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (derivation : FoundationDerivation T sentence) :
    FoundationTarskiConsequenceEvidence T sentence :=
  ⟨foundationFirstOrderSoundness ⟨derivation⟩⟩

/-- The external classical boundary selects the proof object produced by the
    general completeness theorem. -/
noncomputable def externalFoundationFirstOrderCompletenessWitness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (semantic : FoundationTarskiConsequenceEvidence T sentence) :
    FoundationDerivation T sentence :=
  Classical.choice (foundationFirstOrderCompleteness semantic.evidence)

/-- Both positive directions are stored only after they have independently
    been constructed. -/
structure ExternalFoundationFirstOrderExactEvidence
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) : Type (u + 1) where
  soundWitness :
    {sentence : FoundationSentence L} →
      FoundationDerivation T sentence →
        FoundationTarskiConsequenceEvidence T sentence
  completeWitness :
    {sentence : FoundationSentence L} →
      FoundationTarskiConsequenceEvidence T sentence →
        FoundationDerivation T sentence

/-- Positive exact evidence assembled from the two preceding witnesses. -/
noncomputable def externalFoundationFirstOrderExactEvidence
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :
    ExternalFoundationFirstOrderExactEvidence L T :=
  { soundWitness := externalFoundationFirstOrderSoundnessWitness
    completeWitness := externalFoundationFirstOrderCompletenessWitness }

/-- Either positive pole may be supplied to the non-contracting external
    totalization. -/
inductive ExternalFoundationRelationalInput
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) : Type u where
  | fromDerivation :
      FoundationDerivation T sentence →
        ExternalFoundationRelationalInput T sentence
  | fromSemantics :
      FoundationTarskiConsequenceEvidence T sentence →
        ExternalFoundationRelationalInput T sentence

/-- The positive output retains both poles and their distinct types. -/
structure ExternalFoundationRelationalEvidence
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) : Type u where
  derivation : FoundationDerivation T sentence
  semantic : FoundationTarskiConsequenceEvidence T sentence

/-- Positive relational totalization derived from exact evidence, never used
    to manufacture either direction. -/
noncomputable def externalFoundationFirstOrderRelationalTotalization
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (input : ExternalFoundationRelationalInput T sentence) :
    ExternalFoundationRelationalEvidence T sentence :=
  let exact := externalFoundationFirstOrderExactEvidence L T
  match input with
  | .fromDerivation derivation =>
      { derivation := derivation
        semantic := exact.soundWitness derivation }
  | .fromSemantics semantic =>
      { derivation := exact.completeWitness semantic
        semantic := semantic }

/-! The following terminal names complete the public vocabulary used by the
    project plan.  They are definitionally the Foundation-backed declarations
    above; no parallel proof is introduced. -/

def firstOrderExactCorrespondence
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :=
  foundationFirstOrderExactCorrespondence L T

def firstOrderRelationalTotalization
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :=
  foundationFirstOrderRelationalTotalization L T

def externalFirstOrderSoundnessWitness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (derivation : FoundationDerivation T sentence) :=
  externalFoundationFirstOrderSoundnessWitness derivation

noncomputable def externalFirstOrderCompletenessWitness
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (semantic : FoundationTarskiConsequenceEvidence T sentence) :=
  externalFoundationFirstOrderCompletenessWitness semantic

abbrev ExternalFirstOrderExactEvidence :=
  ExternalFoundationFirstOrderExactEvidence

noncomputable def externalFirstOrderExactEvidence
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L) :=
  externalFoundationFirstOrderExactEvidence L T

abbrev ExternalFirstOrderRelationalInput
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) :=
  ExternalFoundationRelationalInput T sentence

abbrev ExternalFirstOrderRelationalEvidence
    {L : FoundationLanguage.{u}}
    (T : FoundationTheory L)
    (sentence : FoundationSentence L) :=
  ExternalFoundationRelationalEvidence T sentence

noncomputable def externalFirstOrderRelationalTotalization
    {L : FoundationLanguage.{u}}
    {T : FoundationTheory L}
    {sentence : FoundationSentence L}
    (input : ExternalFirstOrderRelationalInput T sentence) :=
  externalFoundationFirstOrderRelationalTotalization input

end FirstOrderCompleteness.ExternalClassical.FoundationBoundary

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationLanguage
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationSentence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationTheory
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationDerivation
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationProvable
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationTarskiConsequence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationTarskiConsequenceEvidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.FoundationTarskiConsequenceEvidence.evidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderSoundness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderCompleteness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderExact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationSemanticRegime
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderExactCorrespondence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderConstitutedTotalization
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderRelationalTotalization
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFoundationFirstOrderSoundnessWitness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFoundationFirstOrderCompletenessWitness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationFirstOrderExactEvidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationFirstOrderExactEvidence.soundWitness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationFirstOrderExactEvidence.completeWitness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFoundationFirstOrderExactEvidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationRelationalInput
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationRelationalEvidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationRelationalEvidence.derivation
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFoundationRelationalEvidence.semantic
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFoundationFirstOrderRelationalTotalization
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderSoundness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderCompleteness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderExact
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderExactCorrespondence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderRelationalTotalization
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderSoundnessWitness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderCompletenessWitness
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFirstOrderExactEvidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderExactEvidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFirstOrderRelationalInput
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.ExternalFirstOrderRelationalEvidence
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.externalFirstOrderRelationalTotalization
/- AXIOM_AUDIT_END -/
