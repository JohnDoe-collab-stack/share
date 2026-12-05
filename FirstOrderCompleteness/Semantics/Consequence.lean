import FirstOrderCompleteness.Semantics.Evaluation

/-!
# Theories and Tarski consequence

A theory is a positive family of axiom witnesses.  Semantic consequence
quantifies over every model in the fixed carrier universe and consumes a proof
that the same model satisfies every witnessed axiom.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation uTheory uCarrier

/-- A positively presented first-order theory. -/
abbrev Theory
    (L : Signature.{uFunction, uRelation}) :=
  Sentence L → Type uTheory

namespace TarskiStructure

/-- A model satisfies a positive theory when every witnessed axiom is true in
    that same model. -/
def SatisfiesTheory
    {L : Signature.{uFunction, uRelation}}
    (model : TarskiStructure.{uFunction, uRelation, uCarrier} L)
    (T : Theory.{uFunction, uRelation, uTheory} L) : Prop :=
  ∀ {sentence : Sentence L}, T sentence → model.Satisfies sentence

end TarskiStructure

/-- Tarski consequence: every model of `T` satisfies `sentence`. -/
def TarskiConsequence
    {L : Signature.{uFunction, uRelation}}
    (T : Theory.{uFunction, uRelation, uTheory} L)
    (sentence : Sentence L) : Prop :=
  ∀ (model : TarskiStructure.{uFunction, uRelation, uCarrier} L),
    model.SatisfiesTheory T → model.Satisfies sentence

/-- Positive `Type`-level envelope of exactly the same semantic consequence. -/
structure TarskiConsequenceEvidence
    {L : Signature.{uFunction, uRelation}}
    (T : Theory.{uFunction, uRelation, uTheory} L)
    (sentence : Sentence L) : Type (max uFunction uRelation uTheory uCarrier) where
  evidence : TarskiConsequence.{uFunction, uRelation, uTheory, uCarrier} T sentence

namespace TarskiConsequenceEvidence

/-- Project positive evidence to the proposition it stores. -/
theorem toProposition
    {L : Signature.{uFunction, uRelation}}
    {T : Theory.{uFunction, uRelation, uTheory} L}
    {sentence : Sentence L}
    (semantic :
      TarskiConsequenceEvidence.{uFunction, uRelation, uTheory, uCarrier}
        T sentence) :
    TarskiConsequence.{uFunction, uRelation, uTheory, uCarrier} T sentence :=
  semantic.evidence

/-- Store a semantic consequence as positive evidence without choosing any
    additional object. -/
def ofProposition
    {L : Signature.{uFunction, uRelation}}
    {T : Theory.{uFunction, uRelation, uTheory} L}
    {sentence : Sentence L}
    (semantic :
      TarskiConsequence.{uFunction, uRelation, uTheory, uCarrier} T sentence) :
    TarskiConsequenceEvidence.{uFunction, uRelation, uTheory, uCarrier}
      T sentence :=
  ⟨semantic⟩

end TarskiConsequenceEvidence

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Theory
#print axioms FirstOrderCompleteness.TarskiStructure.SatisfiesTheory
#print axioms FirstOrderCompleteness.TarskiConsequence
#print axioms FirstOrderCompleteness.TarskiConsequenceEvidence
#print axioms FirstOrderCompleteness.TarskiConsequenceEvidence.toProposition
#print axioms FirstOrderCompleteness.TarskiConsequenceEvidence.ofProposition
/- AXIOM_AUDIT_END -/
