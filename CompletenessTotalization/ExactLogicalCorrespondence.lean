import CompletenessTotalization.SemanticRegime

/-!
# Exact logical correspondence

Correction and completeness are retained as two directed fields.  Their
combination gives an exact proposition-level correspondence without identifying
the types or the constitutive origins of the two poles.
-/

set_option autoImplicit false
set_option linter.defProp false

namespace CompletenessTotalization

universe uJudgment

/-- Directed correction and completeness relative to one named regime. -/
structure ExactLogicalCorrespondence
    (Judgment : Type uJudgment)
    (Derivable : Judgment → Prop)
    (regime : SemanticRegime Judgment) where
  sound :
    {judgment : Judgment} →
      Derivable judgment → regime.Holds judgment
  complete :
    {judgment : Judgment} →
      regime.Holds judgment → Derivable judgment

namespace ExactLogicalCorrespondence

/-- Read an exact correspondence as a proposition-level equivalence. -/
def toIff
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (correspondence :
      ExactLogicalCorrespondence Judgment Derivable regime)
    (judgment : Judgment) :
    Derivable judgment ↔ regime.Holds judgment :=
  ⟨correspondence.sound, correspondence.complete⟩

/-- Assemble the correspondence only after both directions are available. -/
def ofSoundnessAndCompleteness
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (sound :
      {judgment : Judgment} →
        Derivable judgment → regime.Holds judgment)
    (complete :
      {judgment : Judgment} →
        regime.Holds judgment → Derivable judgment) :
    ExactLogicalCorrespondence Judgment Derivable regime :=
  { sound := sound
    complete := complete }

end ExactLogicalCorrespondence

/-- Completeness and non-derivability for the same predicate exclude the
    semantic judgment in that same regime. -/
theorem notSemanticOfCompleteAndNotDerivable
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    {judgment : Judgment}
    (complete : regime.Holds judgment → Derivable judgment)
    (notDerivable : Derivable judgment → False) :
    regime.Holds judgment → False :=
  fun semantic => notDerivable (complete semantic)

end CompletenessTotalization

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalization.ExactLogicalCorrespondence
#print axioms CompletenessTotalization.ExactLogicalCorrespondence.toIff
#print axioms CompletenessTotalization.ExactLogicalCorrespondence.ofSoundnessAndCompleteness
#print axioms CompletenessTotalization.notSemanticOfCompleteAndNotDerivable
/- AXIOM_AUDIT_END -/
