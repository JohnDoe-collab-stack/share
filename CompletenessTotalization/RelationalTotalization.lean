import CompletenessTotalization.ExactLogicalCorrespondence

/-!
# Non-contracting relational totalization

The operation receives either pole of a judgment-level correspondence and
returns both poles while retaining them as distinct fields.  It is exactly
equivalent to correction plus completeness and contains no type equality.
-/

set_option autoImplicit false
set_option linter.defProp false

namespace CompletenessTotalization

universe uJudgment

/-- An input supplied by either the syntactic or the semantic pole. -/
inductive RelationalInputAt
    {Judgment : Type uJudgment}
    (Derivable Holds : Judgment → Prop)
    (judgment : Judgment) : Type uJudgment
  | fromDerivation :
      Derivable judgment →
        RelationalInputAt Derivable Holds judgment
  | fromSemantics :
      Holds judgment →
        RelationalInputAt Derivable Holds judgment

/-- The two distinct judgments returned together without contraction. -/
structure RelationalClosureAt
    {Judgment : Type uJudgment}
    (Derivable Holds : Judgment → Prop)
    (judgment : Judgment) : Type uJudgment where
  derivable : Derivable judgment
  semantic : Holds judgment

/-- An operation total on either pole of an exact logical correspondence. -/
structure CompleteRelationalTotalization
    (Judgment : Type uJudgment)
    (Derivable : Judgment → Prop)
    (regime : SemanticRegime Judgment) where
  totalizeAt :
    {judgment : Judgment} →
      RelationalInputAt Derivable regime.Holds judgment →
        RelationalClosureAt Derivable regime.Holds judgment

namespace CompleteRelationalTotalization

/-- Construct the operation after correction and completeness are constituted. -/
def ofCorrespondence
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (correspondence :
      ExactLogicalCorrespondence Judgment Derivable regime) :
    CompleteRelationalTotalization Judgment Derivable regime where
  totalizeAt := fun input =>
    match input with
    | .fromDerivation derivation =>
        { derivable := derivation
          semantic := correspondence.sound derivation }
    | .fromSemantics semantic =>
        { derivable := correspondence.complete semantic
          semantic := semantic }

/-- Every such operation contains both correction and completeness. -/
def toCorrespondence
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (totalization :
      CompleteRelationalTotalization Judgment Derivable regime) :
    ExactLogicalCorrespondence Judgment Derivable regime where
  sound := fun derivation =>
    (totalization.totalizeAt
      (RelationalInputAt.fromDerivation derivation)).semantic
  complete := fun semantic =>
    (totalization.totalizeAt
      (RelationalInputAt.fromSemantics semantic)).derivable

theorem correspondence_roundTrip_sound
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (correspondence :
      ExactLogicalCorrespondence Judgment Derivable regime)
    {judgment : Judgment}
    (derivation : Derivable judgment) :
    (ofCorrespondence correspondence).toCorrespondence.sound derivation =
      correspondence.sound derivation :=
  rfl

theorem correspondence_roundTrip_complete
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (correspondence :
      ExactLogicalCorrespondence Judgment Derivable regime)
    {judgment : Judgment}
    (semantic : regime.Holds judgment) :
    (ofCorrespondence correspondence).toCorrespondence.complete semantic =
      correspondence.complete semantic :=
  rfl

theorem totalization_roundTrip_fromDerivation_semantic
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (totalization :
      CompleteRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (derivation : Derivable judgment) :
    ((ofCorrespondence totalization.toCorrespondence).totalizeAt
        (RelationalInputAt.fromDerivation derivation)).semantic =
      (totalization.totalizeAt
        (RelationalInputAt.fromDerivation derivation)).semantic :=
  rfl

theorem totalization_roundTrip_fromSemantics_derivable
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (totalization :
      CompleteRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (semantic : regime.Holds judgment) :
    ((ofCorrespondence totalization.toCorrespondence).totalizeAt
        (RelationalInputAt.fromSemantics semantic)).derivable =
      (totalization.totalizeAt
        (RelationalInputAt.fromSemantics semantic)).derivable :=
  rfl

end CompleteRelationalTotalization

/-- A constituted correspondence directly supplies a relational totalization. -/
theorem correspondence_has_relationalTotalization
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (correspondence :
      ExactLogicalCorrespondence Judgment Derivable regime) :
    Nonempty (CompleteRelationalTotalization Judgment Derivable regime) :=
  ⟨CompleteRelationalTotalization.ofCorrespondence correspondence⟩

/-- A relational totalization necessarily contains the exact correspondence. -/
theorem relationalTotalization_has_correspondence
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (totalization :
      CompleteRelationalTotalization Judgment Derivable regime) :
    Nonempty (ExactLogicalCorrespondence Judgment Derivable regime) :=
  ⟨totalization.toCorrespondence⟩

/-- Exact equivalence of the two contracts at the level of positive
inhabitation.  The witnesses in both directions are the executable adapters
above, not a contraction of the syntactic and semantic predicates. -/
theorem relationalTotalization_nonempty_iff_correspondence_nonempty
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment} :
    Nonempty (CompleteRelationalTotalization Judgment Derivable regime) ↔
      Nonempty (ExactLogicalCorrespondence Judgment Derivable regime) := by
  constructor
  · rintro ⟨totalization⟩
    exact ⟨totalization.toCorrespondence⟩
  · rintro ⟨correspondence⟩
    exact ⟨CompleteRelationalTotalization.ofCorrespondence correspondence⟩

end CompletenessTotalization

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalization.RelationalInputAt
#print axioms CompletenessTotalization.RelationalClosureAt
#print axioms CompletenessTotalization.CompleteRelationalTotalization
#print axioms CompletenessTotalization.CompleteRelationalTotalization.ofCorrespondence
#print axioms CompletenessTotalization.CompleteRelationalTotalization.toCorrespondence
#print axioms CompletenessTotalization.CompleteRelationalTotalization.correspondence_roundTrip_sound
#print axioms CompletenessTotalization.CompleteRelationalTotalization.correspondence_roundTrip_complete
#print axioms CompletenessTotalization.CompleteRelationalTotalization.totalization_roundTrip_fromDerivation_semantic
#print axioms CompletenessTotalization.CompleteRelationalTotalization.totalization_roundTrip_fromSemantics_derivable
#print axioms CompletenessTotalization.correspondence_has_relationalTotalization
#print axioms CompletenessTotalization.relationalTotalization_has_correspondence
#print axioms CompletenessTotalization.relationalTotalization_nonempty_iff_correspondence_nonempty
/- AXIOM_AUDIT_END -/
