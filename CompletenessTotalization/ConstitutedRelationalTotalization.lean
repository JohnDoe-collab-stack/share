import CompletenessTotalization.RelationalTotalization

/-!
# Constituted relational totalization

The exact correspondence is the sole constitutive input.  The relational
totalization is a computed view of that input, so its provenance remains
available without identifying the syntactic and semantic predicates.
-/

set_option autoImplicit false

namespace CompletenessTotalization

universe uJudgment

/-- A relational totalization whose exact correspondence is retained as its
    unique constitutive datum. -/
structure ConstitutedRelationalTotalization
    (Judgment : Type uJudgment)
    (Derivable : Judgment → Prop)
    (regime : SemanticRegime Judgment) : Type uJudgment where
  correspondence :
    ExactLogicalCorrespondence Judgment Derivable regime

namespace ConstitutedRelationalTotalization

/-- Compute the relational operation from the previously constituted exact
    correspondence. -/
def asTotalization
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime) :
    CompleteRelationalTotalization Judgment Derivable regime :=
  CompleteRelationalTotalization.ofCorrespondence
    constituted.correspondence

/-- The derivation supplied as input is retained definitionally. -/
theorem fromDerivation_derivable
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (derivation : Derivable judgment) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromDerivation derivation)).derivable = derivation :=
  rfl

/-- The semantic pole produced from a derivation is exactly the soundness
    direction stored in the source correspondence. -/
theorem fromDerivation_semantic
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (derivation : Derivable judgment) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromDerivation derivation)).semantic =
        constituted.correspondence.sound derivation :=
  rfl

/-- The derivation produced from semantic evidence is exactly the completeness
    direction stored in the source correspondence. -/
theorem fromSemantics_derivable
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (semantic : regime.Holds judgment) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromSemantics semantic)).derivable =
        constituted.correspondence.complete semantic :=
  rfl

/-- The semantic evidence supplied as input is retained definitionally. -/
theorem fromSemantics_semantic
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (semantic : regime.Holds judgment) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromSemantics semantic)).semantic = semantic :=
  rfl

/-- Reading soundness back from the computed totalization returns the stored
    soundness direction definitionally. -/
theorem asTotalization_toCorrespondence_sound
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (derivation : Derivable judgment) :
    constituted.asTotalization.toCorrespondence.sound derivation =
      constituted.correspondence.sound derivation :=
  rfl

/-- Reading completeness back from the computed totalization returns the
    stored completeness direction definitionally. -/
theorem asTotalization_toCorrespondence_complete
    {Judgment : Type uJudgment}
    {Derivable : Judgment → Prop}
    {regime : SemanticRegime Judgment}
    (constituted :
      ConstitutedRelationalTotalization Judgment Derivable regime)
    {judgment : Judgment}
    (semantic : regime.Holds judgment) :
    constituted.asTotalization.toCorrespondence.complete semantic =
      constituted.correspondence.complete semantic :=
  rfl

end ConstitutedRelationalTotalization
end CompletenessTotalization

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization.asTotalization
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization.fromDerivation_derivable
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization.fromDerivation_semantic
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization.fromSemantics_derivable
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization.fromSemantics_semantic
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization.asTotalization_toCorrespondence_sound
#print axioms CompletenessTotalization.ConstitutedRelationalTotalization.asTotalization_toCorrespondence_complete
/- AXIOM_AUDIT_END -/
