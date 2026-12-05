import CompletenessTotalization.RelationalTotalization

open CompletenessTotalization

set_option autoImplicit false
set_option linter.defProp false
set_option linter.unusedVariables false

namespace CompletenessTotalizationTests.RelationalTotalizationRegression

inductive Judgment where
  | accepted

def Derivable (_ : Judgment) : Prop := True

def regime : SemanticRegime Judgment where
  Holds := fun _ => True

def correspondence :
    ExactLogicalCorrespondence Judgment Derivable regime where
  sound := fun _ => True.intro
  complete := fun _ => True.intro

def totalization :
    CompleteRelationalTotalization Judgment Derivable regime :=
  CompleteRelationalTotalization.ofCorrespondence correspondence

theorem totalize_from_derivation_retains_both
    (derivation : Derivable .accepted) :
    let closure := totalization.totalizeAt
      (RelationalInputAt.fromDerivation derivation)
    Derivable .accepted ∧ regime.Holds .accepted := by
  intro closure
  exact ⟨closure.derivable, closure.semantic⟩

theorem totalize_from_semantics_retains_both
    (semantic : regime.Holds .accepted) :
    let closure := totalization.totalizeAt
      (RelationalInputAt.fromSemantics semantic)
    Derivable .accepted ∧ regime.Holds .accepted := by
  intro closure
  exact ⟨closure.derivable, closure.semantic⟩

def recoveredCorrespondence :
    ExactLogicalCorrespondence Judgment Derivable regime :=
  totalization.toCorrespondence

theorem recovered_sound
    (derivation : Derivable .accepted) :
    regime.Holds .accepted :=
  recoveredCorrespondence.sound derivation

theorem recovered_complete
    (semantic : regime.Holds .accepted) :
    Derivable .accepted :=
  recoveredCorrespondence.complete semantic

theorem recovered_sound_is_original
    (derivation : Derivable .accepted) :
    recoveredCorrespondence.sound derivation =
      correspondence.sound derivation :=
  CompleteRelationalTotalization.correspondence_roundTrip_sound
    correspondence derivation

theorem recovered_complete_is_original
    (semantic : regime.Holds .accepted) :
    recoveredCorrespondence.complete semantic =
      correspondence.complete semantic :=
  CompleteRelationalTotalization.correspondence_roundTrip_complete
    correspondence semantic

theorem recovered_totalization_preserves_derived_semantic
    (derivation : Derivable .accepted) :
    ((CompleteRelationalTotalization.ofCorrespondence
        totalization.toCorrespondence).totalizeAt
          (RelationalInputAt.fromDerivation derivation)).semantic =
      (totalization.totalizeAt
        (RelationalInputAt.fromDerivation derivation)).semantic :=
  CompleteRelationalTotalization.totalization_roundTrip_fromDerivation_semantic
    totalization derivation

theorem contracts_have_exactly_the_same_positive_inhabitation :
    Nonempty (CompleteRelationalTotalization Judgment Derivable regime) ↔
      Nonempty (ExactLogicalCorrespondence Judgment Derivable regime) :=
  relationalTotalization_nonempty_iff_correspondence_nonempty

end CompletenessTotalizationTests.RelationalTotalizationRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.Judgment
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.Derivable
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.regime
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.correspondence
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.totalization
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.totalize_from_derivation_retains_both
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.totalize_from_semantics_retains_both
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.recoveredCorrespondence
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.recovered_sound
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.recovered_complete
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.recovered_sound_is_original
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.recovered_complete_is_original
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.recovered_totalization_preserves_derived_semantic
#print axioms CompletenessTotalizationTests.RelationalTotalizationRegression.contracts_have_exactly_the_same_positive_inhabitation
/- AXIOM_AUDIT_END -/
