import CompletenessTotalization.ConstitutedRelationalCompletenessContrast

open CompletenessTotalization

set_option autoImplicit false
set_option linter.defProp false

namespace CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression

inductive Judgment where
  | accepted

def Derivable (_ : Judgment) : Prop := True

def regime : SemanticRegime Judgment where
  Holds := fun _ => True

def correspondence :
    ExactLogicalCorrespondence Judgment Derivable regime where
  sound := fun _ => True.intro
  complete := fun _ => True.intro

def constituted :
    ConstitutedRelationalTotalization Judgment Derivable regime :=
  { correspondence := correspondence }

theorem stored_correspondence_is_source :
    constituted.correspondence = correspondence :=
  rfl

theorem derivation_entry_is_retained
    (derivation : Derivable .accepted) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromDerivation derivation)).derivable = derivation :=
  rfl

theorem derivation_entry_uses_stored_soundness
    (derivation : Derivable .accepted) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromDerivation derivation)).semantic =
        constituted.correspondence.sound derivation :=
  rfl

theorem semantic_entry_is_retained
    (semantic : regime.Holds .accepted) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromSemantics semantic)).semantic = semantic :=
  rfl

theorem semantic_entry_uses_stored_completeness
    (semantic : regime.Holds .accepted) :
    (constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromSemantics semantic)).derivable =
        constituted.correspondence.complete semantic :=
  rfl

def ObstructedDerivable (_ : Unit) : Prop := False

def obstructedRegime : SemanticRegime Unit where
  Holds := fun _ => True

theorem obstructed_totalization_rejected :
    CompleteRelationalTotalization
      Unit ObstructedDerivable obstructedRegime → False := by
  intro totalization
  exact
    (totalization.totalizeAt
      (judgment := ())
      (RelationalInputAt.fromSemantics True.intro)).derivable

def constitutedContrast :
    ConstitutedRelationalCompletenessContrast
      Judgment Unit
      Derivable regime
      ObstructedDerivable obstructedRegime :=
  { completeCase := constituted
    obstructedCase := obstructed_totalization_rejected }

def erasedContrast :
    RelationalCompletenessContrast
      Judgment Unit
      Derivable regime
      ObstructedDerivable obstructedRegime :=
  constitutedContrast.eraseProvenance

theorem erasure_uses_computed_totalization :
    erasedContrast.completeCase.totalizeAt
      (RelationalInputAt.fromSemantics (judgment := .accepted) True.intro) =
    constituted.asTotalization.totalizeAt
      (RelationalInputAt.fromSemantics (judgment := .accepted) True.intro) :=
  rfl

end CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.Judgment
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.Derivable
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.regime
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.correspondence
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.constituted
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.stored_correspondence_is_source
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.derivation_entry_is_retained
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.derivation_entry_uses_stored_soundness
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.semantic_entry_is_retained
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.semantic_entry_uses_stored_completeness
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.ObstructedDerivable
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.obstructedRegime
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.obstructed_totalization_rejected
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.constitutedContrast
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.erasedContrast
#print axioms CompletenessTotalizationTests.ConstitutedRelationalTotalizationRegression.erasure_uses_computed_totalization
/- AXIOM_AUDIT_END -/
