import CompletenessTotalization.RelationalCompletenessContrast

open CompletenessTotalization

set_option autoImplicit false
set_option linter.defProp false

namespace CompletenessTotalizationTests.RelationalCompletenessContrastRegression

def CompleteDerivable (_ : Unit) : Prop := True

def completeRegime : SemanticRegime Unit where
  Holds := fun _ => True

def completeCorrespondence :
    ExactLogicalCorrespondence Unit CompleteDerivable completeRegime where
  sound := fun _ => True.intro
  complete := fun _ => True.intro

def completeTotalization :
    CompleteRelationalTotalization Unit CompleteDerivable completeRegime :=
  CompleteRelationalTotalization.ofCorrespondence completeCorrespondence

def ObstructedDerivable (_ : Unit) : Prop := False

def obstructedRegime : SemanticRegime Unit where
  Holds := fun _ => True

theorem obstructedTotalization_rejected :
    CompleteRelationalTotalization
      Unit ObstructedDerivable obstructedRegime → False := by
  intro totalization
  exact
    (totalization.totalizeAt
      (judgment := ())
      (RelationalInputAt.fromSemantics True.intro)).derivable

def completeAndObstructedContrast :
    RelationalCompletenessContrast
      Unit Unit
      CompleteDerivable completeRegime
      ObstructedDerivable obstructedRegime :=
  { completeCase := completeTotalization
    obstructedCase := obstructedTotalization_rejected }

theorem complete_side_totalizes_from_semantics :
    CompleteDerivable () ∧ completeRegime.Holds () :=
  let closure := completeAndObstructedContrast.completeCase.totalizeAt
    (judgment := ())
    (RelationalInputAt.fromSemantics True.intro)
  ⟨closure.derivable, closure.semantic⟩

end CompletenessTotalizationTests.RelationalCompletenessContrastRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.CompleteDerivable
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.completeRegime
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.completeCorrespondence
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.completeTotalization
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.ObstructedDerivable
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.obstructedRegime
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.obstructedTotalization_rejected
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.completeAndObstructedContrast
#print axioms CompletenessTotalizationTests.RelationalCompletenessContrastRegression.complete_side_totalizes_from_semantics
/- AXIOM_AUDIT_END -/
