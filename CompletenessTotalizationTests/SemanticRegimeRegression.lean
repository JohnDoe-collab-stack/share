import CompletenessTotalization.ExactLogicalCorrespondence

open CompletenessTotalization

set_option autoImplicit false
set_option linter.defProp false

namespace CompletenessTotalizationTests.SemanticRegimeRegression

def trueRegime : SemanticRegime Bool where
  Holds := fun judgment => judgment = true

def TrueDerivable (judgment : Bool) : Prop := judgment = true

def trueCorrespondence :
    ExactLogicalCorrespondence Bool TrueDerivable trueRegime where
  sound := fun derivation => derivation
  complete := fun semantic => semantic

theorem trueCorrespondence_exact (judgment : Bool) :
    TrueDerivable judgment ↔ trueRegime.Holds judgment :=
  trueCorrespondence.toIff judgment

end CompletenessTotalizationTests.SemanticRegimeRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms CompletenessTotalizationTests.SemanticRegimeRegression.trueRegime
#print axioms CompletenessTotalizationTests.SemanticRegimeRegression.TrueDerivable
#print axioms CompletenessTotalizationTests.SemanticRegimeRegression.trueCorrespondence
#print axioms CompletenessTotalizationTests.SemanticRegimeRegression.trueCorrespondence_exact
/- AXIOM_AUDIT_END -/
