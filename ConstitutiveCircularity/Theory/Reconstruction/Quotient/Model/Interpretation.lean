import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Model.SemanticPresentation

/-! # Relative interpretation of the effective quotient extension -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- A quotient interpretation joins the positive environment algebra to one
decoding of every exact presentation retained by the signature. -/
structure K1qInterpretation (theory : K1qTheory) where
  algebra : K1qEnvironmentAlgebra.{v} theory
  presentation : (symbol : Fin theory.signature.presentationCount) →
    K1qSemanticPresentation algebra (theory.signature.presentation symbol)

/-- Judgment satisfaction remains exactly the conservative satisfaction of
the erased judgment.  The decoded presentations remain explicit fields of
the interpretation.  No contractible wrapper is added to pretend that an
arbitrary rule-correction function computationally consumes them. -/
def K1qJudgmentSatisfaction
    {theory : K1qTheory}
    (interpretation : K1qInterpretation.{v} theory)
    (judgment : K1qJudgment theory.signature) : Type v :=
  SourceJudgmentSatisfaction interpretation.algebra.baseModel.interpretation
      (eraseK1qJudgment theory.signature judgment)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qInterpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qJudgmentSatisfaction
/- AXIOM_AUDIT_END -/
