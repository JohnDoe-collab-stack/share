import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.CanonicalCodeInterpretation

/-! # Relative interpretation of the canonical-universe source syntax -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe uCode uElement v

set_option linter.checkUnivs false in
structure K1uInterpretation (theory : K1uTheory) :
    Type (max (max uCode uElement) v + 1) where
  algebra : K1uEnvironmentAlgebra.{v} theory
  indexedTower : IndexedClosedTarskiTower.{uCode, uElement} theory.signature
  canonicalCodes :
    K1uCanonicalCodeInterpretation theory algebra indexedTower

/-- Judgment satisfaction remains exactly the conservative erasure witness.
The produced tower and its code interpreter remain explicit fields of the
interpretation.  No contractible wrapper is used to simulate their
computational consumption by an arbitrary rule-correction function. -/
def K1uJudgmentSatisfaction
    {theory : K1uTheory}
    (interpretation : K1uInterpretation.{uCode, uElement, v} theory)
    (judgment : K1uJudgment theory.signature) : Type v :=
  SourceJudgmentSatisfaction interpretation.algebra.baseModel.interpretation
      (eraseK1uJudgment theory.signature judgment)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uInterpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uJudgmentSatisfaction
/- AXIOM_AUDIT_END -/
