import ConstitutiveCircularity.Theory.Construction.DerivationalCoverage
import ConstitutiveCircularity.Theory.Model.Soundness

/-!
# Relative non-triviality from an explicit semantic obstruction

The result is uniform in every finitary contextual theory but conditional on a
model and a positively supplied semantic impossibility.  The source component
consumes soundness.  The constitutive-target component consumes the canonical
reflection of the received target derivation and therefore introduces no
global consistency hypothesis.
-/

universe v

def SemanticallyImpossible
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    (judgment : presentation.Judgment) : Type v :=
  (derivation : presentation.Derivation judgment) →
    DerivationSatisfaction model.interpretation derivation → Empty

def underivableOfSemanticallyImpossible
    {presentation : ContextualPresentation}
    (model : Model.{v} presentation)
    {judgment : presentation.Judgment}
    (impossible : SemanticallyImpossible model judgment) :
    presentation.Derivation judgment → Empty :=
  fun derivation => impossible derivation (Soundness model derivation)

def relativeNontriviality
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation)
    {judgment : theory.toPresentation.Judgment}
    (impossible : SemanticallyImpossible model judgment) :
    ((derivation : theory.toPresentation.Derivation judgment) → Empty) ×
    ((derivation :
      (constitute theory).presentation.Derivation
        (encodeJudgment theory judgment)) →
        Empty) := by
  let sourceUnderivable :=
    underivableOfSemanticallyImpossible model impossible
  exact
    ⟨sourceUnderivable,
      fun targetDerivation =>
        sourceUnderivable
          ((derivationalCoverage theory).reflectDerivation targetDerivation)⟩

/- AXIOM_AUDIT_BEGIN -/
#print axioms SemanticallyImpossible
#print axioms underivableOfSemanticallyImpossible
#print axioms relativeNontriviality
/- AXIOM_AUDIT_END -/
