import CompletenessTotalization.RelationalCompletenessContrast
import CompletenessTotalization.ConstitutedRelationalCompletenessContrast
import ClassicalFirstOrderCompleteness.FoundationCompleteness
import ConstitutiveCircularity.Instances.Godel.Diagonal
import ConstitutiveCircularity.Instances.Godel.PerimetralCorrespondence

/-!
# Terminal contrast with the executed Gödel instance

The complete first-order case and the obstructed Gödel case meet only here.
No dependency is sent back into either prior branch.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness.ExternalClassical.FoundationBoundary

open FirstOrderCompleteness
open CompletenessTotalization
open ConstitutiveCircularity.Instances.Godel

universe u

/-- Propositional reflection of the proof-witness family kept in `Type` by the
    executed Gödel instance. -/
abbrev GodelDerivable (coding : GodelDiagonalSyntax) : coding.Sentence → Prop :=
  fun sentence => Nonempty (coding.Proof sentence)

/-- The exact semantic regime already carried by an executed Gödel witness. -/
def godelObstructedRegime
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    (interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula) :
    SemanticRegime coding.Sentence :=
  { Holds := fun sentence => Nonempty (interpretation.Truth sentence) }

/-- A supposed totalization of the Gödel regime produces precisely the local
    truth-to-proof conversion rejected by the existing witness. -/
theorem rejectGodelRelationalTotalization
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation)
    (totalization :
      CompleteRelationalTotalization
        coding.Sentence (GodelDerivable coding)
        (godelObstructedRegime interpretation)) : False :=
  (totalization.totalizeAt
      (RelationalInputAt.fromSemantics ⟨witness.trueWitness⟩)).derivable.elim
    (fun proof => Empty.elim (witness.unprovable proof))

/-- The complete branch retains the exact correspondence from which its
    relational totalization is computed. -/
def godelConstitutedCompletenessContrast
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L)
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation) :
    ConstitutedRelationalCompletenessContrast
      (FoundationSentence L)
      coding.Sentence
      (FoundationProvable T)
      (foundationSemanticRegime L T)
      (GodelDerivable coding)
      (godelObstructedRegime interpretation) :=
  { completeCase := foundationFirstOrderConstitutedTotalization L T
    obstructedCase := rejectGodelRelationalTotalization witness }

/-- The former contrast is retained as the explicit provenance-forgetting view
    of the stronger constituted contrast. -/
def godelCompletenessContrast
    (L : FoundationLanguage.{u})
    (T : FoundationTheory L)
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation) :
    RelationalCompletenessContrast
      (FoundationSentence L)
      coding.Sentence
      (FoundationProvable T)
      (foundationSemanticRegime L T)
      (GodelDerivable coding)
      (godelObstructedRegime interpretation) :=
  (godelConstitutedCompletenessContrast L T witness).eraseProvenance

/-- The existing explicit same-regime admission remains separately rejected. -/
theorem rejectExistingExplicitGodelAdmission
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (admission : GodelPositiveSameRegimeAdmission execution) : False :=
  rejectGodelExplicitSameRegimeAdmission admission

/-- The existing implicit same-regime admission remains separately rejected. -/
theorem rejectExistingImplicitGodelAdmission
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (admission : GodelPositiveSameRegimeAdmission execution) : False :=
  rejectGodelImplicitSameRegimeAdmission admission

end FirstOrderCompleteness.ExternalClassical.FoundationBoundary

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.godelObstructedRegime
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.GodelDerivable
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectGodelRelationalTotalization
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.godelConstitutedCompletenessContrast
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.godelCompletenessContrast
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectExistingExplicitGodelAdmission
#print axioms FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectExistingImplicitGodelAdmission
/- AXIOM_AUDIT_END -/
