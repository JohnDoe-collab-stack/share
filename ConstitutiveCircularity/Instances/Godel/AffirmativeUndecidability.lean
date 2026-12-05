import ConstitutiveCircularity.Instances.Godel.Undecidability
import ConstitutiveCircularity.Instances.Godel.PerimetralCorrespondence

/-!
# Affirmative admission through bilateral Gödel undecidability

From one existing positive perimetral admission, the explicit and implicit
projections construct the positive proof branch.  This module retains the
projection route in `Type`, then makes its branch an `ExecutedGodelDecision`
before the bilateral certificate rejects it.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Instances.Godel

/-- The proof-relevant provenance retained for an affirmative decision. -/
inductive GodelAdmissionRoute where
  | explicit
  | implicit

/--
A decision together with the route that constituted it.  The route is an
index in `Type`, not a proof field, so the explicit and implicit outputs
cannot collapse by proof irrelevance.
-/
inductive RoutedExecutedGodelDecision
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    (witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation)
    (negation : GodelNegationContract coding interpretation) :
    GodelAdmissionRoute → Type _ where
  | explicit (decision : ExecutedGodelDecision witness negation) :
      RoutedExecutedGodelDecision witness negation .explicit
  | implicit (decision : ExecutedGodelDecision witness negation) :
      RoutedExecutedGodelDecision witness negation .implicit

/-- Forget only the route index, retaining the decision it constituted. -/
def RoutedExecutedGodelDecision.toDecision
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {witness :
      ExecutedGodelWitness coding unprovabilityFormula interpretation}
    {negation : GodelNegationContract coding interpretation}
    {route : GodelAdmissionRoute}
    (routed : RoutedExecutedGodelDecision witness negation route) :
    ExecutedGodelDecision witness negation :=
  match routed with
  | .explicit decision => decision
  | .implicit decision => decision

/-- An explicit same-regime projection produces an explicitly routed decision. -/
def godelExplicitAdmissionToDecision
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (negation : GodelNegationContract coding interpretation)
    (admission : GodelPositiveSameRegimeAdmission execution) :
    RoutedExecutedGodelDecision execution.witness negation .explicit :=
  .explicit
    (.inl
      ((godelExplicitAdmissionToProducedCompleteness admission)
        execution.witness.trueWitness))

/-- An implicit same-regime projection produces an implicitly routed decision. -/
def godelImplicitAdmissionToDecision
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (negation : GodelNegationContract coding interpretation)
    (admission : GodelPositiveSameRegimeAdmission execution) :
    RoutedExecutedGodelDecision execution.witness negation .implicit :=
  .implicit
    (.inl
      ((godelImplicitAdmissionToProducedCompleteness admission)
        execution.witness.trueWitness))

/-- Reject the explicit admission by way of the decision certificate. -/
def rejectGodelExplicitAdmissionViaUndecidabilityToEmpty
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (negation : GodelNegationContract coding interpretation)
    (certificate :
      ExecutedGodelUndecidabilityCertificate execution.witness negation)
    (admission : GodelPositiveSameRegimeAdmission execution) : Empty :=
  certificate.rejectDecisionToEmpty
    (godelExplicitAdmissionToDecision negation admission).toDecision

/-- Reject the implicit admission by way of the decision certificate. -/
def rejectGodelImplicitAdmissionViaUndecidabilityToEmpty
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (negation : GodelNegationContract coding interpretation)
    (certificate :
      ExecutedGodelUndecidabilityCertificate execution.witness negation)
    (admission : GodelPositiveSameRegimeAdmission execution) : Empty :=
  certificate.rejectDecisionToEmpty
    (godelImplicitAdmissionToDecision negation admission).toDecision

/-- An explicit same-regime admission entails `False`. -/
theorem rejectGodelExplicitAdmissionViaUndecidability
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (negation : GodelNegationContract coding interpretation)
    (certificate :
      ExecutedGodelUndecidabilityCertificate execution.witness negation)
    (admission : GodelPositiveSameRegimeAdmission execution) : False :=
  Empty.elim
    (rejectGodelExplicitAdmissionViaUndecidabilityToEmpty
      negation certificate admission)

/-- An implicit same-regime admission entails `False`. -/
theorem rejectGodelImplicitAdmissionViaUndecidability
    {coding : GodelDiagonalSyntax}
    {unprovabilityFormula : coding.UnaryFormula}
    {interpretation :
      GodelProvabilityInterpretation coding unprovabilityFormula}
    {execution :
      ExecutedGodelProduction coding unprovabilityFormula interpretation}
    (negation : GodelNegationContract coding interpretation)
    (certificate :
      ExecutedGodelUndecidabilityCertificate execution.witness negation)
    (admission : GodelPositiveSameRegimeAdmission execution) : False :=
  Empty.elim
    (rejectGodelImplicitAdmissionViaUndecidabilityToEmpty
      negation certificate admission)

end ConstitutiveCircularity.Instances.Godel

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.GodelAdmissionRoute
#print axioms ConstitutiveCircularity.Instances.Godel.RoutedExecutedGodelDecision
#print axioms ConstitutiveCircularity.Instances.Godel.RoutedExecutedGodelDecision.toDecision
#print axioms ConstitutiveCircularity.Instances.Godel.godelExplicitAdmissionToDecision
#print axioms ConstitutiveCircularity.Instances.Godel.godelImplicitAdmissionToDecision
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelExplicitAdmissionViaUndecidabilityToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelImplicitAdmissionViaUndecidabilityToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelExplicitAdmissionViaUndecidability
#print axioms ConstitutiveCircularity.Instances.Godel.rejectGodelImplicitAdmissionViaUndecidability
/- AXIOM_AUDIT_END -/
