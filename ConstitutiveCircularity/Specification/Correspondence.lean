import ConstitutiveCircularity.Perimeter.CircularRefinement
import ConstitutiveCircularity.Perimeter.FinalClosure
import ConstitutiveCircularity.Specification.Circular

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/- Regime completeness by carrier classification: no operational field of
   `CircularRefinement` is reconstructed from the independent specification. -/
def circularSpecification_complete
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (satisfaction : CircularSpecificationSatisfaction P history) :
    CircularRefinement P history := by
  have historyEquality :
      history = perimeterDeployment P :=
    satisfaction.eq_perimeter
  cases historyEquality
  exact identityCircularRefinement P

/- Soundness of the circular regime relative to the independent specification:
   the regime's perimeter extension supplies local exactness, while strict
   refinement closure supplies the trajectory obligation. -/
def circularRefinement_soundSpecification
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    CircularSpecificationSatisfaction P history :=
  { «local» :=
      refinement.extension.toExactNonClosingRealization
    trajectory :=
      fun strict =>
        strictRefinementProducesTotalLoop strict refinement }

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.circularSpecification_complete
#print axioms StrongPerimetralTurning.circularRefinement_soundSpecification
/- AXIOM_AUDIT_END -/
