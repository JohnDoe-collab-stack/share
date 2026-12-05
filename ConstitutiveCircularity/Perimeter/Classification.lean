import ConstitutiveCircularity.Perimeter.ResidualCoupling

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

theorem noIntermediateRefinement
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    history = perimeterDeployment P :=
  (perimetralCoupledRegime P).exactClassification
    |>.regimeImpliesEquality refinement

structure ExactCircularRefinementClassification
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) : Type _ where
  refinementImpliesEquality :
    CircularRefinement P history → history = perimeterDeployment P
  equalityBuildsRefinement :
    history = perimeterDeployment P → CircularRefinement P history

def exactCircularRefinementClassification
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) :
    ExactCircularRefinementClassification P history :=
  { refinementImpliesEquality :=
      noIntermediateRefinement
    equalityBuildsRefinement := fun equality => by
      cases equality
      exact identityCircularRefinement P }

theorem oneStepAfterPerimeter_notCircularRefinement
    (P : CircularPresentation) :
    CircularRefinement P (oneStepAfterPerimeter P) → False := by
  intro refinement
  exact oneStepAfterPerimeter_ne P
    (noIntermediateRefinement refinement)
theorem noStrictSamePerimeterExtension
    (P : CircularPresentation) :
    (Σ history : RootedGeneratedHistory P,
      StrictConstitutivePrefix (perimeterDeployment P) history ×
        CircularRefinement P history) → False :=
  fun extension => by
    rcases extension with ⟨history, strict, refinement⟩
    exact strictPrefix_ne strict
      (noIntermediateRefinement refinement)

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.noIntermediateRefinement
#print axioms StrongPerimetralTurning.ExactCircularRefinementClassification
#print axioms StrongPerimetralTurning.exactCircularRefinementClassification
#print axioms StrongPerimetralTurning.oneStepAfterPerimeter_notCircularRefinement
#print axioms StrongPerimetralTurning.noStrictSamePerimeterExtension
/- AXIOM_AUDIT_END -/
