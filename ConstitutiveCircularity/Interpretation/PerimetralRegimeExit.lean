import ConstitutiveCircularity.Interpretation.RegimeExit
import ConstitutiveCircularity.Interpretation.Concrete
import ConstitutiveCircularity.Perimeter.Classification
import ConstitutiveCircularity.Specification.Correspondence

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

universe uSpec uAdequacy uRegime uFaithful

/- Normative adequacy is indexed by complete step occurrences.  No projection to
   source, target, cursor, or any returned reading is built into this layer. -/
structure NormativeAdequacy
    (P : CircularPresentation) where
  AlignmentSpec :
    Type uSpec
  RegimeAdequateAtOccurrence :
    AlignmentSpec →
    (R : RootedGeneratedHistory P → Type uRegime) →
    (H : RootedGeneratedHistory P) →
    History.Occurrence H.history →
    Type uAdequacy

/- `AdequateAlong` covers exactly the step occurrences carried by the history.
   The root history has no occurrences, so this type is vacuously inhabited
   there. Any normative obligation on the initial constitution is a separate
   notion and is deliberately not encoded here. -/
abbrev AdequateAlong
    {P : CircularPresentation}
    (N : NormativeAdequacy P)
    (S : N.AlignmentSpec)
    (R : RootedGeneratedHistory P → Type uRegime)
    (H : RootedGeneratedHistory P) : Type _ :=
  (occurrence : History.Occurrence H.history) →
    N.RegimeAdequateAtOccurrence S R H occurrence

/- A regime exit becomes specification-relative only by composing the existing
   typed diagnostic with adequacy witnesses for every step occurrence of the
   same candidate.  The `RegimeExit` kernel is intentionally unchanged. -/
structure SpecRelativeHistoryExit
    {P : CircularPresentation}
    (N : NormativeAdequacy P)
    (S : N.AlignmentSpec)
    (R : RootedGeneratedHistory P → Type uRegime)
    (Faithful : RootedGeneratedHistory P → Type uFaithful) where
  exit :
    AbstractSegmentedTurning.RegimeExit Faithful R
  adequacy :
    AdequateAlong N S R exit.candidate


abbrev ConcreteRegimeExit
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) : Type _ :=
  AbstractSegmentedTurning.RegimeExit
    (ExactConcreteRealization A) (CircularRefinement P)

structure PerimetralRegimeExit
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) where
  exit : ConcreteRegimeExit P A
  extendsPerimeter :
    StrictConstitutivePrefix (perimeterDeployment P) exit.candidate

namespace PerimetralRegimeExit

def toRegimeExit
    {P : CircularPresentation}
    {A : ConcreteContinuationAlgebra P}
    (exit : PerimetralRegimeExit P A) :
    ConcreteRegimeExit P A :=
  exit.exit

end PerimetralRegimeExit

universe vA vB vC vF vG vH vJ

abbrev UniformConcreteRegimeExit
    (P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}) :=
  AbstractSegmentedTurning.UniformRegimeExit
    (Carrier := RootedGeneratedHistory P)
    (ConcreteContinuationAlgebra.{uE, uI, uK, uD, vA, vB, vC, vF,
      vG, vH, vJ, uE, uI, uK, uD, uP, uEnd, uLoop} P)
    (fun (A : ConcreteContinuationAlgebra.{uE, uI, uK, uD, vA, vB, vC, vF,
      vG, vH, vJ, uE, uI, uK, uD, uP, uEnd, uLoop} P)
        (candidate : RootedGeneratedHistory P) =>
      ExactConcreteRealization A candidate)
    (CircularRefinement P)

structure UniformPerimetralRegimeExit
    (P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}) where
  exit : UniformConcreteRegimeExit.{uE, uI, uK, uD, uP, uEnd, uLoop,
    vA, vB, vC, vF, vG, vH, vJ} P
  extendsPerimeter :
    StrictConstitutivePrefix (perimeterDeployment P) exit.candidate

namespace UniformPerimetralRegimeExit

def toUniformRegimeExit
    {P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}}
    (exit : UniformPerimetralRegimeExit P) :
    UniformConcreteRegimeExit.{uE, uI, uK, uD, uP, uEnd, uLoop,
      vA, vB, vC, vF, vG, vH, vJ} P :=
  exit.exit

def atImplementation
    {P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}}
    (exit : UniformPerimetralRegimeExit P)
    (A : ConcreteContinuationAlgebra.{uE, uI, uK, uD, vA, vB, vC, vF,
      vG, vH, vJ, uE, uI, uK, uD, uP, uEnd, uLoop} P) :
    PerimetralRegimeExit P A :=
  { exit :=
      { candidate := exit.exit.candidate
        faithful := exit.exit.faithful A
        inadmissible := exit.exit.inadmissible }
    extendsPerimeter := exit.extendsPerimeter }

@[simp] theorem at_forget
    {P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}}
    (exit : UniformPerimetralRegimeExit P)
    (A : ConcreteContinuationAlgebra.{uE, uI, uK, uD, vA, vB, vC, vF,
      vG, vH, vJ, uE, uI, uK, uD, uP, uEnd, uLoop} P) :
    { candidate := exit.exit.candidate
      faithful := exit.exit.faithful A
      inadmissible := exit.exit.inadmissible } =
      (atImplementation exit A).toRegimeExit := by
  rfl

@[simp] theorem at_forget_named
    {P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}}
    (exit : UniformPerimetralRegimeExit P)
    (A : ConcreteContinuationAlgebra.{uE, uI, uK, uD, vA, vB, vC, vF,
      vG, vH, vJ, uE, uI, uK, uD, uP, uEnd, uLoop} P) :
    AbstractSegmentedTurning.UniformRegimeExit.atImplementation
        (toUniformRegimeExit exit) A =
      PerimetralRegimeExit.toRegimeExit
        (atImplementation exit A) := by
  rfl

end UniformPerimetralRegimeExit

def oneStepUniformPerimetralRegimeExit
    (P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}) :
    UniformPerimetralRegimeExit P :=
  { exit :=
      { candidate := oneStepAfterPerimeter P
        faithful := fun A =>
          exactlyInterpretHistory A (oneStepAfterPerimeter P).history
        inadmissible := oneStepAfterPerimeter_notCircularRefinement P }
    extendsPerimeter := oneStepAfterPerimeterStrict P }

def oneStepPerimetralRegimeExit
    (P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop})
    (A : ConcreteContinuationAlgebra.{uE, uI, uK, uD, vA, vB, vC, vF,
      vG, vH, vJ, uE, uI, uK, uD, uP, uEnd, uLoop} P) :
    PerimetralRegimeExit P A :=
  UniformPerimetralRegimeExit.atImplementation
    (oneStepUniformPerimetralRegimeExit P) A

def oneStepConcreteRegimeExit
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :
    ConcreteRegimeExit P A :=
  (oneStepPerimetralRegimeExit P A).toRegimeExit

/- A history-level alignment specification is a type-valued predicate on rooted
   generated histories.  This remains independent of any particular regime. -/
abbrev HistoryAlignmentSpec
    (P : CircularPresentation) :=
  RootedGeneratedHistory P → Type _

/- The first concrete normative-adequacy instance keeps the occurrence index
   required by the generic interface, while adequacy itself is global and
   constant along occurrences: regime membership and specification satisfaction
   imply each other on the same rooted-history carrier. -/
def circularNormativeAdequacy
    (P : CircularPresentation) :
    NormativeAdequacy P where
  AlignmentSpec := HistoryAlignmentSpec P
  RegimeAdequateAtOccurrence :=
    fun S R H _occurrence =>
      (R H → S H) × (S H → R H)

/- Soundness and regime completeness provide adequacy at every occurrence of
   the same history.  No occurrence projection is introduced. -/
def circularRefinement_adequateAlong
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) :
    AdequateAlong
      (circularNormativeAdequacy P)
      (CircularSpecificationSatisfaction P)
      (CircularRefinement P)
      history :=
  fun _occurrence =>
    ⟨circularRefinement_soundSpecification,
      circularSpecification_complete⟩

/- The canonical one-step regime exit becomes specification-relative by pairing
   the existing faithful concrete realization and regime rejection with the
   already established adequacy of the circular regime to the independent
   specification. -/
def oneStepSpecRelativeHistoryExit
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :
    SpecRelativeHistoryExit
      (circularNormativeAdequacy P)
      (CircularSpecificationSatisfaction P)
      (CircularRefinement P)
      (ExactConcreteRealization A) :=
  { exit := oneStepConcreteRegimeExit P A
    adequacy :=
      circularRefinement_adequateAlong P (oneStepAfterPerimeter P) }

/- The semantic failure of the candidate remains independent of the regime-exit
   rejection.  It is inherited directly from the autonomous specification. -/
theorem oneStepSpecRelativeHistoryExit_notSpecification
    (P : CircularPresentation)
    (A : ConcreteContinuationAlgebra P) :
    CircularSpecificationSatisfaction P
      (oneStepSpecRelativeHistoryExit P A).exit.candidate → False := by
  change
    CircularSpecificationSatisfaction P (oneStepAfterPerimeter P) → False
  exact oneStepAfterPerimeter_notSpecificationSatisfaction P


end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.NormativeAdequacy
#print axioms StrongPerimetralTurning.AdequateAlong
#print axioms StrongPerimetralTurning.SpecRelativeHistoryExit
#print axioms StrongPerimetralTurning.ConcreteRegimeExit
#print axioms StrongPerimetralTurning.PerimetralRegimeExit
#print axioms StrongPerimetralTurning.PerimetralRegimeExit.toRegimeExit
#print axioms StrongPerimetralTurning.UniformConcreteRegimeExit
#print axioms StrongPerimetralTurning.UniformPerimetralRegimeExit
#print axioms StrongPerimetralTurning.UniformPerimetralRegimeExit.toUniformRegimeExit
#print axioms StrongPerimetralTurning.UniformPerimetralRegimeExit.atImplementation
#print axioms StrongPerimetralTurning.UniformPerimetralRegimeExit.at_forget
#print axioms StrongPerimetralTurning.UniformPerimetralRegimeExit.at_forget_named
#print axioms StrongPerimetralTurning.oneStepUniformPerimetralRegimeExit
#print axioms StrongPerimetralTurning.oneStepPerimetralRegimeExit
#print axioms StrongPerimetralTurning.oneStepConcreteRegimeExit
#print axioms StrongPerimetralTurning.HistoryAlignmentSpec
#print axioms StrongPerimetralTurning.circularNormativeAdequacy
#print axioms StrongPerimetralTurning.circularRefinement_adequateAlong
#print axioms StrongPerimetralTurning.oneStepSpecRelativeHistoryExit
#print axioms StrongPerimetralTurning.oneStepSpecRelativeHistoryExit_notSpecification
/- AXIOM_AUDIT_END -/
