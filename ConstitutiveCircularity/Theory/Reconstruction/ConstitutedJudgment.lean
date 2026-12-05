import ConstitutiveCircularity.Theory.Reconstruction.ObjectRoundTrip

/-!
# Judgments over constituted `K1p` objects

Every component of a target judgment is an object actually produced by the
canonical P9 target.  Projection and constitution are calculated component by
component and form an exact constructive retraction in both directions.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The six judgment forms of `K1p`, now carried exclusively by constituted
objects at their exact intrinsic scope. -/
inductive K1pConstitutedJudgment
    (signature : K1pBindingSignature) : Type
  | wellFormedContext {scope} :
      ConstitutedContext signature scope → K1pConstitutedJudgment signature
  | wellFormedType {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope → K1pConstitutedJudgment signature
  | wellFormedPolynomial {scope} :
      ConstitutedContext signature scope →
      ConstitutedPolynomial signature scope →
      K1pConstitutedJudgment signature
  | hasType {scope} :
      ConstitutedContext signature scope →
      ConstitutedTerm signature scope →
      ConstitutedType signature scope → K1pConstitutedJudgment signature
  | equalType {scope} :
      ConstitutedContext signature scope →
      ConstitutedType signature scope →
      ConstitutedType signature scope → K1pConstitutedJudgment signature
  | equalTerm {scope} :
      ConstitutedContext signature scope →
      ConstitutedTerm signature scope →
      ConstitutedTerm signature scope →
      ConstitutedType signature scope → K1pConstitutedJudgment signature

/-- Produce every component of a source judgment through the canonical P9
object producers. -/
def constituteJudgment {signature : K1pBindingSignature} :
    K1pJudgment signature → K1pConstitutedJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (constituteContext context)
  | .wellFormedType context type =>
      .wellFormedType (constituteContext context) (constituteType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial
        (constituteContext context) (constitutePolynomial code)
  | .hasType context term type =>
      .hasType (constituteContext context)
        (constituteTerm term) (constituteType type)
  | .equalType context left right =>
      .equalType (constituteContext context)
        (constituteType left) (constituteType right)
  | .equalTerm context left right type =>
      .equalTerm (constituteContext context)
        (constituteTerm left) (constituteTerm right) (constituteType type)

/-- Calculated downstream projection of every component of a constituted
judgment. -/
def projectJudgment {signature : K1pBindingSignature} :
    K1pConstitutedJudgment signature → K1pJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (projectContext context)
  | .wellFormedType context type =>
      .wellFormedType (projectContext context) (projectType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial
        (projectContext context) (projectPolynomial code)
  | .hasType context term type =>
      .hasType (projectContext context)
        (projectTerm term) (projectType type)
  | .equalType context left right =>
      .equalType (projectContext context)
        (projectType left) (projectType right)
  | .equalTerm context left right type =>
      .equalTerm (projectContext context)
        (projectTerm left) (projectTerm right) (projectType type)

@[simp] theorem project_constituteJudgment
    {signature : K1pBindingSignature}
    (judgment : K1pJudgment signature) :
    projectJudgment (constituteJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1pJudgment.wellFormedContext
        (projectContext (constituteContext context)) =
          K1pJudgment.wellFormedContext context
      rw [project_constituteContext]
  | wellFormedType context type =>
      change K1pJudgment.wellFormedType
        (projectContext (constituteContext context))
        (projectType (constituteType type)) =
          K1pJudgment.wellFormedType context type
      rw [project_constituteContext, project_constituteType]
  | wellFormedPolynomial context code =>
      change K1pJudgment.wellFormedPolynomial
        (projectContext (constituteContext context))
        (projectPolynomial (constitutePolynomial code)) =
          K1pJudgment.wellFormedPolynomial context code
      rw [project_constituteContext, project_constitutePolynomial]
  | hasType context term type =>
      change K1pJudgment.hasType
        (projectContext (constituteContext context))
        (projectTerm (constituteTerm term))
        (projectType (constituteType type)) =
          K1pJudgment.hasType context term type
      rw [project_constituteContext, project_constituteTerm,
        project_constituteType]
  | equalType context left right =>
      change K1pJudgment.equalType
        (projectContext (constituteContext context))
        (projectType (constituteType left))
        (projectType (constituteType right)) =
          K1pJudgment.equalType context left right
      rw [project_constituteContext, project_constituteType,
        project_constituteType]
  | equalTerm context left right type =>
      change K1pJudgment.equalTerm
        (projectContext (constituteContext context))
        (projectTerm (constituteTerm left))
        (projectTerm (constituteTerm right))
        (projectType (constituteType type)) =
          K1pJudgment.equalTerm context left right type
      rw [project_constituteContext, project_constituteTerm,
        project_constituteTerm, project_constituteType]

@[simp] theorem constitute_projectJudgment
    {signature : K1pBindingSignature}
    (judgment : K1pConstitutedJudgment signature) :
    constituteJudgment (projectJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1pConstitutedJudgment.wellFormedContext
        (constituteContext (projectContext context)) =
          K1pConstitutedJudgment.wellFormedContext context
      rw [constitute_projectContext]
  | wellFormedType context type =>
      change K1pConstitutedJudgment.wellFormedType
        (constituteContext (projectContext context))
        (constituteType (projectType type)) =
          K1pConstitutedJudgment.wellFormedType context type
      rw [constitute_projectContext, constitute_projectType]
  | wellFormedPolynomial context code =>
      change K1pConstitutedJudgment.wellFormedPolynomial
        (constituteContext (projectContext context))
        (constitutePolynomial (projectPolynomial code)) =
          K1pConstitutedJudgment.wellFormedPolynomial context code
      rw [constitute_projectContext, constitute_projectPolynomial]
  | hasType context term type =>
      change K1pConstitutedJudgment.hasType
        (constituteContext (projectContext context))
        (constituteTerm (projectTerm term))
        (constituteType (projectType type)) =
          K1pConstitutedJudgment.hasType context term type
      rw [constitute_projectContext, constitute_projectTerm,
        constitute_projectType]
  | equalType context left right =>
      change K1pConstitutedJudgment.equalType
        (constituteContext (projectContext context))
        (constituteType (projectType left))
        (constituteType (projectType right)) =
          K1pConstitutedJudgment.equalType context left right
      rw [constitute_projectContext, constitute_projectType,
        constitute_projectType]
  | equalTerm context left right type =>
      change K1pConstitutedJudgment.equalTerm
        (constituteContext (projectContext context))
        (constituteTerm (projectTerm left))
        (constituteTerm (projectTerm right))
        (constituteType (projectType type)) =
          K1pConstitutedJudgment.equalTerm context left right type
      rw [constitute_projectContext, constitute_projectTerm,
        constitute_projectTerm, constitute_projectType]

/-- Decidable equality of target judgments is calculated through their exact
source projections. -/
def constitutedJudgmentEquality
    {signature : K1pBindingSignature}
    (left right : K1pConstitutedJudgment signature) :
    Decidable (left = right) :=
  match k1pJudgmentEquality (projectJudgment left) (projectJudgment right) with
  | isTrue exact => isTrue
      ((constitute_projectJudgment left).symm.trans
        ((congrArg constituteJudgment exact).trans
          (constitute_projectJudgment right)))
  | isFalse different => isFalse (fun same =>
      different (congrArg projectJudgment same))

theorem constituteJudgment_injective
    {signature : K1pBindingSignature} :
    Function.Injective (@constituteJudgment signature) := by
  intro left right exact
  have projected := congrArg projectJudgment exact
  simpa only [project_constituteJudgment] using projected

theorem projectJudgment_injective
    {signature : K1pBindingSignature} :
    Function.Injective (@projectJudgment signature) := by
  intro left right exact
  have constituted := congrArg constituteJudgment exact
  simpa only [constitute_projectJudgment] using constituted

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pConstitutedJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.projectJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedJudgmentEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectJudgment_injective
/- AXIOM_AUDIT_END -/
