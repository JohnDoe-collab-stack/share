import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ObjectRoundTrip
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.SyntaxEncoding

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
inductive K1qConstitutedJudgment
    (signature : K1qObjectSignature) : Type
  | wellFormedContext {scope} :
      K1qConstitutedContext signature scope → K1qConstitutedJudgment signature
  | wellFormedType {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedType signature scope → K1qConstitutedJudgment signature
  | wellFormedPolynomial {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedPolynomial signature scope →
      K1qConstitutedJudgment signature
  | hasType {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedType signature scope → K1qConstitutedJudgment signature
  | equalType {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedType signature scope →
      K1qConstitutedType signature scope → K1qConstitutedJudgment signature
  | equalTerm {scope} :
      K1qConstitutedContext signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedTerm signature scope →
      K1qConstitutedType signature scope → K1qConstitutedJudgment signature

/-- Produce every component of a source judgment through the canonical P9
object producers. -/
def constituteK1qJudgment {signature : K1qObjectSignature} :
    K1qJudgment signature.extension → K1qConstitutedJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (constituteK1qContext context)
  | .wellFormedType context type =>
      .wellFormedType (constituteK1qContext context) (constituteK1qType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial
        (constituteK1qContext context) (constituteK1qPolynomial code)
  | .hasType context term type =>
      .hasType (constituteK1qContext context)
        (constituteK1qTerm term) (constituteK1qType type)
  | .equalType context left right =>
      .equalType (constituteK1qContext context)
        (constituteK1qType left) (constituteK1qType right)
  | .equalTerm context left right type =>
      .equalTerm (constituteK1qContext context)
        (constituteK1qTerm left) (constituteK1qTerm right) (constituteK1qType type)

/-- Calculated downstream projection of every component of a constituted
judgment. -/
def projectK1qJudgment {signature : K1qObjectSignature} :
    K1qConstitutedJudgment signature → K1qJudgment signature.extension
  | .wellFormedContext context =>
      .wellFormedContext (projectK1qContext context)
  | .wellFormedType context type =>
      .wellFormedType (projectK1qContext context) (projectK1qType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial
        (projectK1qContext context) (projectK1qPolynomial code)
  | .hasType context term type =>
      .hasType (projectK1qContext context)
        (projectK1qTerm term) (projectK1qType type)
  | .equalType context left right =>
      .equalType (projectK1qContext context)
        (projectK1qType left) (projectK1qType right)
  | .equalTerm context left right type =>
      .equalTerm (projectK1qContext context)
        (projectK1qTerm left) (projectK1qTerm right) (projectK1qType type)

@[simp] theorem project_constituteK1qJudgment
    {signature : K1qObjectSignature}
    (judgment : K1qJudgment signature.extension) :
    projectK1qJudgment (constituteK1qJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1qJudgment.wellFormedContext
        (projectK1qContext (constituteK1qContext context)) =
          K1qJudgment.wellFormedContext context
      rw [project_constituteK1qContext]
  | wellFormedType context type =>
      change K1qJudgment.wellFormedType
        (projectK1qContext (constituteK1qContext context))
        (projectK1qType (constituteK1qType type)) =
          K1qJudgment.wellFormedType context type
      rw [project_constituteK1qContext, project_constituteK1qType]
  | wellFormedPolynomial context code =>
      change K1qJudgment.wellFormedPolynomial
        (projectK1qContext (constituteK1qContext context))
        (projectK1qPolynomial (constituteK1qPolynomial code)) =
          K1qJudgment.wellFormedPolynomial context code
      rw [project_constituteK1qContext, project_constituteK1qPolynomial]
  | hasType context term type =>
      change K1qJudgment.hasType
        (projectK1qContext (constituteK1qContext context))
        (projectK1qTerm (constituteK1qTerm term))
        (projectK1qType (constituteK1qType type)) =
          K1qJudgment.hasType context term type
      rw [project_constituteK1qContext, project_constituteK1qTerm,
        project_constituteK1qType]
  | equalType context left right =>
      change K1qJudgment.equalType
        (projectK1qContext (constituteK1qContext context))
        (projectK1qType (constituteK1qType left))
        (projectK1qType (constituteK1qType right)) =
          K1qJudgment.equalType context left right
      rw [project_constituteK1qContext, project_constituteK1qType,
        project_constituteK1qType]
  | equalTerm context left right type =>
      change K1qJudgment.equalTerm
        (projectK1qContext (constituteK1qContext context))
        (projectK1qTerm (constituteK1qTerm left))
        (projectK1qTerm (constituteK1qTerm right))
        (projectK1qType (constituteK1qType type)) =
          K1qJudgment.equalTerm context left right type
      rw [project_constituteK1qContext, project_constituteK1qTerm,
        project_constituteK1qTerm, project_constituteK1qType]

@[simp] theorem constitute_projectK1qJudgment
    {signature : K1qObjectSignature}
    (judgment : K1qConstitutedJudgment signature) :
    constituteK1qJudgment (projectK1qJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1qConstitutedJudgment.wellFormedContext
        (constituteK1qContext (projectK1qContext context)) =
          K1qConstitutedJudgment.wellFormedContext context
      rw [constitute_projectK1qContext]
  | wellFormedType context type =>
      change K1qConstitutedJudgment.wellFormedType
        (constituteK1qContext (projectK1qContext context))
        (constituteK1qType (projectK1qType type)) =
          K1qConstitutedJudgment.wellFormedType context type
      rw [constitute_projectK1qContext, constitute_projectK1qType]
  | wellFormedPolynomial context code =>
      change K1qConstitutedJudgment.wellFormedPolynomial
        (constituteK1qContext (projectK1qContext context))
        (constituteK1qPolynomial (projectK1qPolynomial code)) =
          K1qConstitutedJudgment.wellFormedPolynomial context code
      rw [constitute_projectK1qContext, constitute_projectK1qPolynomial]
  | hasType context term type =>
      change K1qConstitutedJudgment.hasType
        (constituteK1qContext (projectK1qContext context))
        (constituteK1qTerm (projectK1qTerm term))
        (constituteK1qType (projectK1qType type)) =
          K1qConstitutedJudgment.hasType context term type
      rw [constitute_projectK1qContext, constitute_projectK1qTerm,
        constitute_projectK1qType]
  | equalType context left right =>
      change K1qConstitutedJudgment.equalType
        (constituteK1qContext (projectK1qContext context))
        (constituteK1qType (projectK1qType left))
        (constituteK1qType (projectK1qType right)) =
          K1qConstitutedJudgment.equalType context left right
      rw [constitute_projectK1qContext, constitute_projectK1qType,
        constitute_projectK1qType]
  | equalTerm context left right type =>
      change K1qConstitutedJudgment.equalTerm
        (constituteK1qContext (projectK1qContext context))
        (constituteK1qTerm (projectK1qTerm left))
        (constituteK1qTerm (projectK1qTerm right))
        (constituteK1qType (projectK1qType type)) =
          K1qConstitutedJudgment.equalTerm context left right type
      rw [constitute_projectK1qContext, constitute_projectK1qTerm,
        constitute_projectK1qTerm, constitute_projectK1qType]

/-- Decidable equality of target judgments is calculated through their exact
source projections. -/
def k1qConstitutedJudgmentEquality
    {signature : K1qObjectSignature}
    (left right : K1qConstitutedJudgment signature) :
    Decidable (left = right) :=
  match k1qJudgmentEquality (projectK1qJudgment left) (projectK1qJudgment right) with
  | isTrue exact => isTrue
      ((constitute_projectK1qJudgment left).symm.trans
        ((congrArg constituteK1qJudgment exact).trans
          (constitute_projectK1qJudgment right)))
  | isFalse different => isFalse (fun same =>
      different (congrArg projectK1qJudgment same))

theorem constituteK1qJudgment_injective
    {signature : K1qObjectSignature} :
    Function.Injective (@constituteK1qJudgment signature) := by
  intro left right exact
  have projected := congrArg projectK1qJudgment exact
  simpa only [project_constituteK1qJudgment] using projected

theorem projectK1qJudgment_injective
    {signature : K1qObjectSignature} :
    Function.Injective (@projectK1qJudgment signature) := by
  intro left right exact
  have constituted := congrArg constituteK1qJudgment exact
  simpa only [constitute_projectK1qJudgment] using constituted

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qConstitutedJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedJudgmentEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1qJudgment_injective
/- AXIOM_AUDIT_END -/
