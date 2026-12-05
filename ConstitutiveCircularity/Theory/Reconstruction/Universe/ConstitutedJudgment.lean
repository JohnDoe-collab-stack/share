import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectRoundTrip
import ConstitutiveCircularity.Theory.Reconstruction.Universe.SyntaxEncoding

/-!
# Judgments over constituted `K1u` objects

Every component of a target judgment is an object actually produced by the
canonical P9 target.  Projection and constitution are calculated component by
component and form an exact constructive retraction in both directions.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The seven judgment forms of `K1u`, now carried exclusively by constituted
objects at their exact intrinsic scope. -/
inductive K1uConstitutedJudgment
    (signature : K1uObjectSignature) : Type
  | wellFormedContext {scope} :
      K1uConstitutedContext signature scope → K1uConstitutedJudgment signature
  | wellFormedType {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope → K1uConstitutedJudgment signature
  | wellFormedPolynomial {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedPolynomial signature scope →
      K1uConstitutedJudgment signature
  | wellFormedCode {scope level} :
      K1uConstitutedContext signature scope →
      K1uConstitutedCanonicalCode signature scope level →
      K1uConstitutedJudgment signature
  | hasType {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedType signature scope → K1uConstitutedJudgment signature
  | equalType {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedType signature scope →
      K1uConstitutedType signature scope → K1uConstitutedJudgment signature
  | equalTerm {scope} :
      K1uConstitutedContext signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedTerm signature scope →
      K1uConstitutedType signature scope → K1uConstitutedJudgment signature

/-- Produce every component of a source judgment through the canonical P9
object producers. -/
def constituteK1uJudgment {signature : K1uObjectSignature} :
    K1uJudgment signature.extension → K1uConstitutedJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (constituteK1uContext context)
  | .wellFormedType context type =>
      .wellFormedType (constituteK1uContext context) (constituteK1uType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial
        (constituteK1uContext context) (constituteK1uPolynomial code)
  | .wellFormedCode context code =>
      .wellFormedCode
        (constituteK1uContext context) (constituteK1uCanonicalCode code)
  | .hasType context term type =>
      .hasType (constituteK1uContext context)
        (constituteK1uTerm term) (constituteK1uType type)
  | .equalType context left right =>
      .equalType (constituteK1uContext context)
        (constituteK1uType left) (constituteK1uType right)
  | .equalTerm context left right type =>
      .equalTerm (constituteK1uContext context)
        (constituteK1uTerm left) (constituteK1uTerm right) (constituteK1uType type)

/-- Calculated downstream projection of every component of a constituted
judgment. -/
def projectK1uJudgment {signature : K1uObjectSignature} :
    K1uConstitutedJudgment signature → K1uJudgment signature.extension
  | .wellFormedContext context =>
      .wellFormedContext (projectK1uContext context)
  | .wellFormedType context type =>
      .wellFormedType (projectK1uContext context) (projectK1uType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial
        (projectK1uContext context) (projectK1uPolynomial code)
  | .wellFormedCode context code =>
      .wellFormedCode
        (projectK1uContext context) (projectK1uCanonicalCode code)
  | .hasType context term type =>
      .hasType (projectK1uContext context)
        (projectK1uTerm term) (projectK1uType type)
  | .equalType context left right =>
      .equalType (projectK1uContext context)
        (projectK1uType left) (projectK1uType right)
  | .equalTerm context left right type =>
      .equalTerm (projectK1uContext context)
        (projectK1uTerm left) (projectK1uTerm right) (projectK1uType type)

@[simp] theorem project_constituteK1uJudgment
    {signature : K1uObjectSignature}
    (judgment : K1uJudgment signature.extension) :
    projectK1uJudgment (constituteK1uJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1uJudgment.wellFormedContext
        (projectK1uContext (constituteK1uContext context)) =
          K1uJudgment.wellFormedContext context
      rw [project_constituteK1uContext]
  | wellFormedType context type =>
      change K1uJudgment.wellFormedType
        (projectK1uContext (constituteK1uContext context))
        (projectK1uType (constituteK1uType type)) =
          K1uJudgment.wellFormedType context type
      rw [project_constituteK1uContext, project_constituteK1uType]
  | wellFormedPolynomial context code =>
      change K1uJudgment.wellFormedPolynomial
        (projectK1uContext (constituteK1uContext context))
        (projectK1uPolynomial (constituteK1uPolynomial code)) =
          K1uJudgment.wellFormedPolynomial context code
      rw [project_constituteK1uContext, project_constituteK1uPolynomial]
  | wellFormedCode context code =>
      change K1uJudgment.wellFormedCode
        (projectK1uContext (constituteK1uContext context))
        (projectK1uCanonicalCode (constituteK1uCanonicalCode code)) =
          K1uJudgment.wellFormedCode context code
      rw [project_constituteK1uContext, project_constituteK1uCanonicalCode]
  | hasType context term type =>
      change K1uJudgment.hasType
        (projectK1uContext (constituteK1uContext context))
        (projectK1uTerm (constituteK1uTerm term))
        (projectK1uType (constituteK1uType type)) =
          K1uJudgment.hasType context term type
      rw [project_constituteK1uContext, project_constituteK1uTerm,
        project_constituteK1uType]
  | equalType context left right =>
      change K1uJudgment.equalType
        (projectK1uContext (constituteK1uContext context))
        (projectK1uType (constituteK1uType left))
        (projectK1uType (constituteK1uType right)) =
          K1uJudgment.equalType context left right
      rw [project_constituteK1uContext, project_constituteK1uType,
        project_constituteK1uType]
  | equalTerm context left right type =>
      change K1uJudgment.equalTerm
        (projectK1uContext (constituteK1uContext context))
        (projectK1uTerm (constituteK1uTerm left))
        (projectK1uTerm (constituteK1uTerm right))
        (projectK1uType (constituteK1uType type)) =
          K1uJudgment.equalTerm context left right type
      rw [project_constituteK1uContext, project_constituteK1uTerm,
        project_constituteK1uTerm, project_constituteK1uType]

@[simp] theorem constitute_projectK1uJudgment
    {signature : K1uObjectSignature}
    (judgment : K1uConstitutedJudgment signature) :
    constituteK1uJudgment (projectK1uJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1uConstitutedJudgment.wellFormedContext
        (constituteK1uContext (projectK1uContext context)) =
          K1uConstitutedJudgment.wellFormedContext context
      rw [constitute_projectK1uContext]
  | wellFormedType context type =>
      change K1uConstitutedJudgment.wellFormedType
        (constituteK1uContext (projectK1uContext context))
        (constituteK1uType (projectK1uType type)) =
          K1uConstitutedJudgment.wellFormedType context type
      rw [constitute_projectK1uContext, constitute_projectK1uType]
  | wellFormedPolynomial context code =>
      change K1uConstitutedJudgment.wellFormedPolynomial
        (constituteK1uContext (projectK1uContext context))
        (constituteK1uPolynomial (projectK1uPolynomial code)) =
          K1uConstitutedJudgment.wellFormedPolynomial context code
      rw [constitute_projectK1uContext, constitute_projectK1uPolynomial]
  | wellFormedCode context code =>
      change K1uConstitutedJudgment.wellFormedCode
        (constituteK1uContext (projectK1uContext context))
        (constituteK1uCanonicalCode (projectK1uCanonicalCode code)) =
          K1uConstitutedJudgment.wellFormedCode context code
      rw [constitute_projectK1uContext, constitute_projectK1uCanonicalCode]
  | hasType context term type =>
      change K1uConstitutedJudgment.hasType
        (constituteK1uContext (projectK1uContext context))
        (constituteK1uTerm (projectK1uTerm term))
        (constituteK1uType (projectK1uType type)) =
          K1uConstitutedJudgment.hasType context term type
      rw [constitute_projectK1uContext, constitute_projectK1uTerm,
        constitute_projectK1uType]
  | equalType context left right =>
      change K1uConstitutedJudgment.equalType
        (constituteK1uContext (projectK1uContext context))
        (constituteK1uType (projectK1uType left))
        (constituteK1uType (projectK1uType right)) =
          K1uConstitutedJudgment.equalType context left right
      rw [constitute_projectK1uContext, constitute_projectK1uType,
        constitute_projectK1uType]
  | equalTerm context left right type =>
      change K1uConstitutedJudgment.equalTerm
        (constituteK1uContext (projectK1uContext context))
        (constituteK1uTerm (projectK1uTerm left))
        (constituteK1uTerm (projectK1uTerm right))
        (constituteK1uType (projectK1uType type)) =
          K1uConstitutedJudgment.equalTerm context left right type
      rw [constitute_projectK1uContext, constitute_projectK1uTerm,
        constitute_projectK1uTerm, constitute_projectK1uType]

/-- Decidable equality of target judgments is calculated through their exact
source projections. -/
def k1uConstitutedJudgmentEquality
    {signature : K1uObjectSignature}
    (left right : K1uConstitutedJudgment signature) :
    Decidable (left = right) :=
  match k1uJudgmentEquality (projectK1uJudgment left) (projectK1uJudgment right) with
  | isTrue exact => isTrue
      ((constitute_projectK1uJudgment left).symm.trans
        ((congrArg constituteK1uJudgment exact).trans
          (constitute_projectK1uJudgment right)))
  | isFalse different => isFalse (fun same =>
      different (congrArg projectK1uJudgment same))

theorem constituteK1uJudgment_injective
    {signature : K1uObjectSignature} :
    Function.Injective (@constituteK1uJudgment signature) := by
  intro left right exact
  have projected := congrArg projectK1uJudgment exact
  simpa only [project_constituteK1uJudgment] using projected

theorem projectK1uJudgment_injective
    {signature : K1uObjectSignature} :
    Function.Injective (@projectK1uJudgment signature) := by
  intro left right exact
  have constituted := congrArg constituteK1uJudgment exact
  simpa only [constitute_projectK1uJudgment] using constituted

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uConstitutedJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uConstitutedJudgmentEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1uJudgment_injective
/- AXIOM_AUDIT_END -/
