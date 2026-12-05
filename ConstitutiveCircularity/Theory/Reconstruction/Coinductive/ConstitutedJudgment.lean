import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.NuFormation
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectRoundTrip

/-! # Judgments over constituted `K1Infinity` objects -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The six judgment forms carried exclusively by constituted objects at their
exact intrinsic scope. -/
inductive K1InfinityConstitutedJudgment
    (signature : K1InfinityObjectSignature) : Type
  | wellFormedContext {scope} :
      K1InfinityConstitutedContext signature scope →
        K1InfinityConstitutedJudgment signature
  | wellFormedType {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope →
        K1InfinityConstitutedJudgment signature
  | wellFormedPolynomial {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedPolynomial signature scope →
        K1InfinityConstitutedJudgment signature
  | hasType {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedType signature scope →
        K1InfinityConstitutedJudgment signature
  | equalType {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedType signature scope →
      K1InfinityConstitutedType signature scope →
        K1InfinityConstitutedJudgment signature
  | equalTerm {scope} :
      K1InfinityConstitutedContext signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedTerm signature scope →
      K1InfinityConstitutedType signature scope →
        K1InfinityConstitutedJudgment signature

/-- Produce every component of a source judgment through the canonical
nonidentity object producers. -/
def constituteK1InfinityJudgment
    {signature : K1InfinityObjectSignature} :
    K1InfinityJudgment signature.extension →
      K1InfinityConstitutedJudgment signature
  | .wellFormedContext context =>
      .wellFormedContext (constituteK1InfinityContext context)
  | .wellFormedType context type =>
      .wellFormedType (constituteK1InfinityContext context)
        (constituteK1InfinityType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (constituteK1InfinityContext context)
        (constituteK1InfinityPolynomial code)
  | .hasType context term type =>
      .hasType (constituteK1InfinityContext context)
        (constituteK1InfinityTerm term) (constituteK1InfinityType type)
  | .equalType context left right =>
      .equalType (constituteK1InfinityContext context)
        (constituteK1InfinityType left) (constituteK1InfinityType right)
  | .equalTerm context left right type =>
      .equalTerm (constituteK1InfinityContext context)
        (constituteK1InfinityTerm left) (constituteK1InfinityTerm right)
        (constituteK1InfinityType type)

/-- Calculated downstream projection of every constituted component. -/
def projectK1InfinityJudgment
    {signature : K1InfinityObjectSignature} :
    K1InfinityConstitutedJudgment signature →
      K1InfinityJudgment signature.extension
  | .wellFormedContext context =>
      .wellFormedContext (projectK1InfinityContext context)
  | .wellFormedType context type =>
      .wellFormedType (projectK1InfinityContext context)
        (projectK1InfinityType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (projectK1InfinityContext context)
        (projectK1InfinityPolynomial code)
  | .hasType context term type =>
      .hasType (projectK1InfinityContext context)
        (projectK1InfinityTerm term) (projectK1InfinityType type)
  | .equalType context left right =>
      .equalType (projectK1InfinityContext context)
        (projectK1InfinityType left) (projectK1InfinityType right)
  | .equalTerm context left right type =>
      .equalTerm (projectK1InfinityContext context)
        (projectK1InfinityTerm left) (projectK1InfinityTerm right)
        (projectK1InfinityType type)

@[simp] theorem project_constituteK1InfinityJudgment
    {signature : K1InfinityObjectSignature}
    (judgment : K1InfinityJudgment signature.extension) :
    projectK1InfinityJudgment (constituteK1InfinityJudgment judgment) =
      judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1InfinityJudgment.wellFormedContext
        (projectK1InfinityContext (constituteK1InfinityContext context)) = _
      rw [project_constituteK1InfinityContext]
  | wellFormedType context type =>
      change K1InfinityJudgment.wellFormedType
        (projectK1InfinityContext (constituteK1InfinityContext context))
        (projectK1InfinityType (constituteK1InfinityType type)) = _
      rw [project_constituteK1InfinityContext,
        project_constituteK1InfinityType]
  | wellFormedPolynomial context code =>
      change K1InfinityJudgment.wellFormedPolynomial
        (projectK1InfinityContext (constituteK1InfinityContext context))
        (projectK1InfinityPolynomial
          (constituteK1InfinityPolynomial code)) = _
      rw [project_constituteK1InfinityContext,
        project_constituteK1InfinityPolynomial]
  | hasType context term type =>
      change K1InfinityJudgment.hasType
        (projectK1InfinityContext (constituteK1InfinityContext context))
        (projectK1InfinityTerm (constituteK1InfinityTerm term))
        (projectK1InfinityType (constituteK1InfinityType type)) = _
      rw [project_constituteK1InfinityContext,
        project_constituteK1InfinityTerm, project_constituteK1InfinityType]
  | equalType context left right =>
      change K1InfinityJudgment.equalType
        (projectK1InfinityContext (constituteK1InfinityContext context))
        (projectK1InfinityType (constituteK1InfinityType left))
        (projectK1InfinityType (constituteK1InfinityType right)) = _
      rw [project_constituteK1InfinityContext,
        project_constituteK1InfinityType,
        project_constituteK1InfinityType]
  | equalTerm context left right type =>
      change K1InfinityJudgment.equalTerm
        (projectK1InfinityContext (constituteK1InfinityContext context))
        (projectK1InfinityTerm (constituteK1InfinityTerm left))
        (projectK1InfinityTerm (constituteK1InfinityTerm right))
        (projectK1InfinityType (constituteK1InfinityType type)) = _
      rw [project_constituteK1InfinityContext,
        project_constituteK1InfinityTerm,
        project_constituteK1InfinityTerm,
        project_constituteK1InfinityType]

@[simp] theorem constitute_projectK1InfinityJudgment
    {signature : K1InfinityObjectSignature}
    (judgment : K1InfinityConstitutedJudgment signature) :
    constituteK1InfinityJudgment (projectK1InfinityJudgment judgment) =
      judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1InfinityConstitutedJudgment.wellFormedContext
        (constituteK1InfinityContext (projectK1InfinityContext context)) = _
      rw [constitute_projectK1InfinityContext]
  | wellFormedType context type =>
      change K1InfinityConstitutedJudgment.wellFormedType
        (constituteK1InfinityContext (projectK1InfinityContext context))
        (constituteK1InfinityType (projectK1InfinityType type)) = _
      rw [constitute_projectK1InfinityContext,
        constitute_projectK1InfinityType]
  | wellFormedPolynomial context code =>
      change K1InfinityConstitutedJudgment.wellFormedPolynomial
        (constituteK1InfinityContext (projectK1InfinityContext context))
        (constituteK1InfinityPolynomial
          (projectK1InfinityPolynomial code)) = _
      rw [constitute_projectK1InfinityContext,
        constitute_projectK1InfinityPolynomial]
  | hasType context term type =>
      change K1InfinityConstitutedJudgment.hasType
        (constituteK1InfinityContext (projectK1InfinityContext context))
        (constituteK1InfinityTerm (projectK1InfinityTerm term))
        (constituteK1InfinityType (projectK1InfinityType type)) = _
      rw [constitute_projectK1InfinityContext,
        constitute_projectK1InfinityTerm, constitute_projectK1InfinityType]
  | equalType context left right =>
      change K1InfinityConstitutedJudgment.equalType
        (constituteK1InfinityContext (projectK1InfinityContext context))
        (constituteK1InfinityType (projectK1InfinityType left))
        (constituteK1InfinityType (projectK1InfinityType right)) = _
      rw [constitute_projectK1InfinityContext,
        constitute_projectK1InfinityType,
        constitute_projectK1InfinityType]
  | equalTerm context left right type =>
      change K1InfinityConstitutedJudgment.equalTerm
        (constituteK1InfinityContext (projectK1InfinityContext context))
        (constituteK1InfinityTerm (projectK1InfinityTerm left))
        (constituteK1InfinityTerm (projectK1InfinityTerm right))
        (constituteK1InfinityType (projectK1InfinityType type)) = _
      rw [constitute_projectK1InfinityContext,
        constitute_projectK1InfinityTerm,
        constitute_projectK1InfinityTerm,
        constitute_projectK1InfinityType]

/-- Decidable equality of target judgments is calculated through their exact
source projections. -/
def k1InfinityConstitutedJudgmentEquality
    {signature : K1InfinityObjectSignature}
    (left right : K1InfinityConstitutedJudgment signature) :
    Decidable (left = right) :=
  match k1InfinityJudgmentEquality
      (projectK1InfinityJudgment left) (projectK1InfinityJudgment right) with
  | isTrue exact => isTrue
      ((constitute_projectK1InfinityJudgment left).symm.trans
        ((congrArg constituteK1InfinityJudgment exact).trans
          (constitute_projectK1InfinityJudgment right)))
  | isFalse different => isFalse (fun same =>
      different (congrArg projectK1InfinityJudgment same))

theorem constituteK1InfinityJudgment_injective
    {signature : K1InfinityObjectSignature} :
    Function.Injective (@constituteK1InfinityJudgment signature) := by
  intro left right exact
  have projected := congrArg projectK1InfinityJudgment exact
  simpa only [project_constituteK1InfinityJudgment] using projected

theorem projectK1InfinityJudgment_injective
    {signature : K1InfinityObjectSignature} :
    Function.Injective (@projectK1InfinityJudgment signature) := by
  intro left right exact
  have constituted := congrArg constituteK1InfinityJudgment exact
  simpa only [constitute_projectK1InfinityJudgment] using constituted

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityConstitutedJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedJudgmentEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityJudgment_injective
/- AXIOM_AUDIT_END -/
