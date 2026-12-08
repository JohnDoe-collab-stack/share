import ConstitutiveCircularity.Foundation.EffectiveQuotientPresentation
import ConstitutiveCircularity.Continuation.SplitProjection

/-!
# Effective presentations of split projection fibers

The relation records exactly the equality produced by one projection.  A
positive split projection then supplies the canonical representatives needed
by the generic effective-quotient authority.  No contract, realization or
latent structure is used here.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures

universe uSource uMemory

/-- Proof-relevant membership in one fiber of a supplied projection. -/
structure ProjectionFiberRelation
    {Source : Type uSource} {Memory : Type uMemory}
    (project : Source → Memory)
    (left right : Source) : Type where
  sameMemory : project left = project right

namespace ProjectionFiberRelation

variable
  {Source : Type uSource} {Memory : Type uMemory}
  {project : Source → Memory}

/-- Fiber witnesses have no hidden data beyond their equality witness. -/
theorem proof_irrelevant
    {left right : Source}
    (first second : ProjectionFiberRelation project left right) :
    first = second := by
  cases first with
  | mk firstSame =>
      cases second with
      | mk secondSame =>
          exact congrArg ProjectionFiberRelation.mk
            (Subsingleton.elim firstSame secondSame)

end ProjectionFiberRelation

/-- The effective quotient presentation determined by one positive section. -/
def effectiveProjectionQuotient
    {Source : Type uSource} {Memory : Type uMemory}
    {project : Source → Memory}
    (split : SplitProjection project) :
    ConstitutiveReconstruction.EffectiveQuotientPresentation
      Source (ProjectionFiberRelation project) Memory where
  normalize := project
  representative := split.source
  representativeNormalizes := split.source_exact
  relatedNormalizes := fun related => related.sameMemory
  relatedOfSameNormal := fun sameMemory => ⟨sameMemory⟩

end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProjectionFiberRelation
#print axioms ConstitutiveSearch.ContinuationSignatures.ProjectionFiberRelation.proof_irrelevant
#print axioms ConstitutiveSearch.ContinuationSignatures.effectiveProjectionQuotient
/- AXIOM_AUDIT_END -/
