import ConstitutiveCircularity.Foundation.ExactTypeTransport

/-!
# Constructively split projections

A split projection positively supplies one source representative for every
memory value.  It is a generic common-layer object and carries no contract or
numerical assumption.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures

universe uSource uMemory

structure SplitProjection
    {Source : Type uSource} {Memory : Type uMemory}
    (project : Source → Memory) where
  representative : (memory : Memory) →
    { source : Source // project source = memory }

namespace SplitProjection

def source
    {Source : Type uSource} {Memory : Type uMemory}
    {project : Source → Memory}
    (split : SplitProjection project)
    (memory : Memory) : Source :=
  (split.representative memory).1

theorem source_exact
    {Source : Type uSource} {Memory : Type uMemory}
    {project : Source → Memory}
    (split : SplitProjection project)
    (memory : Memory) :
    project (split.source memory) = memory :=
  (split.representative memory).2

end SplitProjection
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.SplitProjection
#print axioms ConstitutiveSearch.ContinuationSignatures.SplitProjection.source
#print axioms ConstitutiveSearch.ContinuationSignatures.SplitProjection.source_exact
/- AXIOM_AUDIT_END -/
