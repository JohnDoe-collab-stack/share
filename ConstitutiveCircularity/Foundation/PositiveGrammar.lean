import ConstitutiveCircularity.Foundation.PositiveArity

/-!
# Strictly positive grammars

A positive grammar receives its sorts and former codes positively.  Each
former supplies a finite ordered list of input sorts and one output sort.
There is no host predicate capable of admitting an additional formation.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uSort uFormer

set_option linter.checkUnivs false in
/-- A many-sorted strictly positive grammar with finite arities.  The sort and
former levels deliberately remain independent even though the structure
itself necessarily lives in their maximum. -/
structure PositiveGrammar where
  SortCode : Type uSort
  FormerCode : Type uFormer
  arity : FormerCode → PositiveArity SortCode
  output : FormerCode → SortCode

end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveGrammar
/- AXIOM_AUDIT_END -/
