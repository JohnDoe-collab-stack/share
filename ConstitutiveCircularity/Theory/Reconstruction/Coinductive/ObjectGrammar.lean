import ConstitutiveCircularity.Foundation.FormationTree
import ConstitutiveCircularity.Theory.Reconstruction.ReconstructibleTheory
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectFormer

/-!
# Exact scoped positive grammar of constituted coinductive `K1Infinity` objects

This is the binding-aware target grammar required by P9.  It is a second,
exact instantiation of the generic P7 mechanism.  The P8 grammar that forgets
binding depths remains the upstream classification authority.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- Exact positive grammar of constituted contexts, types, terms and
polynomials. -/
def k1InfinityObjectGrammar (signature : K1InfinityObjectSignature) : PositiveGrammar where
  SortCode := K1InfinityObjectSort
  FormerCode := K1InfinityObjectFormer signature
  arity former := ⟨former.inputs⟩
  output former := former.output

/-- Formation trees of the exact target grammar. -/
abbrev K1InfinityObjectTree
    (signature : K1InfinityObjectSignature) (sort : K1InfinityObjectSort) : Type :=
  FormationTree (k1InfinityObjectGrammar signature) sort

/-- Ordered premise trees of the exact target grammar. -/
abbrev K1InfinityObjectArguments
    (signature : K1InfinityObjectSignature) (inputs : List K1InfinityObjectSort) : Type :=
  FormationArguments (k1InfinityObjectGrammar signature) inputs

@[simp] theorem k1InfinityObjectGrammar_inputs
    {signature : K1InfinityObjectSignature}
    (former : K1InfinityObjectFormer signature) :
    (k1InfinityObjectGrammar signature).arity former = ⟨former.inputs⟩ :=
  rfl

@[simp] theorem k1InfinityObjectGrammar_output
    {signature : K1InfinityObjectSignature}
    (former : K1InfinityObjectFormer signature) :
    (k1InfinityObjectGrammar signature).output former = former.output :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityObjectGrammar
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityObjectGrammar_inputs
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityObjectGrammar_output
/- AXIOM_AUDIT_END -/
