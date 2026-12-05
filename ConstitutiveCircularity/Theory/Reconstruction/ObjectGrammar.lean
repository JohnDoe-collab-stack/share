import ConstitutiveCircularity.Foundation.FormationTree
import ConstitutiveCircularity.Theory.Reconstruction.ObjectFormer
import ConstitutiveCircularity.Theory.Reconstruction.ReconstructibleTheory

/-!
# Exact scoped positive grammar of constituted `K1p` objects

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
def k1pObjectGrammar (signature : K1pBindingSignature) : PositiveGrammar where
  SortCode := K1pObjectSort
  FormerCode := K1pObjectFormer signature
  arity former := ⟨former.inputs⟩
  output former := former.output

/-- Formation trees of the exact target grammar. -/
abbrev K1pObjectTree
    (signature : K1pBindingSignature) (sort : K1pObjectSort) : Type :=
  FormationTree (k1pObjectGrammar signature) sort

/-- Ordered premise trees of the exact target grammar. -/
abbrev K1pObjectArguments
    (signature : K1pBindingSignature) (inputs : List K1pObjectSort) : Type :=
  FormationArguments (k1pObjectGrammar signature) inputs

@[simp] theorem k1pObjectGrammar_inputs
    {signature : K1pBindingSignature}
    (former : K1pObjectFormer signature) :
    (k1pObjectGrammar signature).arity former = ⟨former.inputs⟩ :=
  rfl

@[simp] theorem k1pObjectGrammar_output
    {signature : K1pBindingSignature}
    (former : K1pObjectFormer signature) :
    (k1pObjectGrammar signature).output former = former.output :=
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pObjectGrammar
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pObjectGrammar_inputs
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pObjectGrammar_output
/- AXIOM_AUDIT_END -/
