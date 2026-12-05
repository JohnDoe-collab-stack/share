import ConstitutiveCircularity.Foundation.FormationTree
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ObjectFormer

/-! # Positive object grammar of the constituted quotient target -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

def k1qObjectGrammar (signature : K1qObjectSignature) : PositiveGrammar where
  SortCode := K1qObjectSort
  FormerCode := K1qObjectFormer signature
  arity former := ⟨former.inputs⟩
  output former := former.output

abbrev K1qObjectTree (signature : K1qObjectSignature) :=
  FormationTree (k1qObjectGrammar signature)

abbrev K1qObjectArguments (signature : K1qObjectSignature) :=
  FormationArguments (k1qObjectGrammar signature)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qObjectGrammar
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectArguments
/- AXIOM_AUDIT_END -/
