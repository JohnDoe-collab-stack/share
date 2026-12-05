import ConstitutiveCircularity.Foundation.FormationTree
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectFormer

/-! # Positive object grammar of the constituted canonical-universe target -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

def k1uObjectGrammar (signature : K1uObjectSignature) : PositiveGrammar where
  SortCode := K1uObjectSort
  FormerCode := K1uObjectFormer signature
  arity former := ⟨former.inputs⟩
  output former := former.output

abbrev K1uObjectTree (signature : K1uObjectSignature) :=
  FormationTree (k1uObjectGrammar signature)

abbrev K1uObjectArguments (signature : K1uObjectSignature) :=
  FormationArguments (k1uObjectGrammar signature)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uObjectGrammar
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectArguments
/- AXIOM_AUDIT_END -/
