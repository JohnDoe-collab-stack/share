import ConstitutiveCircularity.Theory.Reconstruction.Sort

/-!
# Positive binding signatures

A signature supplies a finite family of relation symbols and the exact number
of arguments received by each symbol.  Relation application will later carry
an intrinsically length-indexed family of typed arguments; no host predicate
admits extra arguments.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- The variable part of a `K1p` signature.  All other formers of the first
fragment are fixed by `K1pFormerCode`. -/
structure K1pBindingSignature where
  relationCount : Nat
  relationArity : Fin relationCount → Nat

/-- The signature with no primitive relation symbols. -/
def K1pBindingSignature.empty : K1pBindingSignature where
  relationCount := 0
  relationArity := Fin.elim0

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pBindingSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pBindingSignature.empty
/- AXIOM_AUDIT_END -/
