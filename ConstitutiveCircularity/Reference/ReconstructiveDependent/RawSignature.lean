import Init

/-!
# Independent finite relation signatures

This module is the root of the reconstructive dependent reference.  It does
not import the common theory or the canonical reconstruction.  A signature
only supplies a finite family of relation symbols and their exact arities.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

structure ReferenceSignature where
  relationCount : Nat
  relationArity : Fin relationCount → Nat

def ReferenceSignature.empty : ReferenceSignature where
  relationCount := 0
  relationArity := Fin.elim0

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceSignature
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceSignature.empty
/- AXIOM_AUDIT_END -/
