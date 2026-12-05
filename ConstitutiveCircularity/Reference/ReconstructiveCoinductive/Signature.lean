import ConstitutiveCircularity.Reference.ReconstructiveDependent.RawDerivation

/-!
# Independent coinductive reference signatures

This root extends the already closed independent P15 signature.  Every
coinductive symbol carries a closed base polynomial and the P15 derivation
that formed that exact polynomial.  No reconstructed theory, runtime or
continuation module is imported here.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ReconstructiveDependent

structure ReferenceCoinductiveSignature where
  base : ReferenceSignature
  coalgebraCount : Nat
  polynomial : Fin coalgebraCount → ReferencePolynomial base 0
  polynomialFormed : (symbol : Fin coalgebraCount) →
    ReferenceDerivation base
      (.wellFormedPolynomial .empty (polynomial symbol))

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveSignature
/- AXIOM_AUDIT_END -/
