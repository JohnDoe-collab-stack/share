import ConstitutiveCircularity.Theory.Reconstruction.ReconstructibleTheory

/-! # Finite formed signatures for the coinductive extension `K₁∞` -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- A finite family of closed, formed strictly-positive polynomial codes.
These are the only coinductive symbols admitted by one extension. -/
structure K1InfinitySignature (base : ReconstructibleTheory) where
  coalgebraCount : Nat
  polynomial : Fin coalgebraCount →
    K1pPolynomialCode base.signature 0
  polynomialFormed : (symbol : Fin coalgebraCount) →
    K1pChecking.Derivation base.signature
      (.wellFormedPolynomial .empty (polynomial symbol))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySignature
/- AXIOM_AUDIT_END -/
