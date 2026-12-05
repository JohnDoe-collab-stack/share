import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Presentation

/-!
# Finite signatures of closed effective quotients

The signature stores a finite family of fully typed internal presentations.
Raw quotient objects retain only the corresponding finite symbol; they never
duplicate the operations or laws of its presentation.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- A finite family of quotient presentations over one already closed
reconstructible base theory. -/
structure K1qSignature (base : ReconstructibleTheory) : Type 1 where
  presentationCount : Nat
  presentation : Fin presentationCount → K1qClosedPresentation base

/-- The quotient signature with no new quotient symbol. -/
def K1qSignature.empty (base : ReconstructibleTheory) : K1qSignature base where
  presentationCount := 0
  presentation := Fin.elim0

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSignature
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSignature.empty
/- AXIOM_AUDIT_END -/
