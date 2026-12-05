import ConstitutiveCircularity.Reference.FinitaryDependent.Adapter
import ConstitutiveCircularity.Theory.Model.OnePoint

/-!
# Execution model for the closed beta reference

Operational execution uses the canonical one-point model.  The separate model
with an empty base carrier remains the authority for relative non-triviality.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceExecutableModel : Model referenceTheory.toPresentation :=
  onePointModel referenceTheory.toPresentation

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceExecutableModel
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
