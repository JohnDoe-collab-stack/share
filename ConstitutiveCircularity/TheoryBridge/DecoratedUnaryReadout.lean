import ConstitutiveCircularity.Runtime.DecoratedUnaryGeneration
import ConstitutiveCircularity.TheoryBridge.ProducedNaturalReadout

/-!
# Downstream readout of decorated unary productions

The host-natural observation is deliberately downstream of decoration
forgetting.  Its collision theorem is a corollary of the produced-natural
collision and has no role in either contract certificate.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uLabel

namespace DecoratedProducedNatural

variable {Label : Type uLabel}

def readDecoratedNat (source : DecoratedProducedNatural Label) : Nat :=
  ProducedNatural.readNat source.forgetDecoration

theorem readDecoratedNat_collision
    {left right : DecoratedProducedNatural Label}
    (sameQuantity : left.forgetDecoration = right.forgetDecoration) :
    left.readDecoratedNat = right.readDecoratedNat :=
  congrArg ProducedNatural.readNat sameQuantity

end DecoratedProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.readDecoratedNat
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.readDecoratedNat_collision
/- AXIOM_AUDIT_END -/
