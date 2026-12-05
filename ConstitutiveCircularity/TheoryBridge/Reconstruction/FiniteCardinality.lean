import ConstitutiveCircularity.Foundation.ExactFiniteCardinality
import ConstitutiveCircularity.TheoryBridge.Reconstruction.InternalNaturalComparison
import ConstitutiveCircularity.TheoryBridge.ProducedNaturalComparison

/-!
# Finite cardinalities as produced and internal naturals

The exact presentation is consumed first. Its downstream cardinal readout is
then constituted as a produced natural and finally projected to the canonical
internal `W (1 + X)` numeral.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryBridge
namespace Reconstruction

open ConstitutiveReconstruction
open TheoryReconstruction
open TheoryReconstruction.K1pChecking

universe uCarrier uTarget

def cardinalityProduced
    {Carrier : Type uCarrier}
    (presentation : ExactFiniteCarrierPresentation Carrier) :
    ProducedNatural :=
  ProducedNatural.constituteNat presentation.cardinality

def cardinalityTerm
    {Carrier : Type uCarrier}
    (signature : K1pBindingSignature) (scope : Nat)
    (presentation : ExactFiniteCarrierPresentation Carrier) :
    K1pRawTerm signature scope :=
  internalNaturalTermOfProduced signature scope
    (cardinalityProduced presentation)

def cardinalityTyping
    {Carrier : Type uCarrier}
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (presentation : ExactFiniteCarrierPresentation Carrier) :
    Derivation theory.signature
      (.hasType context
        (cardinalityTerm theory.signature scope presentation)
        (internalNaturalType theory.signature scope)) :=
  internalNaturalProducedTyping formation (cardinalityProduced presentation)

@[simp] theorem read_cardinalityProduced
    {Carrier : Type uCarrier}
    (presentation : ExactFiniteCarrierPresentation Carrier) :
    ProducedNatural.readNat (cardinalityProduced presentation) =
      presentation.cardinality :=
  ProducedNatural.read_constitute presentation.cardinality

theorem cardinalityProduced_transport
    {Carrier : Type uCarrier} {Target : Type uTarget}
    (presentation : ExactFiniteCarrierPresentation Carrier)
    (exact : ExactTypeTransport Carrier Target) :
    cardinalityProduced (presentation.transport exact) =
      cardinalityProduced presentation :=
  congrArg ProducedNatural.constituteNat
    (presentation.transport_cardinality exact)

theorem cardinalityProduced_changePresentation
    {Carrier : Type uCarrier}
    (left right : ExactFiniteCarrierPresentation Carrier) :
    cardinalityProduced left = cardinalityProduced right :=
  congrArg ProducedNatural.constituteNat (left.cardinality_eq right)

theorem cardinalityTerm_transport
    {Carrier : Type uCarrier} {Target : Type uTarget}
    (signature : K1pBindingSignature) (scope : Nat)
    (presentation : ExactFiniteCarrierPresentation Carrier)
    (exact : ExactTypeTransport Carrier Target) :
    cardinalityTerm signature scope (presentation.transport exact) =
      cardinalityTerm signature scope presentation :=
  congrArg (internalNaturalTermOfProduced signature scope)
    (cardinalityProduced_transport presentation exact)

theorem cardinalityTerm_changePresentation
    {Carrier : Type uCarrier}
    (signature : K1pBindingSignature) (scope : Nat)
    (left right : ExactFiniteCarrierPresentation Carrier) :
    cardinalityTerm signature scope left =
      cardinalityTerm signature scope right :=
  congrArg (internalNaturalTermOfProduced signature scope)
    (cardinalityProduced_changePresentation left right)

theorem cardinalityProduced_sum
    {Left : Type uCarrier} {Right : Type uTarget}
    (left : ExactFiniteCarrierPresentation Left)
    (right : ExactFiniteCarrierPresentation Right) :
    cardinalityProduced (ExactFiniteCarrierPresentation.sum left right) =
      ProducedNatural.constituteNat
        (left.cardinality + right.cardinality) :=
  congrArg ProducedNatural.constituteNat
    (ExactFiniteCarrierPresentation.cardinality_sum left right)

theorem cardinalityProduced_product
    {Left : Type uCarrier} {Right : Type uTarget}
    (left : ExactFiniteCarrierPresentation Left)
    (right : ExactFiniteCarrierPresentation Right) :
    cardinalityProduced (ExactFiniteCarrierPresentation.product left right) =
      ProducedNatural.constituteNat
        (left.cardinality * right.cardinality) :=
  congrArg ProducedNatural.constituteNat
    (ExactFiniteCarrierPresentation.cardinality_product left right)

theorem cardinalityTerm_injectiveOnCardinality
    {Left : Type uCarrier} {Right : Type uTarget}
    (signature : K1pBindingSignature) (scope : Nat)
    (left : ExactFiniteCarrierPresentation Left)
    (right : ExactFiniteCarrierPresentation Right)
    (same : cardinalityTerm signature scope left =
      cardinalityTerm signature scope right) :
    left.cardinality = right.cardinality := by
  have producedSame :
      cardinalityProduced left = cardinalityProduced right :=
    internalNaturalTermOfProduced_injective signature scope same
  exact
    (ProducedNatural.read_constitute left.cardinality).symm.trans
      ((congrArg ProducedNatural.readNat producedSame).trans
        (ProducedNatural.read_constitute right.cardinality))

end Reconstruction
end TheoryBridge
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityProduced
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityTerm
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.read_cardinalityProduced
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityProduced_transport
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityProduced_changePresentation
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityTerm_transport
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityTerm_changePresentation
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityProduced_sum
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityProduced_product
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.cardinalityTerm_injectiveOnCardinality
/- AXIOM_AUDIT_END -/
