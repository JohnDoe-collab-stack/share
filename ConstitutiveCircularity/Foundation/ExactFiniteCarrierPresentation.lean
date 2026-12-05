import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Foundation.FinitePresentation

/-!
# Exact finite carrier presentations

An exact finite presentation supplies a constructive equality decision, a
complete enumeration, and a proof that the enumeration has no duplicates.
Its cardinality is therefore a downstream readout of the presented carrier.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uCarrier uTarget

structure ExactFiniteCarrierPresentation (Carrier : Type uCarrier) where
  decEq : DecidableEq Carrier
  values : List Carrier
  complete : (value : Carrier) → value ∈ values
  nodup : values.Nodup

namespace ExactFiniteCarrierPresentation

def cardinality {Carrier : Type uCarrier}
    (presentation : ExactFiniteCarrierPresentation Carrier) : Nat :=
  presentation.values.length

/-- Decidable equality transported constructively along a two-sided exact
transport. -/
def transportedDecidableEq
    {Carrier : Type uCarrier}
    {Target : Type uTarget}
    (presentation : ExactFiniteCarrierPresentation Carrier)
    (transport : ExactTypeTransport Carrier Target) :
    DecidableEq Target := by
  intro left right
  cases presentation.decEq
      (transport.backward left) (transport.backward right) with
  | isTrue same =>
      exact isTrue (by
        calc
          left = transport.forward (transport.backward left) :=
            (transport.backwardForward left).symm
          _ = transport.forward (transport.backward right) :=
            congrArg transport.forward same
          _ = right := transport.backwardForward right)
  | isFalse different =>
      exact isFalse (fun same =>
        different (congrArg transport.backward same))

/-- Exact finite presentations transport without choice. -/
def transport
    {Carrier : Type uCarrier}
    {Target : Type uTarget}
    (presentation : ExactFiniteCarrierPresentation Carrier)
    (exact : ExactTypeTransport Carrier Target) :
    ExactFiniteCarrierPresentation Target where
  decEq := presentation.transportedDecidableEq exact
  values := presentation.values.map exact.forward
  complete target := by
    have sourceMember :=
      Constructive.list_mem_map
        exact.forward
        (presentation.complete (exact.backward target))
    rw [exact.backwardForward target] at sourceMember
    exact sourceMember
  nodup :=
    Constructive.list_nodup_map exact.forward
      (by
        intro left right same
        calc
          left = exact.backward (exact.forward left) :=
            (exact.forwardBackward left).symm
          _ = exact.backward (exact.forward right) :=
            congrArg exact.backward same
          _ = right := exact.forwardBackward right)
      presentation.nodup

theorem transport_cardinality
    {Carrier : Type uCarrier}
    {Target : Type uTarget}
    (presentation : ExactFiniteCarrierPresentation Carrier)
    (exact : ExactTypeTransport Carrier Target) :
    (presentation.transport exact).cardinality = presentation.cardinality :=
  Constructive.list_length_map exact.forward presentation.values

/-- Any two exact finite presentations of the same carrier yield the same
cardinality. -/
theorem cardinality_eq
    {Carrier : Type uCarrier}
    (left right : ExactFiniteCarrierPresentation Carrier) :
    left.cardinality = right.cardinality := by
  letI : DecidableEq Carrier := left.decEq
  exact FinitePresentation.nodup_length_eq_of_mutual_subset
    left.nodup
    right.nodup
    (fun _ _ => right.complete _)
    (fun _ _ => left.complete _)

end ExactFiniteCarrierPresentation
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.cardinality
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.transportedDecidableEq
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.transport
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.transport_cardinality
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactFiniteCarrierPresentation.cardinality_eq
/- AXIOM_AUDIT_END -/
