import ConstitutiveCircularity.Foundation.RelationalGlobality

/-!
# Exact pair totalization

An exact totalization identifies two endpoints in a code while reconstructing
both endpoints exactly. A positively separated pair rejects such data.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uCarrier uCode uTarget uTargetCode uRole uOccurrence

structure SeparatedPair (Carrier : Type uCarrier) where
  left : Carrier
  right : Carrier
  distinct : left = right → False

structure ExactPairTotalization
    {Carrier : Type uCarrier}
    (left right : Carrier) (Code : Type uCode) where
  totalize : Carrier → Code
  realize : Code → Carrier
  identifies : totalize left = totalize right
  leftExact : realize (totalize left) = left
  rightExact : realize (totalize right) = right

namespace ExactPairTotalization

theorem contraction
    {Carrier : Type uCarrier} {left right : Carrier} {Code : Type uCode}
    (totalization : ExactPairTotalization left right Code) :
    left = right :=
  totalization.leftExact.symm.trans
    ((congrArg totalization.realize totalization.identifies).trans
      totalization.rightExact)

def ofEquality
    {Carrier : Type uCarrier} {left right : Carrier}
    (same : left = right) : ExactPairTotalization left right Carrier where
  totalize := id
  realize := id
  identifies := same
  leftExact := rfl
  rightExact := rfl

def transport
    {Carrier : Type uCarrier} {Target : Type uTarget}
    {Code : Type uCode} {TargetCode : Type uTargetCode}
    {left right : Carrier}
    (carrier : ExactTypeTransport Carrier Target)
    (code : ExactTypeTransport Code TargetCode)
    (totalization : ExactPairTotalization left right Code) :
    ExactPairTotalization (carrier.forward left) (carrier.forward right)
      TargetCode where
  totalize target :=
    code.forward (totalization.totalize (carrier.backward target))
  realize targetCode :=
    carrier.forward (totalization.realize (code.backward targetCode))
  identifies := by
    rw [carrier.forwardBackward, carrier.forwardBackward,
      totalization.identifies]
  leftExact := by
    rw [carrier.forwardBackward, code.forwardBackward,
      totalization.leftExact]
  rightExact := by
    rw [carrier.forwardBackward, code.forwardBackward,
      totalization.rightExact]

def transportBackward
    {Carrier : Type uCarrier} {Target : Type uTarget}
    {Code : Type uCode} {TargetCode : Type uTargetCode}
    {left right : Target}
    (carrier : ExactTypeTransport Carrier Target)
    (code : ExactTypeTransport Code TargetCode)
    (totalization : ExactPairTotalization left right TargetCode) :
    ExactPairTotalization (carrier.backward left) (carrier.backward right)
      Code :=
  transport carrier.reverse code.reverse totalization

end ExactPairTotalization

namespace SeparatedPair

def transport
    {Carrier : Type uCarrier} {Target : Type uTarget}
    (pair : SeparatedPair Carrier)
    (exact : ExactTypeTransport Carrier Target) :
    SeparatedPair Target where
  left := exact.forward pair.left
  right := exact.forward pair.right
  distinct same := pair.distinct (by
    calc
      pair.left = exact.backward (exact.forward pair.left) :=
        (exact.forwardBackward pair.left).symm
      _ = exact.backward (exact.forward pair.right) :=
        congrArg exact.backward same
      _ = pair.right := exact.forwardBackward pair.right)

theorem rejectExactPairTotalization
    {Carrier : Type uCarrier}
    (pair : SeparatedPair Carrier) {Code : Type uCode} :
    ExactPairTotalization pair.left pair.right Code → False :=
  fun totalization => pair.distinct totalization.contraction

end SeparatedPair

namespace ExactRelationalRealization

def realizeSeparatedPair
    {globality : RelationalGlobality.{uRole}}
    {Occurrence : Type uOccurrence}
    {precedes adjacent : Occurrence → Occurrence → Prop}
    (realization : ExactRelationalRealization globality Occurrence
      precedes adjacent)
    (pair : SeparatedPair globality.Role) :
    SeparatedPair Occurrence :=
  pair.transport realization.roleOccurrence

theorem rejectRealizedPairTotalization
    {globality : RelationalGlobality.{uRole}}
    {Occurrence : Type uOccurrence}
    {precedes adjacent : Occurrence → Occurrence → Prop}
    (realization : ExactRelationalRealization globality Occurrence
      precedes adjacent)
    (pair : SeparatedPair globality.Role)
    {Code : Type uCode} :
    ExactPairTotalization
        (realization.realizeSeparatedPair pair).left
        (realization.realizeSeparatedPair pair).right Code → False :=
  (realization.realizeSeparatedPair pair).rejectExactPairTotalization

end ExactRelationalRealization
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.SeparatedPair
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactPairTotalization
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactPairTotalization.contraction
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactPairTotalization.ofEquality
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactPairTotalization.transport
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactPairTotalization.transportBackward
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.SeparatedPair.transport
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.SeparatedPair.rejectExactPairTotalization
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactRelationalRealization.realizeSeparatedPair
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactRelationalRealization.rejectRealizedPairTotalization
/- AXIOM_AUDIT_END -/
