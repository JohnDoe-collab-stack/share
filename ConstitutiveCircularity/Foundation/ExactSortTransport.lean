import ConstitutiveCircularity.Foundation.Contractibility

/-!
# Exact transport between arbitrary sorts

This is the `Sort`-polymorphic counterpart of `ExactTypeTransport`. It is
needed when one side of an exact transport is an identity proposition and the
other side is a proof-relevant constituted family.
-/

universe uSource uTarget

structure ExactSortTransport
    (Source : Sort uSource)
    (Target : Sort uTarget) where
  forward : Source -> Target
  backward : Target -> Source
  forwardBackward : (source : Source) -> backward (forward source) = source
  backwardForward : (target : Target) -> forward (backward target) = target

def SortFiber
    {Source : Sort uSource}
    {Target : Sort uTarget}
    (forward : Source -> Target)
    (target : Target) : Sort _ :=
  PSigma fun source => forward source = target

def SortIsEquiv
    {Source : Sort uSource}
    {Target : Sort uTarget}
    (forward : Source -> Target) : Sort _ :=
  (target : Target) -> ContractibleSort (SortFiber forward target)

namespace ExactSortTransport

def forwardIsEquiv
    {Source : Sort uSource}
    {Target : Sort uTarget}
    (transport : ExactSortTransport Source Target) :
    SortIsEquiv transport.forward := by
  intro target
  refine
    { center :=
        ⟨transport.backward target, transport.backwardForward target⟩
      contracts := ?_ }
  intro fiber
  cases fiber with
  | mk source sourceExact =>
      have sourceIsBackward : source = transport.backward target :=
        (transport.forwardBackward source).symm.trans
          (congrArg transport.backward sourceExact)
      cases sourceIsBackward
      have proofExact :
          sourceExact = transport.backwardForward target :=
        Subsingleton.elim _ _
      cases proofExact
      rfl

end ExactSortTransport

/- AXIOM_AUDIT_BEGIN -/
#print axioms ExactSortTransport
#print axioms SortFiber
#print axioms SortIsEquiv
#print axioms ExactSortTransport.forwardIsEquiv
/- AXIOM_AUDIT_END -/
