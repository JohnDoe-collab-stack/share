import ConstitutiveCircularity.Foundation.ExactSortTransport

/-!
# Based identity systems

The map from identity to the relation is determined by transporting the
distinguished reflexive witness. Exactness therefore concerns the canonical
identity map rather than an independently selected function.
-/

universe uCarrier uRelation

namespace BasedIdentitySystem

def identityToRelation
    {Carrier : Type uCarrier}
    {base candidate : Carrier}
    {Relation : Carrier -> Sort uRelation}
    (reflexive : Relation base)
    (identity : base = candidate) : Relation candidate := by
  cases identity
  exact reflexive

end BasedIdentitySystem

structure BasedIdentitySystem
    {Carrier : Type uCarrier}
    (base : Carrier)
    (Relation : Carrier -> Sort uRelation) where
  reflexive : Relation base
  identityToRelationIsEquiv :
    (candidate : Carrier) ->
      SortIsEquiv
        (BasedIdentitySystem.identityToRelation
          (candidate := candidate) reflexive)

/- AXIOM_AUDIT_BEGIN -/
#print axioms BasedIdentitySystem.identityToRelation
#print axioms BasedIdentitySystem
/- AXIOM_AUDIT_END -/
