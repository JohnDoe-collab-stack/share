import ConstitutiveCircularity.Foundation.ExactTypeTransport

/-!
# Relational globalities and their exact realizations

A relational globality prescribes roles and two structural relations before
any concrete carrier realizes them.  An exact realization supplies a
two-sided transport of roles and preserves and reflects both relations
pointwise.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uRole uOccurrence

structure RelationalGlobality where
  Role : Type uRole
  Precedes : Role → Role → Prop
  Adjacent : Role → Role → Prop

structure ExactRelationalRealization
    (globality : RelationalGlobality)
    (Occurrence : Type uOccurrence)
    (precedes : Occurrence → Occurrence → Prop)
    (adjacent : Occurrence → Occurrence → Prop) where
  roleOccurrence : ExactTypeTransport globality.Role Occurrence
  precedesForward : ∀ {left right}, globality.Precedes left right →
    precedes (roleOccurrence.forward left) (roleOccurrence.forward right)
  precedesBackward : ∀ {left right}, precedes left right →
    globality.Precedes
      (roleOccurrence.backward left) (roleOccurrence.backward right)
  adjacentForward : ∀ {left right}, globality.Adjacent left right →
    adjacent (roleOccurrence.forward left) (roleOccurrence.forward right)
  adjacentBackward : ∀ {left right}, adjacent left right →
    globality.Adjacent
      (roleOccurrence.backward left) (roleOccurrence.backward right)

namespace ExactRelationalRealization

theorem precedes_exact
    {globality : RelationalGlobality}
    {Occurrence : Type uOccurrence}
    {precedes : Occurrence → Occurrence → Prop}
    {adjacent : Occurrence → Occurrence → Prop}
    (realization : ExactRelationalRealization
      globality Occurrence precedes adjacent)
    (left right : globality.Role) :
    globality.Precedes left right ↔
      precedes
        (realization.roleOccurrence.forward left)
        (realization.roleOccurrence.forward right) := by
  constructor
  · exact realization.precedesForward
  · intro concrete
    have reflected := realization.precedesBackward concrete
    simpa only [realization.roleOccurrence.forwardBackward] using reflected

theorem adjacent_exact
    {globality : RelationalGlobality}
    {Occurrence : Type uOccurrence}
    {precedes : Occurrence → Occurrence → Prop}
    {adjacent : Occurrence → Occurrence → Prop}
    (realization : ExactRelationalRealization
      globality Occurrence precedes adjacent)
    (left right : globality.Role) :
    globality.Adjacent left right ↔
      adjacent
        (realization.roleOccurrence.forward left)
        (realization.roleOccurrence.forward right) := by
  constructor
  · exact realization.adjacentForward
  · intro concrete
    have reflected := realization.adjacentBackward concrete
    simpa only [realization.roleOccurrence.forwardBackward] using reflected

end ExactRelationalRealization
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.RelationalGlobality
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactRelationalRealization
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactRelationalRealization.precedes_exact
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactRelationalRealization.adjacent_exact
/- AXIOM_AUDIT_END -/
