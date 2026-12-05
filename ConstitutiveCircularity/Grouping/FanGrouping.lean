import ConstitutiveCircularity.Grouping.Production

/-!
# Canonical grouping of an operational fan

An operational fan already contains the retained occurrences and their exact
convergence to one common target.  This module forms the binary grouping of
any two received indices without requiring the larger runtime--grouping
instance.
-/

namespace ConstitutiveSearch.ConstitutiveGrouping

open ConstitutiveRuntimeAuthority

universe uIndex

namespace OperationalGroupingFan

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}

/-- The grouping canonically formed by two occurrences of the same retained
operational fan. -/
def grouping (fan : OperationalGroupingFan.{uIndex} image)
    (left right : fan.Index) : ExecutedOperationalGrouping image where
  left := fan.occurrence left
  right := fan.occurrence right
  targetsConverge :=
    (fan.converges left).trans (fan.converges right).symm

end OperationalGroupingFan

namespace Instance

/-- The minimal fan construction agrees definitionally with the grouping
already exposed by the complete runtime--grouping instance. -/
theorem fan_grouping_eq_grouping (model : Instance)
    (left right : model.fan.Index) :
    model.fan.grouping left right = model.grouping left right :=
  rfl

end Instance

end ConstitutiveSearch.ConstitutiveGrouping

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveGrouping.OperationalGroupingFan.grouping
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Instance.fan_grouping_eq_grouping
/- AXIOM_AUDIT_END -/
