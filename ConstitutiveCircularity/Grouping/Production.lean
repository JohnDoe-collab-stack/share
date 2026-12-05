import ConstitutiveCircularity.Grouping.Dynamics

/-!
# Operational grouping production

Production consumes already constituted profiles and executed grouping
dynamics.  It stores dependent production witnesses, convergent groupings, and
one common abstract runtime--grouping instance; semantic admission remains
strictly downstream.
-/

namespace ConstitutiveSearch
namespace ConstitutiveGrouping

open ConstitutiveRuntimeAuthority

universe uNode uFormation uHistory uOccurrence uReached uAdvance
  uSlot uLocal uEvidence uProfile uOperational uProduction uIndex

set_option linter.checkUnivs false
/-- Source-indexed production into an operational carrier. -/
structure ProducedOperationalImage
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) where
  Target : Type uOperational
  Production : profiles.Profile → Target → Type uProduction
  execute : (source : profiles.Profile) →
    (target : Target) × Production source target
set_option linter.checkUnivs true

structure ProducedTargetOccurrence
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (image : ProducedOperationalImage profiles) where
  source : profiles.Profile
  target : image.Target
  production : image.Production source target

namespace ProducedOperationalImage

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}

def produce (image : ProducedOperationalImage profiles)
    (source : profiles.Profile) : ProducedTargetOccurrence image :=
  let produced := image.execute source
  { source := source
    target := produced.1
    production := produced.2 }

end ProducedOperationalImage

structure ExecutedOperationalGrouping
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (image : ProducedOperationalImage profiles) where
  left : ProducedTargetOccurrence image
  right : ProducedTargetOccurrence image
  targetsConverge : left.target = right.target

structure NontrivialOperationalGrouping
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {image : ProducedOperationalImage profiles}
    (executed : ExecutedOperationalGrouping image) : Prop where
  sourcesDistinct : executed.left.source ≠ executed.right.source

structure OperationalGroupingFan
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (image : ProducedOperationalImage profiles) where
  Index : Type uIndex
  anchor : Index
  occurrence : Index → ProducedTargetOccurrence image
  commonTarget : image.Target
  converges : (index : Index) → (occurrence index).target = commonTarget

structure NontrivialOperationalGroupingFan
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {image : ProducedOperationalImage profiles}
    (fan : OperationalGroupingFan image) where
  second : fan.Index
  sourcesDistinct :
    (fan.occurrence fan.anchor).source ≠ (fan.occurrence second).source


set_option linter.checkUnivs false
/--
One complete instantiation of the conditional runtime--grouping interface over
an abstract executed authority.  Every domain supplies the same reached state,
historical scope, local fibre, constituted profiles, operational image, and
nontrivial convergent fan.
-/
structure Instance where
  authority :
    Authority.{uNode, uFormation, uHistory, uOccurrence, uReached, uAdvance}
  runtime : RuntimeState authority
  scope : ParentScope.{uSlot} runtime
  fiber : ConstitutiveFiber.{uLocal, uEvidence} scope
  profiles : ConstitutedProfiles.{uProfile} fiber
  image : ProducedOperationalImage.{uOperational, uProduction} profiles
  fan : OperationalGroupingFan.{uIndex} image
  nontrivial : NontrivialOperationalGroupingFan fan
set_option linter.checkUnivs true

namespace Instance

/-- The grouping produced by any two indices of the executed fan. -/
def grouping (model : Instance) (left right : model.fan.Index) :
    ExecutedOperationalGrouping model.image where
  left := model.fan.occurrence left
  right := model.fan.occurrence right
  targetsConverge :=
    (model.fan.converges left).trans (model.fan.converges right).symm

/-- The canonical binary grouping selected by the common instance itself. -/
def executedGrouping (model : Instance) :
    ExecutedOperationalGrouping model.image :=
  model.grouping model.fan.anchor model.nontrivial.second

theorem executedGrouping_nontrivial (model : Instance) :
    NontrivialOperationalGrouping model.executedGrouping where
  sourcesDistinct := model.nontrivial.sourcesDistinct

end Instance


end ConstitutiveGrouping
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ProducedOperationalImage
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ProducedTargetOccurrence
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ProducedOperationalImage.produce
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedOperationalGrouping
#print axioms ConstitutiveSearch.ConstitutiveGrouping.NontrivialOperationalGrouping
#print axioms ConstitutiveSearch.ConstitutiveGrouping.OperationalGroupingFan
#print axioms ConstitutiveSearch.ConstitutiveGrouping.NontrivialOperationalGroupingFan
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Instance
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Instance.grouping
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Instance.executedGrouping
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Instance.executedGrouping_nontrivial
/- AXIOM_AUDIT_END -/
