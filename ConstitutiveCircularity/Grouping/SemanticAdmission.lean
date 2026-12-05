import ConstitutiveCircularity.Grouping.Production
import ConstitutiveCircularity.Semantics.OperationalImage

/-!
# Semantic admission of produced grouping targets

This optional adapter adds source and target specifications to an operational
image already produced.  Admission augments the stored production receipt; it
never reconstructs that receipt or changes its source profile.
-/

namespace ConstitutiveSearch
namespace ConstitutiveGrouping

open ConstitutiveRuntimeAuthority


/-!
`SemanticImage` ranges over small executable carriers.  The base production
layer above remains universe-polymorphic; this optional adapter is available
when source profiles and targets inhabit `Type`.
-/

structure OperationalImageSemantics
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles.{0} fiber}
    (image : ProducedOperationalImage profiles) where
  SourcePayload : profiles.Profile → Type
  SourceAccept : (source : profiles.Profile) → SourcePayload source → Prop
  TargetAccept : image.Target → Prop
  action : (source : profiles.Profile) → SourcePayload source → image.Target
  canonical : (source : profiles.Profile) → SourcePayload source
  reflect : image.Target → Sigma SourcePayload
  SourceInvariant : Prop
  invariant : SourceInvariant
  canonicalExact : (source : profiles.Profile) →
    action source (canonical source) = (image.execute source).1
  preserves : (source : profiles.Profile) → (payload : SourcePayload source) →
    SourceAccept source payload → TargetAccept (action source payload)
  reflects : (target : image.Target) → TargetAccept target →
    SourceAccept (reflect target).1 (reflect target).2

namespace OperationalImageSemantics

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles.{0} fiber}
  {image : ProducedOperationalImage profiles}

def description (semantics : OperationalImageSemantics image) :
    SemanticImage.Description where
  Source := profiles.Profile
  Payload := semantics.SourcePayload
  Target := image.Target
  Accept := semantics.SourceAccept
  TargetAccept := semantics.TargetAccept
  action := semantics.action
  canonical := semantics.canonical
  produced := fun source => (image.execute source).1
  reflect := semantics.reflect
  SourceInvariant := semantics.SourceInvariant

theorem admission (semantics : OperationalImageSemantics image) :
    SemanticImage.Admission semantics.description where
  invariant := semantics.invariant
  canonicalExact := semantics.canonicalExact
  preservation := semantics.preserves
  reflection := semantics.reflects

end OperationalImageSemantics

/-- Semantic admission augments but never reconstructs a production receipt. -/
structure AdmittedProducedTarget
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles.{0} fiber}
    {image : ProducedOperationalImage profiles}
    (semantics : OperationalImageSemantics image) where
  occurrence : ProducedTargetOccurrence image
  specification :
    SemanticImage.Specification semantics.description occurrence.target

namespace AdmittedProducedTarget

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles.{0} fiber}
  {image : ProducedOperationalImage profiles}
  {semantics : OperationalImageSemantics image}

def ofOccurrence (occurrence : ProducedTargetOccurrence image) :
    AdmittedProducedTarget semantics where
  occurrence := occurrence
  specification := semantics.admission.specification occurrence.target

end AdmittedProducedTarget

end ConstitutiveGrouping
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveGrouping.OperationalImageSemantics
#print axioms ConstitutiveSearch.ConstitutiveGrouping.OperationalImageSemantics.description
#print axioms ConstitutiveSearch.ConstitutiveGrouping.OperationalImageSemantics.admission
#print axioms ConstitutiveSearch.ConstitutiveGrouping.AdmittedProducedTarget
#print axioms ConstitutiveSearch.ConstitutiveGrouping.AdmittedProducedTarget.ofOccurrence
/- AXIOM_AUDIT_END -/
