import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Runtime.Authority

/-!
# Historical grouping profiles

This module constitutes the parent scope, dependent fibre, local identities,
profiles, carrier extension, and exact reindexing over one abstract executed
runtime.  It precedes grouping dynamics and imports no operational image.
-/

namespace ConstitutiveSearch
namespace ConstitutiveGrouping

open ConstitutiveRuntimeAuthority

universe uSlot uNewSlot uLocal uEvidence uProfile uDynamics uReindexed uAuthority
  uOperational uProduction uIndex

structure ParentScope {authority : Authority}
    (runtime : RuntimeState authority) where
  Slot : Type uSlot
  parent : Slot → authority.Occurrence runtime.history

namespace ParentScope

variable {authority : Authority} {source : RuntimeState authority}

def retained (advance : ExecutedAdvance authority source)
    (scope : ParentScope source) : ParentScope advance.next where
  Slot := scope.Slot
  parent := fun slot => advance.oldOccurrence (scope.parent slot)

def fresh (advance : ExecutedAdvance authority source)
    (FreshSlot : Type uNewSlot) : ParentScope advance.next where
  Slot := FreshSlot
  parent := fun _ => advance.freshOccurrence

def extended (advance : ExecutedAdvance authority source)
    (scope : ParentScope source) (FreshSlot : Type uNewSlot) :
    ParentScope advance.next where
  Slot := scope.Slot ⊕ FreshSlot
  parent
    | .inl slot => advance.oldOccurrence (scope.parent slot)
    | .inr _ => advance.freshOccurrence

theorem extended_old_fresh_parent_ne
    (advance : ExecutedAdvance authority source)
    (scope : ParentScope source) (FreshSlot : Type uNewSlot)
    (old : scope.Slot) (fresh : FreshSlot) :
    (extended advance scope FreshSlot).parent (.inl old) ≠
      (extended advance scope FreshSlot).parent (.inr fresh) :=
  advance.old_fresh_disjoint (scope.parent old)

end ParentScope

set_option linter.checkUnivs false in
structure ConstitutiveFiber {authority : Authority}
    {runtime : RuntimeState authority}
    (scope : ParentScope runtime) where
  Position : scope.Slot → Type uLocal
  Occurrence : scope.Slot → Type uLocal
  realize : (slot : scope.Slot) → Position slot → Occurrence slot
  classify : (slot : scope.Slot) → Occurrence slot → Position slot
  realizeClassify : (slot : scope.Slot) → (occurrence : Occurrence slot) →
    realize slot (classify slot occurrence) = occurrence
  classifyRealize : (slot : scope.Slot) → (position : Position slot) →
    classify slot (realize slot position) = position

  SourceEvidence : (slot : scope.Slot) → authority.Node →
    Position slot → Type uEvidence
  FormationEvidence : (slot : scope.Slot) →
    {source target : authority.Node} → authority.Formation source target →
    Position slot → Occurrence slot → Type uEvidence
  TargetEvidence : (slot : scope.Slot) → authority.Node →
    Position slot → Type uEvidence
  ProvenanceEvidence : (slot : scope.Slot) →
    {source target : authority.Node} → authority.Formation source target →
    Position slot → Occurrence slot → Type uEvidence

  sourceEvidence : (slot : scope.Slot) → (position : Position slot) →
    SourceEvidence slot (authority.located (scope.parent slot)).1 position
  formationEvidence : (slot : scope.Slot) → (position : Position slot) →
    FormationEvidence slot (authority.located (scope.parent slot)).2.2
      position (realize slot position)
  targetEvidence : (slot : scope.Slot) → (position : Position slot) →
    TargetEvidence slot (authority.located (scope.parent slot)).2.1 position
  provenanceEvidence : (slot : scope.Slot) → (position : Position slot) →
    ProvenanceEvidence slot (authority.located (scope.parent slot)).2.2
      position (realize slot position)

namespace ConstitutiveFiber

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime}

def positionOccurrenceTransport (fiber : ConstitutiveFiber scope)
    (slot : scope.Slot) :
    ExactTypeTransport (fiber.Position slot) (fiber.Occurrence slot) :=
  { forward := fiber.realize slot
    backward := fiber.classify slot
    forwardBackward := fiber.classifyRealize slot
    backwardForward := fiber.realizeClassify slot }

def retained {source : RuntimeState authority}
    (advance : ExecutedAdvance authority source)
    {scope : ParentScope source} (fiber : ConstitutiveFiber scope) :
    ConstitutiveFiber (ParentScope.retained advance scope) where
  Position := fiber.Position
  Occurrence := fiber.Occurrence
  realize := fiber.realize
  classify := fiber.classify
  realizeClassify := fiber.realizeClassify
  classifyRealize := fiber.classifyRealize
  SourceEvidence := fiber.SourceEvidence
  FormationEvidence := fiber.FormationEvidence
  TargetEvidence := fiber.TargetEvidence
  ProvenanceEvidence := fiber.ProvenanceEvidence
  sourceEvidence := by
    intro slot position
    change fiber.SourceEvidence slot
      (authority.located (advance.oldOccurrence (scope.parent slot))).1 position
    rw [advance.oldLocated]
    exact fiber.sourceEvidence slot position
  formationEvidence := by
    intro slot position
    change fiber.FormationEvidence slot
      (authority.located (advance.oldOccurrence (scope.parent slot))).2.2
      position (fiber.realize slot position)
    rw [advance.oldLocated]
    exact fiber.formationEvidence slot position
  targetEvidence := by
    intro slot position
    change fiber.TargetEvidence slot
      (authority.located (advance.oldOccurrence (scope.parent slot))).2.1 position
    rw [advance.oldLocated]
    exact fiber.targetEvidence slot position
  provenanceEvidence := by
    intro slot position
    change fiber.ProvenanceEvidence slot
      (authority.located (advance.oldOccurrence (scope.parent slot))).2.2
      position (fiber.realize slot position)
    rw [advance.oldLocated]
    exact fiber.provenanceEvidence slot position

def extended {source : RuntimeState authority}
    (advance : ExecutedAdvance authority source)
    {scope : ParentScope source} (oldFiber : ConstitutiveFiber scope)
    {FreshSlot : Type uNewSlot}
    (freshFiber : ConstitutiveFiber (ParentScope.fresh advance FreshSlot)) :
    ConstitutiveFiber (ParentScope.extended advance scope FreshSlot) where
  Position
    | .inl slot => oldFiber.Position slot
    | .inr slot => freshFiber.Position slot
  Occurrence
    | .inl slot => oldFiber.Occurrence slot
    | .inr slot => freshFiber.Occurrence slot
  realize
    | .inl slot => oldFiber.realize slot
    | .inr slot => freshFiber.realize slot
  classify
    | .inl slot => oldFiber.classify slot
    | .inr slot => freshFiber.classify slot
  realizeClassify
    | .inl slot => oldFiber.realizeClassify slot
    | .inr slot => freshFiber.realizeClassify slot
  classifyRealize
    | .inl slot => oldFiber.classifyRealize slot
    | .inr slot => freshFiber.classifyRealize slot
  SourceEvidence
    | .inl slot => oldFiber.SourceEvidence slot
    | .inr slot => freshFiber.SourceEvidence slot
  FormationEvidence
    | .inl slot => oldFiber.FormationEvidence slot
    | .inr slot => freshFiber.FormationEvidence slot
  TargetEvidence
    | .inl slot => oldFiber.TargetEvidence slot
    | .inr slot => freshFiber.TargetEvidence slot
  ProvenanceEvidence
    | .inl slot => oldFiber.ProvenanceEvidence slot
    | .inr slot => freshFiber.ProvenanceEvidence slot
  sourceEvidence
    | .inl slot => by
        intro position
        change oldFiber.SourceEvidence slot
          (authority.located (advance.oldOccurrence (scope.parent slot))).1
          position
        rw [advance.oldLocated]
        exact oldFiber.sourceEvidence slot position
    | .inr slot => by
        intro position
        change freshFiber.SourceEvidence slot
          (authority.located advance.freshOccurrence).1 position
        exact freshFiber.sourceEvidence slot position
  formationEvidence
    | .inl slot => by
        intro position
        change oldFiber.FormationEvidence slot
          (authority.located (advance.oldOccurrence (scope.parent slot))).2.2
          position (oldFiber.realize slot position)
        rw [advance.oldLocated]
        exact oldFiber.formationEvidence slot position
    | .inr slot => by
        intro position
        change freshFiber.FormationEvidence slot
          (authority.located advance.freshOccurrence).2.2
          position (freshFiber.realize slot position)
        exact freshFiber.formationEvidence slot position
  targetEvidence
    | .inl slot => by
        intro position
        change oldFiber.TargetEvidence slot
          (authority.located (advance.oldOccurrence (scope.parent slot))).2.1
          position
        rw [advance.oldLocated]
        exact oldFiber.targetEvidence slot position
    | .inr slot => by
        intro position
        change freshFiber.TargetEvidence slot
          (authority.located advance.freshOccurrence).2.1 position
        exact freshFiber.targetEvidence slot position
  provenanceEvidence
    | .inl slot => by
        intro position
        change oldFiber.ProvenanceEvidence slot
          (authority.located (advance.oldOccurrence (scope.parent slot))).2.2
          position (oldFiber.realize slot position)
        rw [advance.oldLocated]
        exact oldFiber.provenanceEvidence slot position
    | .inr slot => by
        intro position
        change freshFiber.ProvenanceEvidence slot
          (authority.located advance.freshOccurrence).2.2
          position (freshFiber.realize slot position)
        exact freshFiber.provenanceEvidence slot position

end ConstitutiveFiber

structure LocalIdentity {authority : Authority}
    {runtime : RuntimeState authority}
    {scope : ParentScope runtime}
    (fiber : ConstitutiveFiber scope) (slot : scope.Slot) where
  position : fiber.Position slot
  occurrence : fiber.Occurrence slot
  occurrenceExact : occurrence = fiber.realize slot position

namespace LocalIdentity

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {slot : scope.Slot}

def ofPosition (fiber : ConstitutiveFiber scope) (slot : scope.Slot)
    (position : fiber.Position slot) : LocalIdentity fiber slot :=
  { position := position
    occurrence := fiber.realize slot position
    occurrenceExact := rfl }

def parent (_identity : LocalIdentity fiber slot) :
    authority.Occurrence runtime.history :=
  scope.parent slot

def sourceEvidence (identity : LocalIdentity fiber slot) :
    fiber.SourceEvidence slot (authority.located (scope.parent slot)).1
      identity.position :=
  fiber.sourceEvidence slot identity.position

def formationEvidence (identity : LocalIdentity fiber slot) :
    fiber.FormationEvidence slot (authority.located (scope.parent slot)).2.2
      identity.position identity.occurrence :=
  identity.occurrenceExact.symm ▸ fiber.formationEvidence slot identity.position

def targetEvidence (identity : LocalIdentity fiber slot) :
    fiber.TargetEvidence slot (authority.located (scope.parent slot)).2.1
      identity.position :=
  fiber.targetEvidence slot identity.position

def provenanceEvidence (identity : LocalIdentity fiber slot) :
    fiber.ProvenanceEvidence slot (authority.located (scope.parent slot)).2.2
      identity.position identity.occurrence :=
  identity.occurrenceExact.symm ▸ fiber.provenanceEvidence slot identity.position

end LocalIdentity

def ProducedAtom {authority : Authority}
    {runtime : RuntimeState authority} {scope : ParentScope runtime}
    (fiber : ConstitutiveFiber scope) :=
  (slot : scope.Slot) × LocalIdentity fiber slot

structure ConstitutedProfiles {authority : Authority}
    {runtime : RuntimeState authority} {scope : ParentScope runtime}
    (fiber : ConstitutiveFiber scope) where
  Profile : Type uProfile
  component : Profile → (slot : scope.Slot) → LocalIdentity fiber slot

namespace ConstitutedProfiles

variable {authority : Authority}

def retained {source : RuntimeState authority}
    (advance : ExecutedAdvance authority source)
    {scope : ParentScope source} {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) :
    ConstitutedProfiles (ConstitutiveFiber.retained advance fiber) where
  Profile := profiles.Profile
  component := fun profile slot =>
    let old := profiles.component profile slot
    { position := old.position
      occurrence := old.occurrence
      occurrenceExact := old.occurrenceExact }

def extended {source : RuntimeState authority}
    (advance : ExecutedAdvance authority source)
    {scope : ParentScope source} {oldFiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles oldFiber)
    {FreshSlot : Type uNewSlot}
    {freshFiber : ConstitutiveFiber (ParentScope.fresh advance FreshSlot)}
    (freshComponent :
      (profile : profiles.Profile) → (slot : FreshSlot) →
        LocalIdentity freshFiber slot) :
    ConstitutedProfiles (ConstitutiveFiber.extended advance oldFiber freshFiber) where
  Profile := profiles.Profile
  component := fun profile slot =>
    match slot with
    | .inl old =>
        let identity := profiles.component profile old
        { position := identity.position
          occurrence := identity.occurrence
          occurrenceExact := identity.occurrenceExact }
    | .inr fresh =>
        let identity := freshComponent profile fresh
        { position := identity.position
          occurrence := identity.occurrence
          occurrenceExact := identity.occurrenceExact }

end ConstitutedProfiles

/--
Constitutive extension of parents, fibres, and profile components for one
executed runtime advance.  It contains no operational rule.
-/
structure HistoricalCarrierExtension
    {authority : Authority} {source : RuntimeState authority}
    (advance : ExecutedAdvance authority source)
    {scope : ParentScope source} {oldFiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles oldFiber)
    {FreshSlot : Type uNewSlot}
    (freshFiber : ConstitutiveFiber (ParentScope.fresh advance FreshSlot)) where
  freshComponent :
    (profile : profiles.Profile) → (slot : FreshSlot) →
      LocalIdentity freshFiber slot

namespace HistoricalCarrierExtension

variable {authority : Authority} {source : RuntimeState authority}
  {advance : ExecutedAdvance authority source}
  {scope : ParentScope source} {oldFiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles oldFiber} {FreshSlot : Type uNewSlot}
  {freshFiber : ConstitutiveFiber (ParentScope.fresh advance FreshSlot)}

def extendedScope
    (_extension : HistoricalCarrierExtension advance profiles freshFiber) :
    ParentScope advance.next :=
  ParentScope.extended advance scope FreshSlot

def extendedFiber
    (extension : HistoricalCarrierExtension advance profiles freshFiber) :
    ConstitutiveFiber extension.extendedScope :=
  ConstitutiveFiber.extended advance oldFiber freshFiber

def extendedProfiles
    (extension : HistoricalCarrierExtension advance profiles freshFiber) :
    ConstitutedProfiles extension.extendedFiber :=
  ConstitutedProfiles.extended advance profiles extension.freshComponent

end HistoricalCarrierExtension

structure ExactProfileReindexing
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) where
  Carrier : Type uReindexed
  exact : ExactTypeTransport Carrier profiles.Profile

namespace ExactProfileReindexing

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}

def constitutedProfiles (reindexing : ExactProfileReindexing profiles) :
    ConstitutedProfiles fiber where
  Profile := reindexing.Carrier
  component := fun profile slot =>
    profiles.component (reindexing.exact.forward profile) slot

end ExactProfileReindexing

end ConstitutiveGrouping
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ParentScope
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ParentScope.retained
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ParentScope.fresh
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ParentScope.extended
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ParentScope.extended_old_fresh_parent_ne
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutiveFiber
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutiveFiber.positionOccurrenceTransport
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutiveFiber.retained
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutiveFiber.extended
#print axioms ConstitutiveSearch.ConstitutiveGrouping.LocalIdentity
#print axioms ConstitutiveSearch.ConstitutiveGrouping.LocalIdentity.ofPosition
#print axioms ConstitutiveSearch.ConstitutiveGrouping.LocalIdentity.parent
#print axioms ConstitutiveSearch.ConstitutiveGrouping.LocalIdentity.sourceEvidence
#print axioms ConstitutiveSearch.ConstitutiveGrouping.LocalIdentity.formationEvidence
#print axioms ConstitutiveSearch.ConstitutiveGrouping.LocalIdentity.targetEvidence
#print axioms ConstitutiveSearch.ConstitutiveGrouping.LocalIdentity.provenanceEvidence
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ProducedAtom
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutedProfiles
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutedProfiles.retained
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutedProfiles.extended
#print axioms ConstitutiveSearch.ConstitutiveGrouping.HistoricalCarrierExtension
#print axioms ConstitutiveSearch.ConstitutiveGrouping.HistoricalCarrierExtension.extendedScope
#print axioms ConstitutiveSearch.ConstitutiveGrouping.HistoricalCarrierExtension.extendedFiber
#print axioms ConstitutiveSearch.ConstitutiveGrouping.HistoricalCarrierExtension.extendedProfiles
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExactProfileReindexing
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExactProfileReindexing.constitutedProfiles
/- AXIOM_AUDIT_END -/
