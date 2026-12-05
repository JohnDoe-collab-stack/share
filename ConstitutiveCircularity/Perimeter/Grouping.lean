import ConstitutiveCircularity.Perimeter.Runtime
import ConstitutiveCircularity.Perimeter.ExactPerimeter
import ConstitutiveCircularity.Grouping.HistoricalProfiles
import ConstitutiveCircularity.Grouping.Dynamics
import ConstitutiveCircularity.Grouping.Production
import ConstitutiveCircularity.Grouping.SemanticAdmission
import ConstitutiveCircularity.Grouping.SystemNormalization
import ConstitutiveCircularity.Grouping.FiniteImage

/-!
# Constitutive grouping over Strong runtime histories

This facade keeps four layers distinct:

1. local identities constituted under occurrences of one Strong history;
2. homogeneous directed traces between profiles of those identities;
3. optional executed authority for the very same steps;
4. source-indexed production into a possibly different operational carrier.

The structures below introduce no instance-specific vocabulary.  A grouping
never identifies its source profiles, their parent occurrences, or their
futures.  Exact memory remains a later contract-relative construction.
-/

namespace ConstitutiveSearch
namespace PerimetralGrouping

open StrongPerimetralTurning

universe uSlot uNewSlot uLocal uProfile uDynamics uReindexed uAuthority
  uOperational uProduction uIndex

/-- The Strong occurrences selected as parents of local grouping positions. -/
structure ParentScope {P : CircularPresentation}
    (runtime : PerimetralRuntime.RuntimeState P) where
  Slot : Type uSlot
  parent : Slot → History.Occurrence runtime.history.history

namespace ParentScope

variable {P : CircularPresentation}
  {source : PerimetralRuntime.RuntimeState P}

/-- Forget only the Strong-specific runtime wrapper, retaining the exact
slot carrier and parent occurrences consumed by the common engine. -/
abbrev toConstitutive (scope : ParentScope source) :
    ConstitutiveGrouping.ParentScope source.toConstitutive where
  Slot := scope.Slot
  parent := scope.parent

/-- Retain exactly the old slots along one executed Strong advance. -/
def retained (advance : PerimetralRuntime.ExecutedAdvance source)
    (scope : ParentScope source) : ParentScope advance.next where
  Slot := scope.Slot
  parent := fun slot => advance.oldOccurrence (scope.parent slot)

/-- New slots are parented by the occurrence produced by this exact advance. -/
def fresh (advance : PerimetralRuntime.ExecutedAdvance source)
    (FreshSlot : Type uNewSlot) : ParentScope advance.next where
  Slot := FreshSlot
  parent := fun _ => advance.freshOccurrence

/-- Old and new slots coexist without identifying their Strong parents. -/
def extended (advance : PerimetralRuntime.ExecutedAdvance source)
    (scope : ParentScope source) (FreshSlot : Type uNewSlot) :
    ParentScope advance.next where
  Slot := scope.Slot ⊕ FreshSlot
  parent
    | .inl slot => advance.oldOccurrence (scope.parent slot)
    | .inr _ => advance.freshOccurrence

theorem extended_old_fresh_parent_ne
    (advance : PerimetralRuntime.ExecutedAdvance source)
    (scope : ParentScope source) (FreshSlot : Type uNewSlot)
    (old : scope.Slot) (fresh : FreshSlot) :
    (extended advance scope FreshSlot).parent (.inl old) ≠
      (extended advance scope FreshSlot).parent (.inr fresh) :=
  advance.old_fresh_disjoint (scope.parent old)

end ParentScope

/-- The internal perimeter roles supply a foundation-only historical scope. -/
def perimeterInternalRoleScope (P : CircularPresentation) :
    ParentScope (PerimetralRuntime.initial P) where
  Slot := NonClosingPosition P.perimeter
  parent := (perimeterRealization P).requirementToOccurrence

/-
The Strong facade keeps the historical public binder shape: source and target
evidence are indexed by `PositiveConstitution`, while formation and provenance
are indexed directly by `GeneratedStep`.  `toConstitutive` below forgets only
that Strong-specific presentation and supplies the common engine with the same
positive data.
-/
structure ConstitutiveFiber {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    (scope : ParentScope runtime) where
  Position : scope.Slot → Type uLocal
  Occurrence : scope.Slot → Type uLocal
  realize : (slot : scope.Slot) → Position slot → Occurrence slot
  classify : (slot : scope.Slot) → Occurrence slot → Position slot
  realizeClassify : (slot : scope.Slot) → (occurrence : Occurrence slot) →
    realize slot (classify slot occurrence) = occurrence
  classifyRealize : (slot : scope.Slot) → (position : Position slot) →
    classify slot (realize slot position) = position

  SourceEvidence : (slot : scope.Slot) →
    PositiveConstitution P → Position slot → Type uLocal
  FormationEvidence : (slot : scope.Slot) →
    GeneratedStep (scope.parent slot).locatedStep.source
      (scope.parent slot).locatedStep.target →
    Position slot → Occurrence slot → Type uLocal
  TargetEvidence : (slot : scope.Slot) →
    PositiveConstitution P → Position slot → Type uLocal
  ProvenanceEvidence : (slot : scope.Slot) →
    GeneratedStep (scope.parent slot).locatedStep.source
      (scope.parent slot).locatedStep.target →
    Position slot → Occurrence slot → Type uLocal

  sourceEvidence : (slot : scope.Slot) → (position : Position slot) →
    SourceEvidence slot (scope.parent slot).locatedStep.source position
  formationEvidence : (slot : scope.Slot) → (position : Position slot) →
    FormationEvidence slot (scope.parent slot).locatedStep.step position
      (realize slot position)
  targetEvidence : (slot : scope.Slot) → (position : Position slot) →
    TargetEvidence slot (scope.parent slot).locatedStep.target position
  provenanceEvidence : (slot : scope.Slot) → (position : Position slot) →
    ProvenanceEvidence slot (scope.parent slot).locatedStep.step position
      (realize slot position)

namespace ConstitutiveFiber

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}

/-- The common-engine view of the exact Strong fibre. -/
abbrev toConstitutive (fiber : ConstitutiveFiber scope) :
    ConstitutiveGrouping.ConstitutiveFiber scope.toConstitutive where
  Position := fiber.Position
  Occurrence := fiber.Occurrence
  realize := fiber.realize
  classify := fiber.classify
  realizeClassify := fiber.realizeClassify
  classifyRealize := fiber.classifyRealize
  SourceEvidence := fiber.SourceEvidence
  FormationEvidence := fun slot {_ _} generated position occurrence =>
    PLift (HEq generated (scope.parent slot).locatedStep.step) ×
      fiber.FormationEvidence slot (scope.parent slot).locatedStep.step
        position occurrence
  TargetEvidence := fiber.TargetEvidence
  ProvenanceEvidence := fun slot {_ _} generated position occurrence =>
    PLift (HEq generated (scope.parent slot).locatedStep.step) ×
      fiber.ProvenanceEvidence slot (scope.parent slot).locatedStep.step
        position occurrence
  sourceEvidence := fiber.sourceEvidence
  formationEvidence := by
    intro slot position
    constructor
    · constructor
      change HEq (scope.parent slot).locatedStep.step
        (scope.parent slot).locatedStep.step
      exact HEq.rfl
    · exact fiber.formationEvidence slot position
  targetEvidence := fiber.targetEvidence
  provenanceEvidence := by
    intro slot position
    constructor
    · constructor
      change HEq (scope.parent slot).locatedStep.step
        (scope.parent slot).locatedStep.step
      exact HEq.rfl
    · exact fiber.provenanceEvidence slot position

/-- Exact transport between local positions and local occurrences. -/
def positionOccurrenceTransport (fiber : ConstitutiveFiber scope)
    (slot : scope.Slot) :
    ExactTypeTransport (fiber.Position slot) (fiber.Occurrence slot) :=
  { forward := fiber.realize slot
    backward := fiber.classify slot
    forwardBackward := fiber.classifyRealize slot
    backwardForward := fiber.realizeClassify slot }

/--
Transport an old fibre along the old-occurrence embedding of one executed
advance.  Every constitutive witness is retained; no fresh position is added.
-/
def retained
    {source : PerimetralRuntime.RuntimeState P}
    (advance : PerimetralRuntime.ExecutedAdvance source)
    {scope : ParentScope source}
    (fiber : ConstitutiveFiber scope) :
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
  sourceEvidence := fiber.sourceEvidence
  formationEvidence := fiber.formationEvidence
  targetEvidence := fiber.targetEvidence
  provenanceEvidence := fiber.provenanceEvidence

/--
Combine the retained old fibre with an independently constituted fibre below
the one fresh Strong occurrence.  The sum is only a carrier decomposition;
old and fresh parents remain disjoint by `ParentScope.extended_old_fresh_parent_ne`.
-/
def extended
    {source : PerimetralRuntime.RuntimeState P}
    (advance : PerimetralRuntime.ExecutedAdvance source)
    {scope : ParentScope source}
    (oldFiber : ConstitutiveFiber scope)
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
    | .inl slot => oldFiber.sourceEvidence slot
    | .inr slot => freshFiber.sourceEvidence slot
  formationEvidence
    | .inl slot => oldFiber.formationEvidence slot
    | .inr slot => freshFiber.formationEvidence slot
  targetEvidence
    | .inl slot => oldFiber.targetEvidence slot
    | .inr slot => freshFiber.targetEvidence slot
  provenanceEvidence
    | .inl slot => oldFiber.provenanceEvidence slot
    | .inr slot => freshFiber.provenanceEvidence slot

end ConstitutiveFiber

/-- One local identity constituted under one exact Strong parent occurrence. -/
abbrev LocalIdentity {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    (fiber : ConstitutiveFiber scope) (slot : scope.Slot) :=
  ConstitutiveGrouping.LocalIdentity fiber.toConstitutive slot

namespace LocalIdentity

export ConstitutiveGrouping.LocalIdentity (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {slot : scope.Slot}

/-- Historical qualified projection preserved by the Strong facade. -/
abbrev position (identity : LocalIdentity fiber slot) : fiber.Position slot :=
  ConstitutiveGrouping.LocalIdentity.position identity

/-- Historical qualified projection preserved by the Strong facade. -/
abbrev occurrence (identity : LocalIdentity fiber slot) : fiber.Occurrence slot :=
  ConstitutiveGrouping.LocalIdentity.occurrence identity

/-- Historical qualified projection preserved by the Strong facade. -/
abbrev occurrenceExact (identity : LocalIdentity fiber slot) :
    identity.occurrence = fiber.realize slot identity.position :=
  ConstitutiveGrouping.LocalIdentity.occurrenceExact identity

/-- Canonical local identity at a constituted position. -/
def ofPosition (fiber : ConstitutiveFiber scope) (slot : scope.Slot)
    (position : fiber.Position slot) : LocalIdentity fiber slot :=
  { position := position
    occurrence := fiber.realize slot position
    occurrenceExact := rfl }

/-- Its Strong parent remains available and is not reconstructed from values. -/
def parent (_identity : LocalIdentity fiber slot) :
    History.Occurrence runtime.history.history :=
  scope.parent slot

def sourceEvidence (identity : LocalIdentity fiber slot) :
    fiber.SourceEvidence slot (scope.parent slot).locatedStep.source
      identity.position :=
  fiber.sourceEvidence slot identity.position

def formationEvidence (identity : LocalIdentity fiber slot) :
    fiber.FormationEvidence slot (scope.parent slot).locatedStep.step
      identity.position identity.occurrence :=
  identity.occurrenceExact.symm ▸
    fiber.formationEvidence slot identity.position

def targetEvidence (identity : LocalIdentity fiber slot) :
    fiber.TargetEvidence slot (scope.parent slot).locatedStep.target
      identity.position :=
  fiber.targetEvidence slot identity.position

def provenanceEvidence (identity : LocalIdentity fiber slot) :
    fiber.ProvenanceEvidence slot (scope.parent slot).locatedStep.step
      identity.position identity.occurrence :=
  identity.occurrenceExact.symm ▸
    fiber.provenanceEvidence slot identity.position

end LocalIdentity

/-- One constituted local identity together with its selected Strong slot. -/
abbrev ProducedAtom {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    (fiber : ConstitutiveFiber scope) :=
  ConstitutiveGrouping.ProducedAtom fiber.toConstitutive

/--
An instance-supplied carrier of complete profiles.  Components are constituted
local identities; pointwise equality is deliberately not promoted to equality
of profiles.
-/
abbrev ConstitutedProfiles {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    (fiber : ConstitutiveFiber scope) :=
  ConstitutiveGrouping.ConstitutedProfiles.{uProfile} fiber.toConstitutive

namespace ConstitutedProfiles

variable {P : CircularPresentation}

/-- Retain a profile carrier and all its old components along one advance. -/
def retained
    {source : PerimetralRuntime.RuntimeState P}
    (advance : PerimetralRuntime.ExecutedAdvance source)
    {scope : ParentScope source}
    {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) :
    ConstitutedProfiles (ConstitutiveFiber.retained advance fiber) where
  Profile := profiles.Profile
  component := fun profile slot =>
    let old := profiles.component profile slot
    { position := old.position
      occurrence := old.occurrence
      occurrenceExact := old.occurrenceExact }

/--
Extend old profiles with explicitly supplied components below fresh slots.
The old profile carrier is retained, while the fresh components remain
positive instance data rather than being reconstructed from profile values.
-/
def extended
    {source : PerimetralRuntime.RuntimeState P}
    (advance : PerimetralRuntime.ExecutedAdvance source)
    {scope : ParentScope source}
    {oldFiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles oldFiber)
    {FreshSlot : Type uNewSlot}
    {freshFiber : ConstitutiveFiber (ParentScope.fresh advance FreshSlot)}
    (freshComponent :
      (profile : profiles.Profile) → (slot : FreshSlot) →
        LocalIdentity freshFiber slot) :
    ConstitutedProfiles
      (ConstitutiveFiber.extended advance oldFiber freshFiber) where
  Profile := profiles.Profile
  component profile
    | .inl slot =>
        let old := profiles.component profile slot
        { position := old.position
          occurrence := old.occurrence
          occurrenceExact := old.occurrenceExact }
    | .inr slot =>
        let fresh := freshComponent profile slot
        { position := fresh.position
          occurrence := fresh.occurrence
          occurrenceExact := fresh.occurrenceExact }

end ConstitutedProfiles

/--
Constitutive extension of parents, fibres, and profile components for one
executed runtime advance.  This package contains no operational rule; rule
extension remains the separate `HistoricalSystemExtension` below.
-/
abbrev HistoricalCarrierExtension
    {P : CircularPresentation}
    {source : PerimetralRuntime.RuntimeState P}
    (advance : PerimetralRuntime.ExecutedAdvance source)
    {scope : ParentScope source}
    {oldFiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles oldFiber)
    {FreshSlot : Type uNewSlot}
    (freshFiber : ConstitutiveFiber (ParentScope.fresh advance FreshSlot)) :=
  ConstitutiveGrouping.HistoricalCarrierExtension
    advance.toConstitutive profiles freshFiber.toConstitutive

namespace HistoricalCarrierExtension

variable {P : CircularPresentation}
  {source : PerimetralRuntime.RuntimeState P}
  {advance : PerimetralRuntime.ExecutedAdvance source}
  {scope : ParentScope source}
  {oldFiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles oldFiber}
  {FreshSlot : Type uNewSlot}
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

/-- Optional exact reindexing of a profile carrier; it creates no new engine. -/
abbrev ExactProfileReindexing {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) :=
  ConstitutiveGrouping.ExactProfileReindexing.{uReindexed} profiles

namespace ExactProfileReindexing

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}

def constitutedProfiles (reindexing : ExactProfileReindexing profiles) :
    ConstitutedProfiles fiber where
  Profile := reindexing.Carrier
  component := fun profile slot =>
    profiles.component (reindexing.exact.forward profile) slot

end ExactProfileReindexing

/-- One homogeneous directed engine over a constituted profile carrier. -/
abbrev ConstitutiveGroupingSystem
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) :=
  ConstitutiveGrouping.ConstitutiveGroupingSystem.{uDynamics} profiles

/--
Optional executed provenance for the exact steps already used by the engine.
It cannot replace `system.Step`; `actionExact` ties the authorized relational
execution pointwise to `system.act`.
-/
abbrev ExecutedStepAuthority
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles) :=
  ConstitutiveGrouping.ExecutedStepAuthority.{uAuthority} system

/-- Execution of one exact homogeneous trace. -/
abbrev ExecutedTransport
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    (source target : profiles.Profile) :=
  ConstitutiveGrouping.ExecutedTransport system source target

namespace ExecutedTransport

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {source target : profiles.Profile}

/-- Output is computed from the stored trace and input. -/
def output (executed : ExecutedTransport system source target) :
    system.Payload target :=
  ConstitutiveGrouping.ExecutedTransport.output executed

theorem targetAccepted (executed : ExecutedTransport system source target) :
    system.Accept target executed.output :=
  ConstitutiveGrouping.ExecutedTransport.targetAccepted executed

end ExecutedTransport

/-- Structural binary join; no payload is executed at this level. -/
abbrev StructuralJoin
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    (left right : profiles.Profile) :=
  ConstitutiveGrouping.StructuralJoin system left right

/-- Both exact branches of one structural join are executed. -/
abbrev ExecutedJoin
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    {left right : profiles.Profile}
    (structural : StructuralJoin system left right) :=
  ConstitutiveGrouping.ExecutedJoin system structural

namespace ExecutedJoin

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {left right : profiles.Profile}
  {structural : StructuralJoin system left right}

def leftTransport (executed : ExecutedJoin system structural) :
    ExecutedTransport system left structural.join.target :=
  ConstitutiveGrouping.ExecutedJoin.leftTransport executed

def rightTransport (executed : ExecutedJoin system structural) :
    ExecutedTransport system right structural.join.target :=
  ConstitutiveGrouping.ExecutedJoin.rightTransport executed

def leftOutput (executed : ExecutedJoin system structural) :
    system.Payload structural.join.target :=
  ConstitutiveGrouping.ExecutedJoin.leftOutput executed

def rightOutput (executed : ExecutedJoin system structural) :
    system.Payload structural.join.target :=
  ConstitutiveGrouping.ExecutedJoin.rightOutput executed

end ExecutedJoin

/-- Payload convergence is separate from the existence of a common target. -/
abbrev CoherentExecutedJoin
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {left right : profiles.Profile}
    {structural : StructuralJoin system left right}
    (executed : ExecutedJoin system structural) :=
  ConstitutiveGrouping.CoherentExecutedJoin executed

/-- Coherent grouping of explicitly distinct source profiles. -/
abbrev NontrivialCoherentJoin
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {left right : profiles.Profile}
    {structural : StructuralJoin system left right}
    (executed : ExecutedJoin system structural) :=
  ConstitutiveGrouping.NontrivialCoherentJoin executed

/-- A positively nonempty family of homogeneous traces to one stored target. -/
abbrev GroupingFan
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles) :=
  ConstitutiveGrouping.GroupingFan.{uIndex} system

abbrev ExecutedFan
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    (fan : GroupingFan system) :=
  ConstitutiveGrouping.ExecutedFan system fan

namespace ExecutedFan

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {fan : GroupingFan system}

def output (executed : ExecutedFan system fan) (index : fan.Index) :
    system.Payload fan.target :=
  ConstitutiveGrouping.ExecutedFan.output executed index

theorem outputAccepted (executed : ExecutedFan system fan)
    (index : fan.Index) : system.Accept fan.target (executed.output index) :=
  ConstitutiveGrouping.ExecutedFan.outputAccepted executed index

end ExecutedFan

abbrev CoherentExecutedFan
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {fan : GroupingFan system}
    (executed : ExecutedFan system fan) :=
  ConstitutiveGrouping.CoherentExecutedFan executed

/-- Nontriviality of an n-ary grouping is witnessed by a second source. -/
abbrev NontrivialCoherentFan
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {fan : GroupingFan system}
    (executed : ExecutedFan system fan) :=
  ConstitutiveGrouping.NontrivialCoherentFan executed

set_option linter.checkUnivs false
/--
Source-indexed production into a carrier distinct from profile states.
The target and dependent production receipt intentionally inhabit independent
universes, while `Target` remains part of the public image interface.
-/
abbrev ProducedOperationalImage
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) :=
  ConstitutiveGrouping.ProducedOperationalImage.{uOperational, uProduction}
    profiles
set_option linter.checkUnivs true

abbrev ProducedTargetOccurrence
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.ProducedTargetOccurrence image

namespace ProducedOperationalImage

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}

/-- Execute the image once and retain the dependent production receipt. -/
def produce (image : ProducedOperationalImage profiles)
    (source : profiles.Profile) : ProducedTargetOccurrence image :=
  ConstitutiveGrouping.ProducedOperationalImage.produce image source

end ProducedOperationalImage

/-!
`SemanticImage` currently ranges over small executable carriers.  The base
production layer above remains universe-polymorphic, including its independent
receipt universe; this optional adapter is available exactly when the source
profile and target carriers inhabit `Type`.
-/

abbrev OperationalImageSemantics
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles.{0} fiber}
    (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.OperationalImageSemantics image

namespace OperationalImageSemantics

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles.{0} fiber}
  {image : ProducedOperationalImage profiles}

def description (semantics : OperationalImageSemantics image) :
    SemanticImage.Description :=
  ConstitutiveGrouping.OperationalImageSemantics.description semantics

theorem admission (semantics : OperationalImageSemantics image) :
    SemanticImage.Admission semantics.description :=
  ConstitutiveGrouping.OperationalImageSemantics.admission semantics

end OperationalImageSemantics

/-- Semantic admission augments but never reconstructs a production receipt. -/
abbrev AdmittedProducedTarget
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles.{0} fiber}
    {image : ProducedOperationalImage profiles}
    (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.AdmittedProducedTarget semantics

namespace AdmittedProducedTarget

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles.{0} fiber}
  {image : ProducedOperationalImage profiles}
  {semantics : OperationalImageSemantics image}

def ofOccurrence (occurrence : ProducedTargetOccurrence image) :
    AdmittedProducedTarget semantics :=
  ConstitutiveGrouping.AdmittedProducedTarget.ofOccurrence occurrence

end AdmittedProducedTarget

/-- Equality of produced targets does not erase either production receipt. -/
abbrev ExecutedOperationalGrouping
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.ExecutedOperationalGrouping image

abbrev NontrivialOperationalGrouping
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {image : ProducedOperationalImage profiles}
    (executed : ExecutedOperationalGrouping image) :=
  ConstitutiveGrouping.NontrivialOperationalGrouping executed

/-- A positively nonempty produced family with one explicit common target. -/
abbrev OperationalGroupingFan
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.OperationalGroupingFan.{uIndex} image

/-- Nontriviality of an operational fan is separate from target convergence. -/
abbrev NontrivialOperationalGroupingFan
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {image : ProducedOperationalImage profiles}
    (fan : OperationalGroupingFan image) :=
  ConstitutiveGrouping.NontrivialOperationalGroupingFan fan

/-- Optional normalizing laws for exactly the same homogeneous step type. -/
abbrev Normalizable
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles) :=
  ConstitutiveGrouping.Normalizable system

namespace Normalizable

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}

def toRules (normalizable : Normalizable system) : Grouping.Rules :=
  ConstitutiveGrouping.Normalizable.toRules normalizable

def normalize (normalizable : Normalizable system)
    (source : profiles.Profile) :
    Grouping.Rules.Normalized normalizable.toRules source :=
  ConstitutiveGrouping.Normalizable.normalize normalizable source

end Normalizable

/-- Optional agreement between homogeneous reduction and produced targets. -/
abbrev ReductionImageAgreement
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    (normalizable : Normalizable system)
    (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.ReductionImageAgreement normalizable image

/-- A complete finite presentation is an optional quantitative layer. -/
abbrev FiniteNormalImage
    {P : CircularPresentation}
    {runtime : PerimetralRuntime.RuntimeState P}
    {scope : ParentScope runtime}
    {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    (normalizable : Normalizable system) :=
  ConstitutiveGrouping.FiniteNormalImage normalizable

namespace FiniteNormalImage

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime}
  {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {normalizable : Normalizable system}

def frontier (finite : FiniteNormalImage normalizable) :
    List profiles.Profile :=
  ConstitutiveGrouping.FiniteNormalImage.frontier finite

theorem frontier_exact (finite : FiniteNormalImage normalizable)
    (profile : profiles.Profile) :
    profile ∈ finite.frontier ↔ normalizable.toRules.normal profile = profile :=
  ConstitutiveGrouping.FiniteNormalImage.frontier_exact finite profile

end FiniteNormalImage

/--
Operational extension from an old grouping system to a new one.  Their
runtime histories, parent scopes, fibres, and profile carriers may differ;
the embedding and lifted traces are the explicit rule-level transport.
-/
abbrev HistoricalSystemExtension
    {P : CircularPresentation}
    {oldRuntime newRuntime : PerimetralRuntime.RuntimeState P}
    {oldScope : ParentScope oldRuntime}
    {newScope : ParentScope newRuntime}
    {oldFiber : ConstitutiveFiber oldScope}
    {newFiber : ConstitutiveFiber newScope}
    {oldProfiles : ConstitutedProfiles oldFiber}
    {newProfiles : ConstitutedProfiles newFiber}
    {oldSystem : ConstitutiveGroupingSystem oldProfiles}
    {newSystem : ConstitutiveGroupingSystem newProfiles}
    (oldNormalizable : Normalizable oldSystem)
    (newNormalizable : Normalizable newSystem) :=
  ConstitutiveGrouping.HistoricalSystemExtension
    oldNormalizable newNormalizable

namespace HistoricalSystemExtension

variable {P : CircularPresentation}
  {oldRuntime newRuntime : PerimetralRuntime.RuntimeState P}
  {oldScope : ParentScope oldRuntime}
  {newScope : ParentScope newRuntime}
  {oldFiber : ConstitutiveFiber oldScope}
  {newFiber : ConstitutiveFiber newScope}
  {oldProfiles : ConstitutedProfiles oldFiber}
  {newProfiles : ConstitutedProfiles newFiber}
  {oldSystem : ConstitutiveGroupingSystem oldProfiles}
  {newSystem : ConstitutiveGroupingSystem newProfiles}
  {oldNormalizable : Normalizable oldSystem}
  {newNormalizable : Normalizable newSystem}

def rulesExtension
    (extension : HistoricalSystemExtension oldNormalizable newNormalizable) :
    Grouping.Extension oldNormalizable.toRules newNormalizable.toRules :=
  ConstitutiveGrouping.HistoricalSystemExtension.rulesExtension extension

theorem renormalized
    (extension : HistoricalSystemExtension oldNormalizable newNormalizable)
    (source : oldProfiles.Profile) :
    newNormalizable.toRules.normal
        (extension.embedding (oldNormalizable.toRules.normal source)) =
      newNormalizable.toRules.normal (extension.embedding source) :=
  ConstitutiveGrouping.HistoricalSystemExtension.renormalized extension source

end HistoricalSystemExtension

/-!
## Historical qualified API

The public Strong facade predates the common constitutive engine.  Type
abbreviations preserve definitional equality, but Lean does not automatically
recreate the old qualified constructor and projection names.  The declarations
below are therefore thin, definitionally transparent aliases.  They preserve
source compatibility without introducing a second implementation.
-/

namespace ConstitutedProfiles

export ConstitutiveGrouping.ConstitutedProfiles (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}

abbrev Profile (profiles : ConstitutedProfiles fiber) :=
  ConstitutiveGrouping.ConstitutedProfiles.Profile profiles

abbrev component (profiles : ConstitutedProfiles fiber) :=
  ConstitutiveGrouping.ConstitutedProfiles.component profiles

end ConstitutedProfiles

namespace HistoricalCarrierExtension

export ConstitutiveGrouping.HistoricalCarrierExtension (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {source : PerimetralRuntime.RuntimeState P}
  {advance : PerimetralRuntime.ExecutedAdvance source}
  {scope : ParentScope source} {oldFiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles oldFiber} {FreshSlot : Type uNewSlot}
  {freshFiber : ConstitutiveFiber (ParentScope.fresh advance FreshSlot)}

abbrev freshComponent
    (extension : HistoricalCarrierExtension advance profiles freshFiber) :=
  ConstitutiveGrouping.HistoricalCarrierExtension.freshComponent extension

end HistoricalCarrierExtension

namespace ExactProfileReindexing

export ConstitutiveGrouping.ExactProfileReindexing (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}

abbrev Carrier (reindexing : ExactProfileReindexing profiles) :=
  ConstitutiveGrouping.ExactProfileReindexing.Carrier reindexing

abbrev exact (reindexing : ExactProfileReindexing profiles) :=
  ConstitutiveGrouping.ExactProfileReindexing.exact reindexing

end ExactProfileReindexing

namespace ConstitutiveGroupingSystem

export ConstitutiveGrouping.ConstitutiveGroupingSystem (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}

abbrev Step (system : ConstitutiveGroupingSystem profiles) :=
  ConstitutiveGrouping.ConstitutiveGroupingSystem.Step system
abbrev Payload (system : ConstitutiveGroupingSystem profiles) :=
  ConstitutiveGrouping.ConstitutiveGroupingSystem.Payload system
abbrev Accept (system : ConstitutiveGroupingSystem profiles) :=
  ConstitutiveGrouping.ConstitutiveGroupingSystem.Accept system
abbrev act (system : ConstitutiveGroupingSystem profiles)
    {source target : profiles.Profile} :
    system.Step source target → system.Payload source → system.Payload target :=
  ConstitutiveGrouping.ConstitutiveGroupingSystem.act system
abbrev preserves (system : ConstitutiveGroupingSystem profiles)
    {source target : profiles.Profile} :
    (step : system.Step source target) →
    (payload : system.Payload source) → system.Accept source payload →
      system.Accept target (system.act step payload) :=
  ConstitutiveGrouping.ConstitutiveGroupingSystem.preserves system

end ConstitutiveGroupingSystem

namespace ExecutedStepAuthority

export ConstitutiveGrouping.ExecutedStepAuthority (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}

abbrev Relation (executed : ExecutedStepAuthority system) :=
  ConstitutiveGrouping.ExecutedStepAuthority.Relation executed
abbrev Discovered (executed : ExecutedStepAuthority system)
    {source target : profiles.Profile}
    (relation : executed.Relation source target) :=
  ConstitutiveGrouping.ExecutedStepAuthority.Discovered executed relation
abbrev Authorized (executed : ExecutedStepAuthority system)
    {source target : profiles.Profile}
    (relation : executed.Relation source target)
    (discovery : executed.Discovered relation) :=
  ConstitutiveGrouping.ExecutedStepAuthority.Authorized executed relation discovery
abbrev relationOf (executed : ExecutedStepAuthority system)
    {source target : profiles.Profile} :
    system.Step source target → executed.Relation source target :=
  ConstitutiveGrouping.ExecutedStepAuthority.relationOf executed
abbrev discoveryOf (executed : ExecutedStepAuthority system)
    {source target : profiles.Profile} (step : system.Step source target) :
    executed.Discovered (executed.relationOf step) :=
  ConstitutiveGrouping.ExecutedStepAuthority.discoveryOf executed step
abbrev authorizationOf (executed : ExecutedStepAuthority system)
    {source target : profiles.Profile} (step : system.Step source target) :
    executed.Authorized (executed.relationOf step) (executed.discoveryOf step) :=
  ConstitutiveGrouping.ExecutedStepAuthority.authorizationOf executed step
abbrev executeRelation (executed : ExecutedStepAuthority system)
    {source target : profiles.Profile}
    (relation : executed.Relation source target)
    (discovery : executed.Discovered relation) :
    executed.Authorized relation discovery →
      system.Payload source → system.Payload target :=
  ConstitutiveGrouping.ExecutedStepAuthority.executeRelation executed
    relation discovery
abbrev actionExact (executed : ExecutedStepAuthority system)
    {source target : profiles.Profile} (step : system.Step source target)
    (payload : system.Payload source) :
    system.act step payload =
      executed.executeRelation (executed.relationOf step)
        (executed.discoveryOf step) (executed.authorizationOf step) payload :=
  ConstitutiveGrouping.ExecutedStepAuthority.actionExact executed step payload

end ExecutedStepAuthority

namespace ExecutedTransport

export ConstitutiveGrouping.ExecutedTransport (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {source target : profiles.Profile}

abbrev trace (executed : ExecutedTransport system source target) :=
  ConstitutiveGrouping.ExecutedTransport.trace executed
abbrev input (executed : ExecutedTransport system source target) :=
  ConstitutiveGrouping.ExecutedTransport.input executed
abbrev sourceAccepted (executed : ExecutedTransport system source target) :=
  ConstitutiveGrouping.ExecutedTransport.sourceAccepted executed

end ExecutedTransport

namespace StructuralJoin

export ConstitutiveGrouping.StructuralJoin (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {left right : profiles.Profile}

abbrev join (structural : StructuralJoin system left right) :=
  ConstitutiveGrouping.StructuralJoin.join structural

end StructuralJoin

namespace ExecutedJoin

export ConstitutiveGrouping.ExecutedJoin (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {left right : profiles.Profile}
  {structural : StructuralJoin system left right}

abbrev leftInput (executed : ExecutedJoin system structural) :=
  ConstitutiveGrouping.ExecutedJoin.leftInput executed
abbrev leftAccepted (executed : ExecutedJoin system structural) :=
  ConstitutiveGrouping.ExecutedJoin.leftAccepted executed
abbrev rightInput (executed : ExecutedJoin system structural) :=
  ConstitutiveGrouping.ExecutedJoin.rightInput executed
abbrev rightAccepted (executed : ExecutedJoin system structural) :=
  ConstitutiveGrouping.ExecutedJoin.rightAccepted executed

end ExecutedJoin

namespace CoherentExecutedJoin

export ConstitutiveGrouping.CoherentExecutedJoin (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {left right : profiles.Profile}
  {structural : StructuralJoin system left right}
  {executed : ExecutedJoin system structural}

abbrev outputsConverge (coherent : CoherentExecutedJoin executed) :=
  ConstitutiveGrouping.CoherentExecutedJoin.outputsConverge coherent

end CoherentExecutedJoin

namespace NontrivialCoherentJoin

export ConstitutiveGrouping.NontrivialCoherentJoin (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {left right : profiles.Profile}
  {structural : StructuralJoin system left right}
  {executed : ExecutedJoin system structural}

abbrev coherent (nontrivial : NontrivialCoherentJoin executed) :=
  ConstitutiveGrouping.NontrivialCoherentJoin.coherent nontrivial
abbrev sourcesDistinct (nontrivial : NontrivialCoherentJoin executed) :=
  ConstitutiveGrouping.NontrivialCoherentJoin.sourcesDistinct nontrivial

end NontrivialCoherentJoin

namespace GroupingFan

export ConstitutiveGrouping.GroupingFan (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}

abbrev Index (fan : GroupingFan system) :=
  ConstitutiveGrouping.GroupingFan.Index fan
abbrev anchor (fan : GroupingFan system) :=
  ConstitutiveGrouping.GroupingFan.anchor fan
abbrev source (fan : GroupingFan system) :=
  ConstitutiveGrouping.GroupingFan.source fan
abbrev target (fan : GroupingFan system) :=
  ConstitutiveGrouping.GroupingFan.target fan
abbrev branch (fan : GroupingFan system) :=
  ConstitutiveGrouping.GroupingFan.branch fan

end GroupingFan

namespace ExecutedFan

export ConstitutiveGrouping.ExecutedFan (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {fan : GroupingFan system}

abbrev input (executed : ExecutedFan system fan) :=
  ConstitutiveGrouping.ExecutedFan.input executed
abbrev accepted (executed : ExecutedFan system fan) :=
  ConstitutiveGrouping.ExecutedFan.accepted executed

end ExecutedFan

namespace CoherentExecutedFan

export ConstitutiveGrouping.CoherentExecutedFan (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {fan : GroupingFan system} {executed : ExecutedFan system fan}

abbrev commonOutput (coherent : CoherentExecutedFan executed) :=
  ConstitutiveGrouping.CoherentExecutedFan.commonOutput coherent
abbrev converges (coherent : CoherentExecutedFan executed) :=
  ConstitutiveGrouping.CoherentExecutedFan.converges coherent

end CoherentExecutedFan

namespace NontrivialCoherentFan

export ConstitutiveGrouping.NontrivialCoherentFan (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {fan : GroupingFan system} {executed : ExecutedFan system fan}

abbrev coherent (nontrivial : NontrivialCoherentFan executed) :=
  ConstitutiveGrouping.NontrivialCoherentFan.coherent nontrivial
abbrev second (nontrivial : NontrivialCoherentFan executed) :=
  ConstitutiveGrouping.NontrivialCoherentFan.second nontrivial
abbrev sourcesDistinct (nontrivial : NontrivialCoherentFan executed) :=
  ConstitutiveGrouping.NontrivialCoherentFan.sourcesDistinct nontrivial

end NontrivialCoherentFan

namespace ProducedOperationalImage

export ConstitutiveGrouping.ProducedOperationalImage (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}

abbrev Target (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.ProducedOperationalImage.Target image
abbrev Production (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.ProducedOperationalImage.Production image
abbrev execute (image : ProducedOperationalImage profiles) :=
  ConstitutiveGrouping.ProducedOperationalImage.execute image

end ProducedOperationalImage

namespace ProducedTargetOccurrence

export ConstitutiveGrouping.ProducedTargetOccurrence (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}

abbrev source (occurrence : ProducedTargetOccurrence image) :=
  ConstitutiveGrouping.ProducedTargetOccurrence.source occurrence
abbrev target (occurrence : ProducedTargetOccurrence image) :=
  ConstitutiveGrouping.ProducedTargetOccurrence.target occurrence
abbrev production (occurrence : ProducedTargetOccurrence image) :=
  ConstitutiveGrouping.ProducedTargetOccurrence.production occurrence

end ProducedTargetOccurrence

namespace OperationalImageSemantics

export ConstitutiveGrouping.OperationalImageSemantics (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles.{0} fiber}
  {image : ProducedOperationalImage profiles}

abbrev SourcePayload (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.SourcePayload semantics
abbrev SourceAccept (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.SourceAccept semantics
abbrev TargetAccept (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.TargetAccept semantics
abbrev action (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.action semantics
abbrev canonical (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.canonical semantics
abbrev reflect (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.reflect semantics
abbrev SourceInvariant (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.SourceInvariant semantics
abbrev invariant (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.invariant semantics
abbrev canonicalExact (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.canonicalExact semantics
abbrev preserves (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.preserves semantics
abbrev reflects (semantics : OperationalImageSemantics image) :=
  ConstitutiveGrouping.OperationalImageSemantics.reflects semantics

end OperationalImageSemantics

namespace AdmittedProducedTarget

export ConstitutiveGrouping.AdmittedProducedTarget (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles.{0} fiber}
  {image : ProducedOperationalImage profiles}
  {semantics : OperationalImageSemantics image}

abbrev occurrence (admitted : AdmittedProducedTarget semantics) :=
  ConstitutiveGrouping.AdmittedProducedTarget.occurrence admitted
abbrev specification (admitted : AdmittedProducedTarget semantics) :=
  ConstitutiveGrouping.AdmittedProducedTarget.specification admitted

end AdmittedProducedTarget

namespace ExecutedOperationalGrouping

export ConstitutiveGrouping.ExecutedOperationalGrouping (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}

abbrev left (executed : ExecutedOperationalGrouping image) :=
  ConstitutiveGrouping.ExecutedOperationalGrouping.left executed
abbrev right (executed : ExecutedOperationalGrouping image) :=
  ConstitutiveGrouping.ExecutedOperationalGrouping.right executed
abbrev targetsConverge (executed : ExecutedOperationalGrouping image) :=
  ConstitutiveGrouping.ExecutedOperationalGrouping.targetsConverge executed

end ExecutedOperationalGrouping

namespace NontrivialOperationalGrouping

export ConstitutiveGrouping.NontrivialOperationalGrouping (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}
  {executed : ExecutedOperationalGrouping image}

abbrev sourcesDistinct (nontrivial : NontrivialOperationalGrouping executed) :=
  ConstitutiveGrouping.NontrivialOperationalGrouping.sourcesDistinct nontrivial

end NontrivialOperationalGrouping

namespace OperationalGroupingFan

export ConstitutiveGrouping.OperationalGroupingFan (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}

abbrev Index (fan : OperationalGroupingFan image) :=
  ConstitutiveGrouping.OperationalGroupingFan.Index fan
abbrev anchor (fan : OperationalGroupingFan image) :=
  ConstitutiveGrouping.OperationalGroupingFan.anchor fan
abbrev occurrence (fan : OperationalGroupingFan image) :=
  ConstitutiveGrouping.OperationalGroupingFan.occurrence fan
abbrev commonTarget (fan : OperationalGroupingFan image) :=
  ConstitutiveGrouping.OperationalGroupingFan.commonTarget fan
abbrev converges (fan : OperationalGroupingFan image) :=
  ConstitutiveGrouping.OperationalGroupingFan.converges fan

end OperationalGroupingFan

namespace NontrivialOperationalGroupingFan

export ConstitutiveGrouping.NontrivialOperationalGroupingFan
  (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {image : ProducedOperationalImage profiles}
  {fan : OperationalGroupingFan image}

abbrev second (nontrivial : NontrivialOperationalGroupingFan fan) :=
  ConstitutiveGrouping.NontrivialOperationalGroupingFan.second nontrivial
abbrev sourcesDistinct (nontrivial : NontrivialOperationalGroupingFan fan) :=
  ConstitutiveGrouping.NontrivialOperationalGroupingFan.sourcesDistinct nontrivial

end NontrivialOperationalGroupingFan

namespace Normalizable

export ConstitutiveGrouping.Normalizable (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}

abbrev rank (normalizable : Normalizable system) :=
  ConstitutiveGrouping.Normalizable.rank normalizable
abbrev choices (normalizable : Normalizable system) :=
  ConstitutiveGrouping.Normalizable.choices normalizable
abbrev locate (normalizable : Normalizable system)
    {source target : profiles.Profile} (step : system.Step source target) :=
  ConstitutiveGrouping.Normalizable.locate normalizable step
abbrev decreases (normalizable : Normalizable system)
    {source target : profiles.Profile} (step : system.Step source target) :
    normalizable.rank target < normalizable.rank source :=
  ConstitutiveGrouping.Normalizable.decreases normalizable step
abbrev diamond (normalizable : Normalizable system)
    {source left right : profiles.Profile}
    (leftStep : system.Step source left)
    (rightStep : system.Step source right) : Grouping.Join system.Step left right :=
  ConstitutiveGrouping.Normalizable.diamond normalizable leftStep rightStep

end Normalizable

namespace ReductionImageAgreement

export ConstitutiveGrouping.ReductionImageAgreement (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {normalizable : Normalizable system}
  {image : ProducedOperationalImage profiles}

abbrev targetOfNormal
    (agreement : ReductionImageAgreement normalizable image) :=
  ConstitutiveGrouping.ReductionImageAgreement.targetOfNormal agreement
abbrev producedExact
    (agreement : ReductionImageAgreement normalizable image) :=
  ConstitutiveGrouping.ReductionImageAgreement.producedExact agreement

end ReductionImageAgreement

namespace FiniteNormalImage

export ConstitutiveGrouping.FiniteNormalImage (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {runtime : PerimetralRuntime.RuntimeState P}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {normalizable : Normalizable system}

abbrev equality (finite : FiniteNormalImage normalizable) :=
  ConstitutiveGrouping.FiniteNormalImage.equality finite
abbrev sources (finite : FiniteNormalImage normalizable) :=
  ConstitutiveGrouping.FiniteNormalImage.sources finite
abbrev complete (finite : FiniteNormalImage normalizable) :=
  ConstitutiveGrouping.FiniteNormalImage.complete finite

end FiniteNormalImage

namespace HistoricalSystemExtension

export ConstitutiveGrouping.HistoricalSystemExtension (mk rec recOn casesOn)

variable {P : CircularPresentation}
  {oldRuntime newRuntime : PerimetralRuntime.RuntimeState P}
  {oldScope : ParentScope oldRuntime} {newScope : ParentScope newRuntime}
  {oldFiber : ConstitutiveFiber oldScope}
  {newFiber : ConstitutiveFiber newScope}
  {oldProfiles : ConstitutedProfiles oldFiber}
  {newProfiles : ConstitutedProfiles newFiber}
  {oldSystem : ConstitutiveGroupingSystem oldProfiles}
  {newSystem : ConstitutiveGroupingSystem newProfiles}
  {oldNormalizable : Normalizable oldSystem}
  {newNormalizable : Normalizable newSystem}

abbrev embedding
    (extension : HistoricalSystemExtension oldNormalizable newNormalizable) :=
  ConstitutiveGrouping.HistoricalSystemExtension.embedding extension
abbrev lift
    (extension : HistoricalSystemExtension oldNormalizable newNormalizable)
    {source target : oldProfiles.Profile} :
    oldSystem.Step source target →
      Grouping.Trace newSystem.Step
        (extension.embedding source) (extension.embedding target) :=
  ConstitutiveGrouping.HistoricalSystemExtension.lift extension

end HistoricalSystemExtension

end PerimetralGrouping
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.PerimetralGrouping.ParentScope
#print axioms ConstitutiveSearch.PerimetralGrouping.ParentScope.toConstitutive
#print axioms ConstitutiveSearch.PerimetralGrouping.ParentScope.retained
#print axioms ConstitutiveSearch.PerimetralGrouping.ParentScope.fresh
#print axioms ConstitutiveSearch.PerimetralGrouping.ParentScope.extended
#print axioms ConstitutiveSearch.PerimetralGrouping.ParentScope.extended_old_fresh_parent_ne
#print axioms ConstitutiveSearch.PerimetralGrouping.perimeterInternalRoleScope
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutiveFiber
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutiveFiber.toConstitutive
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutiveFiber.positionOccurrenceTransport
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutiveFiber.retained
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutiveFiber.extended
#print axioms ConstitutiveSearch.PerimetralGrouping.LocalIdentity
#print axioms ConstitutiveSearch.PerimetralGrouping.LocalIdentity.ofPosition
#print axioms ConstitutiveSearch.PerimetralGrouping.LocalIdentity.parent
#print axioms ConstitutiveSearch.PerimetralGrouping.LocalIdentity.sourceEvidence
#print axioms ConstitutiveSearch.PerimetralGrouping.LocalIdentity.formationEvidence
#print axioms ConstitutiveSearch.PerimetralGrouping.LocalIdentity.targetEvidence
#print axioms ConstitutiveSearch.PerimetralGrouping.LocalIdentity.provenanceEvidence
#print axioms ConstitutiveSearch.PerimetralGrouping.ProducedAtom
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutedProfiles
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutedProfiles.retained
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutedProfiles.extended
#print axioms ConstitutiveSearch.PerimetralGrouping.HistoricalCarrierExtension
#print axioms ConstitutiveSearch.PerimetralGrouping.HistoricalCarrierExtension.extendedScope
#print axioms ConstitutiveSearch.PerimetralGrouping.HistoricalCarrierExtension.extendedFiber
#print axioms ConstitutiveSearch.PerimetralGrouping.HistoricalCarrierExtension.extendedProfiles
#print axioms ConstitutiveSearch.PerimetralGrouping.ExactProfileReindexing
#print axioms ConstitutiveSearch.PerimetralGrouping.ExactProfileReindexing.constitutedProfiles
#print axioms ConstitutiveSearch.PerimetralGrouping.ConstitutiveGroupingSystem
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedStepAuthority
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedTransport.output
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedTransport.targetAccepted
#print axioms ConstitutiveSearch.PerimetralGrouping.StructuralJoin
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedJoin.leftTransport
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedJoin.rightTransport
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedJoin.leftOutput
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedJoin.rightOutput
#print axioms ConstitutiveSearch.PerimetralGrouping.CoherentExecutedJoin
#print axioms ConstitutiveSearch.PerimetralGrouping.NontrivialCoherentJoin
#print axioms ConstitutiveSearch.PerimetralGrouping.GroupingFan
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedFan.output
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedFan.outputAccepted
#print axioms ConstitutiveSearch.PerimetralGrouping.CoherentExecutedFan
#print axioms ConstitutiveSearch.PerimetralGrouping.NontrivialCoherentFan
#print axioms ConstitutiveSearch.PerimetralGrouping.ProducedOperationalImage
#print axioms ConstitutiveSearch.PerimetralGrouping.ProducedOperationalImage.produce
#print axioms ConstitutiveSearch.PerimetralGrouping.OperationalImageSemantics
#print axioms ConstitutiveSearch.PerimetralGrouping.OperationalImageSemantics.description
#print axioms ConstitutiveSearch.PerimetralGrouping.OperationalImageSemantics.admission
#print axioms ConstitutiveSearch.PerimetralGrouping.ProducedTargetOccurrence
#print axioms ConstitutiveSearch.PerimetralGrouping.AdmittedProducedTarget
#print axioms ConstitutiveSearch.PerimetralGrouping.AdmittedProducedTarget.ofOccurrence
#print axioms ConstitutiveSearch.PerimetralGrouping.ExecutedOperationalGrouping
#print axioms ConstitutiveSearch.PerimetralGrouping.NontrivialOperationalGrouping
#print axioms ConstitutiveSearch.PerimetralGrouping.OperationalGroupingFan
#print axioms ConstitutiveSearch.PerimetralGrouping.NontrivialOperationalGroupingFan
#print axioms ConstitutiveSearch.PerimetralGrouping.Normalizable
#print axioms ConstitutiveSearch.PerimetralGrouping.Normalizable.toRules
#print axioms ConstitutiveSearch.PerimetralGrouping.Normalizable.normalize
#print axioms ConstitutiveSearch.PerimetralGrouping.ReductionImageAgreement
#print axioms ConstitutiveSearch.PerimetralGrouping.FiniteNormalImage
#print axioms ConstitutiveSearch.PerimetralGrouping.FiniteNormalImage.frontier
#print axioms ConstitutiveSearch.PerimetralGrouping.FiniteNormalImage.frontier_exact
#print axioms ConstitutiveSearch.PerimetralGrouping.HistoricalSystemExtension
#print axioms ConstitutiveSearch.PerimetralGrouping.HistoricalSystemExtension.rulesExtension
#print axioms ConstitutiveSearch.PerimetralGrouping.HistoricalSystemExtension.renormalized
/- AXIOM_AUDIT_END -/
