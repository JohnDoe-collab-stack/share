import ConstitutiveCircularity.Grouping.HistoricalProfiles
import ConstitutiveCircularity.Relation.Grouping.Rules

/-!
# Executed grouping dynamics

This module defines the homogeneous action, executed transports, joins, and
fans over profiles already constituted by the historical-profile authority.
Structural traces come from the primitive relation layer; no production image
or semantic admission is formed here.
-/

namespace ConstitutiveSearch
namespace ConstitutiveGrouping

open ConstitutiveRuntimeAuthority

universe uDynamics uAuthority uIndex

/-- One homogeneous directed engine over a constituted profile carrier. -/
structure ConstitutiveGroupingSystem
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    (profiles : ConstitutedProfiles fiber) where
  Step : profiles.Profile → profiles.Profile → Type uDynamics
  Payload : profiles.Profile → Type uDynamics
  Accept : (profile : profiles.Profile) → Payload profile → Prop
  act : {source target : profiles.Profile} →
    Step source target → Payload source → Payload target
  preserves : {source target : profiles.Profile} →
    (step : Step source target) → (payload : Payload source) →
    Accept source payload → Accept target (act step payload)

/-- Executed provenance tied pointwise to the homogeneous action. -/
structure ExecutedStepAuthority
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles) where
  Relation : profiles.Profile → profiles.Profile → Type uAuthority
  Discovered : {source target : profiles.Profile} →
    Relation source target → Type uAuthority
  Authorized : {source target : profiles.Profile} →
    (relation : Relation source target) → Discovered relation → Type uAuthority
  relationOf : {source target : profiles.Profile} →
    system.Step source target → Relation source target
  discoveryOf : {source target : profiles.Profile} →
    (step : system.Step source target) → Discovered (relationOf step)
  authorizationOf : {source target : profiles.Profile} →
    (step : system.Step source target) →
      Authorized (relationOf step) (discoveryOf step)
  executeRelation : {source target : profiles.Profile} →
    (relation : Relation source target) →
    (discovery : Discovered relation) → Authorized relation discovery →
    system.Payload source → system.Payload target
  actionExact : {source target : profiles.Profile} →
    (step : system.Step source target) →
    (payload : system.Payload source) →
      system.act step payload =
        executeRelation (relationOf step) (discoveryOf step)
          (authorizationOf step) payload

/-- Execution of one exact homogeneous trace. -/
structure ExecutedTransport
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    (source target : profiles.Profile) where
  trace : Grouping.Trace system.Step source target
  input : system.Payload source
  sourceAccepted : system.Accept source input

namespace ExecutedTransport

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {source target : profiles.Profile}

def output (executed : ExecutedTransport system source target) :
    system.Payload target :=
  Grouping.Trace.act (Step := system.Step) (D := system.Payload)
    system.act executed.trace executed.input

theorem targetAccepted (executed : ExecutedTransport system source target) :
    system.Accept target executed.output :=
  Grouping.Trace.act_preserves (Step := system.Step) (D := system.Payload)
    system.act system.Accept system.preserves
    executed.trace executed.input executed.sourceAccepted

end ExecutedTransport

/-- Structural binary join; no payload is executed at this level. -/
structure StructuralJoin
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    (left right : profiles.Profile) where
  join : Grouping.Join system.Step left right

/-- Both exact branches of one structural join are executed. -/
structure ExecutedJoin
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    {left right : profiles.Profile}
    (structural : StructuralJoin system left right) where
  leftInput : system.Payload left
  leftAccepted : system.Accept left leftInput
  rightInput : system.Payload right
  rightAccepted : system.Accept right rightInput

namespace ExecutedJoin

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {left right : profiles.Profile}
  {structural : StructuralJoin system left right}

def leftTransport (executed : ExecutedJoin system structural) :
    ExecutedTransport system left structural.join.target :=
  { trace := structural.join.left
    input := executed.leftInput
    sourceAccepted := executed.leftAccepted }

def rightTransport (executed : ExecutedJoin system structural) :
    ExecutedTransport system right structural.join.target :=
  { trace := structural.join.right
    input := executed.rightInput
    sourceAccepted := executed.rightAccepted }

def leftOutput (executed : ExecutedJoin system structural) :
    system.Payload structural.join.target :=
  executed.leftTransport.output

def rightOutput (executed : ExecutedJoin system structural) :
    system.Payload structural.join.target :=
  executed.rightTransport.output

end ExecutedJoin

structure CoherentExecutedJoin
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {left right : profiles.Profile}
    {structural : StructuralJoin system left right}
    (executed : ExecutedJoin system structural) : Prop where
  outputsConverge : executed.leftOutput = executed.rightOutput

structure NontrivialCoherentJoin
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {left right : profiles.Profile}
    {structural : StructuralJoin system left right}
    (executed : ExecutedJoin system structural) : Prop where
  coherent : CoherentExecutedJoin executed
  sourcesDistinct : left ≠ right

structure GroupingFan
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles) where
  Index : Type uIndex
  anchor : Index
  source : Index → profiles.Profile
  target : profiles.Profile
  branch : (index : Index) → Grouping.Trace system.Step (source index) target

structure ExecutedFan
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles)
    (fan : GroupingFan system) where
  input : (index : fan.Index) → system.Payload (fan.source index)
  accepted : (index : fan.Index) →
    system.Accept (fan.source index) (input index)

namespace ExecutedFan

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}
  {fan : GroupingFan system}

def output (executed : ExecutedFan system fan) (index : fan.Index) :
    system.Payload fan.target :=
  Grouping.Trace.act (Step := system.Step) (D := system.Payload)
    system.act (fan.branch index) (executed.input index)

theorem outputAccepted (executed : ExecutedFan system fan)
    (index : fan.Index) : system.Accept fan.target (executed.output index) :=
  Grouping.Trace.act_preserves (Step := system.Step) (D := system.Payload)
    system.act system.Accept system.preserves
    (fan.branch index) (executed.input index) (executed.accepted index)

end ExecutedFan

structure CoherentExecutedFan
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {fan : GroupingFan system}
    (executed : ExecutedFan system fan) where
  commonOutput : system.Payload fan.target
  converges : (index : fan.Index) → executed.output index = commonOutput

structure NontrivialCoherentFan
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    {fan : GroupingFan system}
    (executed : ExecutedFan system fan) where
  coherent : CoherentExecutedFan executed
  second : fan.Index
  sourcesDistinct : fan.source fan.anchor ≠ fan.source second

end ConstitutiveGrouping
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ConstitutiveGroupingSystem
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedStepAuthority
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedTransport
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedTransport.output
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedTransport.targetAccepted
#print axioms ConstitutiveSearch.ConstitutiveGrouping.StructuralJoin
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedJoin
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedJoin.leftTransport
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedJoin.rightTransport
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedJoin.leftOutput
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedJoin.rightOutput
#print axioms ConstitutiveSearch.ConstitutiveGrouping.CoherentExecutedJoin
#print axioms ConstitutiveSearch.ConstitutiveGrouping.NontrivialCoherentJoin
#print axioms ConstitutiveSearch.ConstitutiveGrouping.GroupingFan
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedFan
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedFan.output
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ExecutedFan.outputAccepted
#print axioms ConstitutiveSearch.ConstitutiveGrouping.CoherentExecutedFan
#print axioms ConstitutiveSearch.ConstitutiveGrouping.NontrivialCoherentFan
/- AXIOM_AUDIT_END -/
