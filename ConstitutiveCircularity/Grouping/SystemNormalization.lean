import ConstitutiveCircularity.Grouping.Production
import ConstitutiveCircularity.Relation.Grouping.HistoricalExtension

/-!
# Normalization of constituted grouping systems

Normalization equips the already constituted homogeneous dynamics with finite
choices, a decreasing rank, and diamonds.  Agreement with an operational image
consumes the image already produced by the production layer.  Historical
extension transports old steps into actual traces of the new system.
-/

namespace ConstitutiveSearch
namespace ConstitutiveGrouping

open ConstitutiveRuntimeAuthority

/-- Optional normalizing laws for exactly the same homogeneous step type. -/
structure Normalizable
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    (system : ConstitutiveGroupingSystem profiles) where
  rank : profiles.Profile → Nat
  choices : (source : profiles.Profile) →
    List ((target : profiles.Profile) × system.Step source target)
  locate : {source target : profiles.Profile} →
    (step : system.Step source target) →
      {entry : (next : profiles.Profile) × system.Step source next //
        entry ∈ choices source ∧
          HEq entry (⟨target, step⟩ :
            (next : profiles.Profile) × system.Step source next)}
  decreases : {source target : profiles.Profile} →
    system.Step source target → rank target < rank source
  diamond : {source left right : profiles.Profile} →
    system.Step source left → system.Step source right →
      Grouping.Join system.Step left right

namespace Normalizable

variable {authority : Authority} {runtime : RuntimeState authority}
  {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
  {profiles : ConstitutedProfiles fiber}
  {system : ConstitutiveGroupingSystem profiles}

def toRules (normalizable : Normalizable system) : Grouping.Rules where
  State := profiles.Profile
  Step := system.Step
  rank := normalizable.rank
  choices := normalizable.choices
  locate := normalizable.locate
  decreases := normalizable.decreases
  diamond := normalizable.diamond

def normalize (normalizable : Normalizable system)
    (source : profiles.Profile) :
    Grouping.Rules.Normalized normalizable.toRules source :=
  normalizable.toRules.normalize source

end Normalizable

/-- Optional agreement between homogeneous reduction and produced targets. -/
structure ReductionImageAgreement
    {authority : Authority} {runtime : RuntimeState authority}
    {scope : ParentScope runtime} {fiber : ConstitutiveFiber scope}
    {profiles : ConstitutedProfiles fiber}
    {system : ConstitutiveGroupingSystem profiles}
    (normalizable : Normalizable system)
    (image : ProducedOperationalImage profiles) where
  targetOfNormal : profiles.Profile → image.Target
  producedExact : (source : profiles.Profile) →
    (image.execute source).1 =
      targetOfNormal (normalizable.toRules.normal source)

/-- Explicit operational extension between two historically constituted systems. -/
structure HistoricalSystemExtension
    {authority : Authority}
    {oldRuntime newRuntime : RuntimeState authority}
    {oldScope : ParentScope oldRuntime} {newScope : ParentScope newRuntime}
    {oldFiber : ConstitutiveFiber oldScope}
    {newFiber : ConstitutiveFiber newScope}
    {oldProfiles : ConstitutedProfiles oldFiber}
    {newProfiles : ConstitutedProfiles newFiber}
    {oldSystem : ConstitutiveGroupingSystem oldProfiles}
    {newSystem : ConstitutiveGroupingSystem newProfiles}
    (oldNormalizable : Normalizable oldSystem)
    (newNormalizable : Normalizable newSystem) where
  embedding : oldProfiles.Profile → newProfiles.Profile
  lift : {source target : oldProfiles.Profile} →
    oldSystem.Step source target →
      Grouping.Trace newSystem.Step (embedding source) (embedding target)

namespace HistoricalSystemExtension

variable {authority : Authority}
  {oldRuntime newRuntime : RuntimeState authority}
  {oldScope : ParentScope oldRuntime} {newScope : ParentScope newRuntime}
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
    Grouping.Extension oldNormalizable.toRules newNormalizable.toRules where
  embedding := extension.embedding
  lift := extension.lift

theorem renormalized
    (extension : HistoricalSystemExtension oldNormalizable newNormalizable)
    (source : oldProfiles.Profile) :
    newNormalizable.toRules.normal
        (extension.embedding (oldNormalizable.toRules.normal source)) =
      newNormalizable.toRules.normal (extension.embedding source) :=
  extension.rulesExtension.renormalized source

end HistoricalSystemExtension

end ConstitutiveGrouping
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Normalizable
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Normalizable.toRules
#print axioms ConstitutiveSearch.ConstitutiveGrouping.Normalizable.normalize
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ReductionImageAgreement
#print axioms ConstitutiveSearch.ConstitutiveGrouping.HistoricalSystemExtension
#print axioms ConstitutiveSearch.ConstitutiveGrouping.HistoricalSystemExtension.rulesExtension
#print axioms ConstitutiveSearch.ConstitutiveGrouping.HistoricalSystemExtension.renormalized
/- AXIOM_AUDIT_END -/
