import ConstitutiveCircularity.Runtime.ProducedFormation
import ConstitutiveCircularity.Grouping.HistoricalProfiles

/-!
# Parent scope of one produced formation

The scope is projected from the exact head and runtime already stored by
`ProducedFormation`.  It does not reconstruct the executed occurrence, the
singleton relational history, or its generated-history conversion.
-/

namespace ConstitutiveSearch
namespace ConstitutiveGrouping
namespace ProducedFormationScope

open GeneratedHistoryRuntime

universe uState uRequest uRun

/-- The unique unit scope whose parent is the head occurrence of the exact
singleton formation already carried by `formation`. -/
def parentScope
    {State : Type uState} {Request : Type uRequest}
    {Run : State → Request → State → Type uRun}
    {source : State}
    (formation : ProducedFormation Run source) :
    ParentScope formation.runtimeState.runtime where
  Slot := Unit
  parent := fun _ =>
    Relational.relationalHeadOccurrence formation.head
      (.nil formation.head.target)

end ProducedFormationScope
end ConstitutiveGrouping
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveGrouping.ProducedFormationScope.parentScope
/- AXIOM_AUDIT_END -/
