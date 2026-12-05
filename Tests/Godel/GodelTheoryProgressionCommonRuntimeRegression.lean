import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgressionCommonRuntime

/-!
# Regression client for the common runtime along the Goedel progression

The enrichment must erase to the original dependent trace, retain the
separator constructed from the terminal stage's common grouping, and expose
the exact-memory obligation for that stage's own contract.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity.Tests.Godel
namespace GodelTheoryProgressionCommonRuntimeRegression

open StrongPerimetralTurning
open ConstitutiveCircularity.Instances.Godel
open ConstitutiveCircularity.Instances.Godel.HeytingArithmetic
open ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping
open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage

theorem enrichment_erases_to_executed_trace
    (source : SoundGodelTheoryStage) (depth : Nat) :
    (executedCommonRuntimeTrace source depth).2.erase =
      (executedTrace source depth).2 :=
  ExecutedCommonRuntimeTrace.erase_ofExecuted _

theorem terminal_master_grouping_is_canonical
    (source : SoundGodelTheoryStage) (depth : Nat) :
    (executedCommonRuntimeTrace source depth).2.terminalPackage.masterGrouping =
      godelOperationalGroupingWithoutRead
        (executedCommonRuntimeTrace source depth).1.execution :=
  (executedCommonRuntimeTrace source depth).2.terminalPackage.masterGroupingExact

/-- The terminal package is the runtime-indexed closure master of the exact
execution retained by the terminal stage. -/
theorem terminal_runtime_closure_is_canonical
    (source : SoundGodelTheoryStage) (depth : Nat) :
    (executedCommonRuntimeTrace source depth).2.terminalPackage.closure =
      storedClosureGrouping
        (executedCommonRuntimeTrace source depth).1.execution :=
  (executedCommonRuntimeTrace source depth).2.terminalPackage.closureExact

theorem terminal_common_grouping_is_derived
    (source : SoundGodelTheoryStage) (depth : Nat) :
    (executedCommonRuntimeTrace source depth).2.terminalPackage.grouping =
      executedGrouping
        (executedCommonRuntimeTrace source depth).1.execution :=
  (executedCommonRuntimeTrace source depth).2.terminalPackage.groupingExact

theorem terminal_separator_is_immediate
    (source : SoundGodelTheoryStage) (depth : Nat) :
    ((executedCommonRuntimeTrace source depth).2.terminalPackage.separator).requests = [] := by
  rw [(executedCommonRuntimeTrace source depth).2.terminalPackage.separatorExact]
  exact terminalSeparator_requests _

theorem terminal_stage_obligation_is_retained
    (source : SoundGodelTheoryStage) (depth : Nat)
    {Memory : Type}
    (realization : ExactRealization
      (godelClosureContract
        (executedCommonRuntimeTrace source depth).1.execution) Memory) :
    realization.project
        (ProducedContractSemantics.occurrenceTerminal
          (contractSemantics
            (executedCommonRuntimeTrace source depth).1.execution)
          (executedGrouping
            (executedCommonRuntimeTrace source depth).1.execution).left) ≠
      realization.project
        (ProducedContractSemantics.occurrenceTerminal
          (contractSemantics
            (executedCommonRuntimeTrace source depth).1.execution)
          (executedGrouping
            (executedCommonRuntimeTrace source depth).1.execution).right) :=
  executedCommonRuntimeTrace_separatesTerminalStage source depth realization

end GodelTheoryProgressionCommonRuntimeRegression
end ConstitutiveCircularity.Tests.Godel

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionCommonRuntimeRegression.enrichment_erases_to_executed_trace
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionCommonRuntimeRegression.terminal_master_grouping_is_canonical
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionCommonRuntimeRegression.terminal_runtime_closure_is_canonical
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionCommonRuntimeRegression.terminal_common_grouping_is_derived
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionCommonRuntimeRegression.terminal_separator_is_immediate
#print axioms ConstitutiveCircularity.Tests.Godel.GodelTheoryProgressionCommonRuntimeRegression.terminal_stage_obligation_is_retained
/- AXIOM_AUDIT_END -/
