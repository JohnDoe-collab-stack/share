import ConstitutiveCircularity.Instances.Godel.PerimetralRuntimeGroupingInstance

/-!
# Regression client for the Godel common runtime and grouping

The client protects the exact stored-terminal route: the common image must
project the canonical grouping terminals, their projections must converge,
the reconstructed separator must use the empty request, and the resulting
obligation must be the canonical public terminal separation.
-/

namespace ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression

open ConstitutiveSearch.ContinuationSignatures
open ConstitutiveCircularity.Instances.Godel
open ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping

universe uA uB uC uP uV

variable {coding : GodelDiagonalSyntax.{uC,uA,uB,uP,uV}}
  {unprovabilityFormula : coding.UnaryFormula}
  {interpretation : GodelProvabilityInterpretation coding unprovabilityFormula}
  (execution : ExecutedGodelProduction coding unprovabilityFormula interpretation)

def initial_runtime_retains_deployment_prefix :
    ConstitutiveSearch.PerimetralRuntime.FromDeployment
      (Presentation execution) (initialRuntime execution) :=
  initialRuntimeFromDeployment execution

def stored_runtime_retains_deployment_prefix :
    ConstitutiveSearch.PerimetralRuntime.FromDeployment
      (Presentation execution) (storedClosureGrouping execution).runtime :=
  (storedClosureGrouping execution).runtimeFromDeployment

theorem stored_deployed_runtime_is_initial :
    (storedClosureGrouping execution).runtime =
      initialRuntime execution :=
  (storedClosureGrouping execution).runtimeExact

theorem stored_left_runtime_package_is_master :
    (storedClosureGrouping execution).leftClosed.runtime =
      (storedClosureGrouping execution).runtime :=
  (storedClosureGrouping execution).leftRuntimeExact

theorem common_reduced_terminals_converge :
    reducedTerminal execution .left = reducedTerminal execution .right :=
  reducedTerminalsConverge execution

theorem common_instance_runtime_is_initial :
    (groupingInstance execution).runtime = runtimeInstance execution :=
  rfl

theorem common_instance_drives_stored_grouping :
    (groupingInstance execution).executedGrouping =
      executedGroupingFrom execution
        (storedClosureGrouping execution).grouping :=
  groupingInstance_executed_exact execution

theorem public_grouping_is_common_instance :
    executedGrouping execution =
      (groupingInstance execution).executedGrouping :=
  rfl

def publicDisagreementUsesCommonGrouping :
    ProducedGroupingOutcomeDisagreement (contractSemantics execution)
      (groupingInstance execution).executedGrouping :=
  outcomeDisagreement execution

def publicSeparatorUsesCommonGrouping :
    FutureSeparator (godelClosureContract execution)
      ((contractSemantics execution).occurrenceTerminal
        (groupingInstance execution).executedGrouping.left)
      ((contractSemantics execution).occurrenceTerminal
        (groupingInstance execution).executedGrouping.right) :=
  terminalSeparator execution

theorem canonical_products_use_common_grouping :
    (canonicalClosureProducts execution
      (godelOperationalGroupingWithoutRead execution) rfl).grouping =
        executedGrouping execution :=
  rfl

theorem canonical_products_use_common_separator :
    (canonicalClosureProducts execution
      (godelOperationalGroupingWithoutRead execution) rfl).separator =
        terminalSeparator execution :=
  rfl

theorem stored_left_continuation_is_executed :
    (storedClosureGrouping execution).leftContinued =
      PairedState.continue execution (initialPaired execution .left) rfl :=
  (storedClosureGrouping execution).leftContinuedExact

theorem stored_left_close_reaches_master_terminal :
    (storedClosureGrouping execution).leftClosed.source =
      (storedClosureGrouping execution).grouping.leftTerminal :=
  (storedClosureGrouping execution).leftTerminalExact

theorem stored_right_close_reaches_master_terminal :
    (storedClosureGrouping execution).rightClosed.source =
      (storedClosureGrouping execution).grouping.rightTerminal :=
  (storedClosureGrouping execution).rightTerminalExact

theorem supplied_grouping_controls_left_terminal
    (grouping : GodelOperationalGroupingWithoutRead execution) :
    (contractSemanticsFrom execution grouping).occurrenceTerminal
        (executedGroupingFrom execution grouping).left =
      grouping.leftTerminal :=
  leftTerminalFrom_exact execution grouping

theorem common_left_terminal_is_canonical :
    (contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).left =
      (godelOperationalGroupingWithoutRead execution).leftTerminal :=
  leftTerminal_exact execution

theorem common_right_terminal_is_canonical :
    (contractSemantics execution).occurrenceTerminal
        (executedGrouping execution).right =
      (godelOperationalGroupingWithoutRead execution).rightTerminal :=
  rightTerminal_exact execution

theorem common_separator_is_immediate :
    (terminalSeparator execution).requests = [] :=
  terminalSeparator_requests execution

theorem common_route_separates_canonical_terminals
    {Memory : Type (max uA uC uP uV)}
    (realization : ExactRealization (godelClosureContract execution) Memory) :
    realization.project
        (godelOperationalGroupingWithoutRead execution).leftTerminal ≠
      realization.project
        (godelOperationalGroupingWithoutRead execution).rightTerminal :=
  everyExactRealizationSeparatesCanonicalTerminals execution realization

end ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.common_reduced_terminals_converge
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.common_instance_runtime_is_initial
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.common_instance_drives_stored_grouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.public_grouping_is_common_instance
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.publicDisagreementUsesCommonGrouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.publicSeparatorUsesCommonGrouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.canonical_products_use_common_grouping
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.canonical_products_use_common_separator
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.initial_runtime_retains_deployment_prefix
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.stored_runtime_retains_deployment_prefix
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.stored_deployed_runtime_is_initial
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.stored_left_runtime_package_is_master
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.stored_left_continuation_is_executed
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.stored_left_close_reaches_master_terminal
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.stored_right_close_reaches_master_terminal
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.supplied_grouping_controls_left_terminal
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.common_left_terminal_is_canonical
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.common_right_terminal_is_canonical
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.common_separator_is_immediate
#print axioms ConstitutiveCircularity.Tests.Godel.GodelPerimetralRuntimeGroupingRegression.common_route_separates_canonical_terminals
/- AXIOM_AUDIT_END -/
