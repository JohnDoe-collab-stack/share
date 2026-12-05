import ConstitutiveCircularity.TheoryBridge.DerivationHistory
import ConstitutiveCircularity.Runtime.GeneratedHistory

/-!
# Canonical runtime of a derivation history

The bridge specializes the existing generated-history runtime.  The runtime
state stores the exact postfix history produced by `derivationHistory`; no
second authority, dynamics, occurrence family, or derivation is introduced.
-/

open StrongPerimetralTurning
open ConstitutiveSearch
open ConstitutiveSearch.GeneratedHistoryRuntime

def derivationRuntimeParameters (presentation : ContextualPresentation) :
    GeneratedHistoryRuntime.Parameters where
  State := List presentation.ruleSystem.CheckedDerivation
  Step := DerivationHistoryStep presentation
  origin := []

def DerivationHistory.runtime
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation) :
    GeneratedHistoryRuntime.RuntimeState
      (derivationRuntimeParameters presentation) :=
  GeneratedHistoryRuntime.RuntimeState.ofHistory history.history

theorem DerivationHistory.runtimeHistoryExact
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation) :
    history.runtime.history = history.history :=
  rfl

theorem DerivationHistory.runtimeEndpointExact
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation) :
    history.runtime.endpoint = history.nodes :=
  rfl

def DerivationHistory.runtimeAuthority
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (_history : DerivationHistory presentation rootDerivation) :=
  GeneratedHistoryRuntime.authority (derivationRuntimeParameters presentation)

def DerivationHistory.runtimeOccurrence
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (node : history.DerivationNode) :
    (history.runtimeAuthority).Occurrence history.runtime :=
  history.nodeOccurrence node

theorem DerivationHistory.runtimeOccurrenceExact
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (node : history.DerivationNode) :
    history.runtimeOccurrence node = history.nodeOccurrence node :=
  rfl

def derivationRuntime
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    (rootDerivation : presentation.Derivation rootJudgment) :
    GeneratedHistoryRuntime.RuntimeState
      (derivationRuntimeParameters presentation) :=
  (derivationHistory rootDerivation).runtime

/- AXIOM_AUDIT_BEGIN -/
#print axioms derivationRuntimeParameters
#print axioms DerivationHistory.runtime
#print axioms DerivationHistory.runtimeHistoryExact
#print axioms DerivationHistory.runtimeEndpointExact
#print axioms DerivationHistory.runtimeAuthority
#print axioms DerivationHistory.runtimeOccurrence
#print axioms DerivationHistory.runtimeOccurrenceExact
#print axioms derivationRuntime
/- AXIOM_AUDIT_END -/
