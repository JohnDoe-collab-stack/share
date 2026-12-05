import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgression
import ConstitutiveCircularity.Instances.Godel.PerimetralRuntimeGroupingInstance

/-!
# Common runtime retained along the finite Goedel progression

This additive layer enriches the already executed finite trace.  At every
retained stage it stores one exact closure package containing the Strong
runtime, the paired transitions, and the master operational grouping produced
from the two closure runs.  The common grouping and its separator are derived
from that package.  Erasing the enrichment returns the original executed trace
exactly.

No runtime is transported between two successive contracts: each package is
indexed by the execution retained by its own stage.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveCircularity.Instances.Godel
namespace HeytingArithmetic
namespace SoundGodelTheoryStage

open StrongPerimetralTurning
open ConstitutiveCircularity.Instances.Godel.GodelPerimetralRuntimeGrouping
open ConstitutiveSearch
open ConstitutiveSearch.ContinuationSignatures

/-- The common runtime and the single master closure grouping retained for one
exact stage.  The operational grouping and the separator are derived from
`closure`; they are not independently selected fields. -/
structure CommonRuntimeStagePackage (stage : SoundGodelTheoryStage) where
  closure : StoredClosureGrouping stage.execution
  closureExact : closure = storedClosureGrouping stage.execution

/-- Construct the package only from the execution already stored by the
stage. -/
def commonRuntimePackage (stage : SoundGodelTheoryStage) :
    CommonRuntimeStagePackage stage where
  closure := storedClosureGrouping stage.execution
  closureExact := rfl

def CommonRuntimeStagePackage.runtime
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    PerimetralRuntime.RuntimeState
      (godelPerimetralPresentation stage.execution) :=
  package.closure.runtime

theorem CommonRuntimeStagePackage.runtimeExact
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    package.runtime = initialRuntime stage.execution :=
  package.closure.runtimeExact

def CommonRuntimeStagePackage.masterGrouping
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    GodelOperationalGroupingWithoutRead stage.execution :=
  package.closure.grouping

theorem CommonRuntimeStagePackage.masterGroupingExact
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    package.masterGrouping = godelOperationalGroupingWithoutRead stage.execution :=
  package.closure.groupingExact

/-- The grouping is computed from the unique stored closure package. -/
def CommonRuntimeStagePackage.storedGrouping
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    PerimetralGrouping.ExecutedOperationalGrouping
      (imageOfStored stage.execution package.closure) :=
  executedGroupingOfStored stage.execution package.closure

/-- Canonical public view obtained by transporting the stored grouping along
the package's exactness witness. -/
def CommonRuntimeStagePackage.products
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    CanonicalClosureProducts stage.execution :=
  canonicalClosureProducts stage.execution package.masterGrouping
    package.masterGroupingExact

def CommonRuntimeStagePackage.grouping
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    PerimetralGrouping.ExecutedOperationalGrouping
      (image stage.execution) :=
  package.products.grouping

theorem CommonRuntimeStagePackage.groupingExact
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    package.grouping = executedGrouping stage.execution := by
  exact package.products.groupingExact

/-- The separator is reconstructed from the receipts of that same stored
closure package. -/
def CommonRuntimeStagePackage.storedSeparator
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    FutureSeparator (godelClosureContract stage.execution)
      ((contractSemanticsOfStored stage.execution package.closure).occurrenceTerminal
        package.storedGrouping.left)
      ((contractSemanticsOfStored stage.execution package.closure).occurrenceTerminal
        package.storedGrouping.right) :=
  terminalSeparatorOfStored stage.execution package.closure

/-- Canonical public separator derived from the same stored closure package. -/
def CommonRuntimeStagePackage.separator
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    FutureSeparator (godelClosureContract stage.execution)
      ((contractSemantics stage.execution).occurrenceTerminal
        (executedGrouping stage.execution).left)
      ((contractSemantics stage.execution).occurrenceTerminal
        (executedGrouping stage.execution).right) :=
  package.products.separator

theorem CommonRuntimeStagePackage.separatorExact
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage) :
    package.separator = terminalSeparator stage.execution :=
  package.products.separatorExact

/-- The stored closure itself yields the terminal obligation, before any
rewrite to the canonical public presentation. -/
theorem CommonRuntimeStagePackage.separatesStoredTerminals
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage)
    {Memory : Type}
    (realization : ExactRealization
      (godelClosureContract stage.execution) Memory) :
    realization.project
        ((contractSemanticsOfStored stage.execution package.closure).occurrenceTerminal
          package.storedGrouping.left) ≠
      realization.project
        ((contractSemanticsOfStored stage.execution package.closure).occurrenceTerminal
          package.storedGrouping.right) :=
  everyExactRealizationSeparatesRuntimeTerminals
    stage.execution package.closure realization

/-- The package's canonical common product yields the public terminal
obligation through the separator produced by the common grouping route. -/
theorem CommonRuntimeStagePackage.separatesProducedTerminals
    {stage : SoundGodelTheoryStage}
    (package : CommonRuntimeStagePackage stage)
    {Memory : Type}
    (realization : ExactRealization
      (godelClosureContract stage.execution) Memory) :
    realization.project
        ((contractSemantics stage.execution).occurrenceTerminal
          (executedGrouping stage.execution).left) ≠
      realization.project
        ((contractSemantics stage.execution).occurrenceTerminal
          (executedGrouping stage.execution).right) :=
  realization.distinct_memory_of_separator package.products.separator

/-- A finite trace enriched with one package for every stage it actually
retains.  The successor package is indexed by `progressionTarget step`; it
cannot be replaced by a package for an independently reconstructed stage. -/
inductive ExecutedCommonRuntimeTrace
    (source : SoundGodelTheoryStage) :
    Nat → SoundGodelTheoryStage → Type 2
  | zero : CommonRuntimeStagePackage source →
      ExecutedCommonRuntimeTrace source 0 source
  | succ {depth : Nat} {current : SoundGodelTheoryStage} :
      ExecutedCommonRuntimeTrace source depth current →
      (step : ExecutedGodelTheoryProgression current.sound) →
      CommonRuntimeStagePackage (progressionTarget step) →
      ExecutedCommonRuntimeTrace source (Nat.succ depth)
        (progressionTarget step)

namespace ExecutedCommonRuntimeTrace

/-- Erase only the additive packages and recover the original executed trace. -/
def erase
    {source target : SoundGodelTheoryStage} {depth : Nat} :
    ExecutedCommonRuntimeTrace source depth target →
      ExecutedGodelTheoryTrace source depth target
  | .zero _ => .zero
  | .succ previous step _ => .succ previous.erase step

/-- Enrich an existing trace without replaying any progression step. -/
def ofExecuted
    {source target : SoundGodelTheoryStage} {depth : Nat} :
    ExecutedGodelTheoryTrace source depth target →
      ExecutedCommonRuntimeTrace source depth target
  | .zero => .zero (commonRuntimePackage source)
  | .succ previous step =>
      .succ (ofExecuted previous) step
        (commonRuntimePackage (progressionTarget step))

@[simp] theorem erase_ofExecuted
    {source target : SoundGodelTheoryStage} {depth : Nat}
    (trace : ExecutedGodelTheoryTrace source depth target) :
    (ofExecuted trace).erase = trace := by
  induction trace with
  | zero => rfl
  | succ previous step inductionHypothesis =>
      change ExecutedGodelTheoryTrace.succ (erase (ofExecuted previous)) step =
        ExecutedGodelTheoryTrace.succ previous step
      rw [inductionHypothesis]

/-- The package of the exact terminal stage retained by the enriched trace. -/
def terminalPackage
    {source target : SoundGodelTheoryStage} {depth : Nat} :
    ExecutedCommonRuntimeTrace source depth target →
      CommonRuntimeStagePackage target
  | .zero package => package
  | .succ _ _ package => package

end ExecutedCommonRuntimeTrace

/-- Execute the existing finite trace once, then enrich that same dependent
trace with its stage-indexed common-runtime packages. -/
def executedCommonRuntimeTrace
    (source : SoundGodelTheoryStage) (depth : Nat) :
    Sigma fun target : SoundGodelTheoryStage =>
      ExecutedCommonRuntimeTrace source depth target :=
  let executed := executedTrace source depth
  ⟨executed.1, ExecutedCommonRuntimeTrace.ofExecuted executed.2⟩

/-- The enriched trace has exactly the endpoint of the original executed
trace. -/
@[simp] theorem executedCommonRuntimeTrace_target
    (source : SoundGodelTheoryStage) (depth : Nat) :
    (executedCommonRuntimeTrace source depth).1 =
      (executedTrace source depth).1 :=
  rfl

/-- At every finite endpoint, the package retained by the enriched trace
derives the exact-memory obligation for that endpoint's own contract. -/
theorem executedCommonRuntimeTrace_separatesTerminalStage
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
  CommonRuntimeStagePackage.separatesProducedTerminals
    (executedCommonRuntimeTrace source depth).2.terminalPackage realization

end SoundGodelTheoryStage
end HeytingArithmetic
end ConstitutiveCircularity.Instances.Godel
/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.commonRuntimePackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.runtime
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.runtimeExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.masterGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.masterGroupingExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.storedGrouping
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.products
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.grouping
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.groupingExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.storedSeparator
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.separator
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.separatorExact
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.separatesStoredTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.CommonRuntimeStagePackage.separatesProducedTerminals
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedCommonRuntimeTrace
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedCommonRuntimeTrace.erase
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedCommonRuntimeTrace.ofExecuted
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedCommonRuntimeTrace.erase_ofExecuted
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedCommonRuntimeTrace.terminalPackage
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedCommonRuntimeTrace
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedCommonRuntimeTrace_target
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedCommonRuntimeTrace_separatesTerminalStage
/- AXIOM_AUDIT_END -/
