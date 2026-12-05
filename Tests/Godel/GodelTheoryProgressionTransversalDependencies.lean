import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgressionTransversal
import Lean

/-!
Dependency audit for the static and dynamically executed transversal results.
It checks direct proof bodies so that a later refactor cannot replace retained
packages or executed `next` steps by an independent reconstruction while
preserving only the final theorem types.
-/

set_option maxHeartbeats 0

open Lean

run_cmd do
  let env ← getEnv
  let used := fun (roots : List Expr) => Id.run do
    let mut pending := roots
    let mut visited : ExprSet := {}
    let mut names : NameSet := {}
    while !pending.isEmpty do
      let expression := pending.head!
      pending := pending.tail!
      if visited.contains expression then continue
      visited := visited.insert expression
      match expression with
      | .const name _ => names := names.insert name
      | .app function argument => pending := function :: argument :: pending
      | .lam _ domain body _ | .forallE _ domain body _ =>
          pending := domain :: body :: pending
      | .letE _ type value body _ =>
          pending := type :: value :: body :: pending
      | .mdata _ body => pending := body :: pending
      | .proj recordName index body =>
          names := names.insert recordName
          if let some projection :=
              (getStructureInfo? env recordName).bind
                (fun info => info.getProjFn? index) then
            names := names.insert projection
          pending := body :: pending
      | _ => pure ()
    return names

  let directBody := fun name => do
    let some info := env.find? name
      | throwError "Missing inspected body {name}"
    pure (used (info.value? (allowOpaque := true)).toList)

  let staticRead ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelTerminalProgressionRead_injective
  unless staticRead.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelTerminalProgressionSource.package do
    throwError "Static pole separation does not consume the stored package projection"
  if staticRead.contains
      `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage then
    throwError "Static pole separation reconstructs the canonical package"

  let retainedPackages ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.retainedPackages
  let retainedPackagesStep ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.retainedPackages._f
  unless retainedPackagesStep.contains `HAppend.hAppend &&
      retainedPackagesStep.contains `List.instAppend do
    throwError "Retained-package enumeration does not extend the stored prefix"
  if retainedPackages.contains
      `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage ||
      retainedPackagesStep.contains
      `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage then
    throwError "Retained-package enumeration reruns the package producer"

  let retainedLength ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.retainedPackages_length
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.retainedPackages,
      `ConstitutiveSearch.Constructive.list_length_append] do
    unless retainedLength.contains required do
      throwError "Retained-package length proof does not directly consume {required}"

  let dynamicNext ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalProgressionNode.next
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progression,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progressionTarget,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.succ,
      `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage] do
    unless dynamicNext.contains required do
      throwError "Dynamic node transition does not directly consume {required}"
  for forbidden in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.advance,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace] do
    if dynamicNext.contains forbidden then
      throwError "Dynamic node transition reconstructs through {forbidden}"

  let dynamicIteration ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalAfter
  let dynamicIterationStep ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalAfter._f
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionContract,
      `ConstitutiveSearch.ContinuationSignatures.FutureContract.next] do
    unless dynamicIterationStep.contains required do
      throwError "Dynamic family does not directly consume {required}"
  if dynamicIterationStep.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.advance then
    throwError "Dynamic family reconstructs positions through advance"

  let memoryCommutation ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminal_project_after_eq_reducedAfter
  let memoryCommutationStep ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminal_project_after_eq_reducedAfter._f
  for required in [
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.next_exact,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalReducedAfter] do
    unless memoryCommutation.contains required ||
        memoryCommutationStep.contains required do
      throwError "Dynamic memory commutation does not directly consume {required}"

  let dynamicInjection ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionExactMemory_injective
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminal_project_after_eq_reducedAfter,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionRead_injective,
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.read_exact] do
    unless dynamicInjection.contains required do
      throwError "Dynamic memory injection does not directly consume {required}"

  let dynamicReadInjection ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionRead_injective
  unless dynamicReadInjection.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.terminalPackage do
    throwError "Dynamic pole separation does not consume the stored terminal package"

  let identityMutation ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalIdentityNext_not_injective
  unless identityMutation.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalIdentityNext_zero_eq_one do
    throwError "Identity-next rejection does not consume the computed collision"

  logInfo m!"GODEL_TRANSVERSAL_DEPENDENCIES_OK static={staticRead.size} retained={retainedPackages.size + retainedPackagesStep.size} retainedLength={retainedLength.size} next={dynamicNext.size} iteration={dynamicIteration.size + dynamicIterationStep.size} commutation={memoryCommutation.size + memoryCommutationStep.size} readInjection={dynamicReadInjection.size} memoryInjection={dynamicInjection.size} mutation={identityMutation.size}"

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalProgressionExactMemory_injective
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.GodelExecutedTerminalTrace.retainedPackages_length
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.godelExecutedTerminalIdentityNext_not_injective
/- AXIOM_AUDIT_END -/
