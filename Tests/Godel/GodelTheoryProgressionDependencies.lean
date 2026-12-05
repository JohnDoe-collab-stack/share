import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgression
import Lean

/-!
Audit the types and bodies of the theory-progression layer. Each selected
root is traversed transitively through every reached declaration introduced by
the three new production modules. Pre-existing declarations are recorded as
explicit audited boundaries instead of recursively reopening the whole
arithmetic library. The complete history-indexed Gödel-system value is also a
closed received interface when it occurs as an index of an execution type; its
own fields are audited separately in `HistoryGodel.lean`.

Positive constructors, proof transport, diagonal rejections, and
representation-level wrappers are checked separately. This prevents a
negative certificate from silently replacing a required positive construction
while retaining the already audited generic Gödel runtime as a named boundary.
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

  let dependencyCache ← IO.mkRef ({} : NameMap NameSet)
  let dependencies : Name → Elab.Command.CommandElabM NameSet := fun name => do
    if let some cached := (← dependencyCache.get).find? name then
      return cached
    let some info := env.find? name
      | throwError "Missing inspected constant {name}"
    let mut names := used (info.type :: (info.value? (allowOpaque := true)).toList)
    let metadata := match info with
      | .inductInfo value => value.ctors
      | .recInfo value => value.all
      | _ => []
    for dependency in metadata do names := names.insert dependency
    dependencyCache.modify fun cache => cache.insert name names
    return names

  let directBody := fun name => do
    let some info := env.find? name
      | throwError "Missing inspected body {name}"
    pure (used (info.value? (allowOpaque := true)).toList)
  let auditedModules := ({} : NameSet)
    |>.insert `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.TheoryHistorySoundness
    |>.insert `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HistoryGodel
    |>.insert `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.GodelTheoryProgression
  let closedInterfaces := ({} : NameSet)
    |>.insert `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundHistoryEffectiveGodelSystem
  let moduleOf? := fun name =>
    (env.getModuleIdxFor? name).map fun index =>
      env.header.moduleNames[index.toNat]!
  let closureThroughNewModules := fun roots => do
    let mut pending : List Name := roots
    let mut visited : NameSet := {}
    let mut boundaries : NameSet := {}
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      if visited.contains name then continue
      visited := visited.insert name
      if closedInterfaces.contains name then
        boundaries := boundaries.insert name
      else
        match moduleOf? name with
        | some moduleName =>
            if auditedModules.contains moduleName then
              pending := (← dependencies name).toList ++ pending
            else
              boundaries := boundaries.insert name
        | none => boundaries := boundaries.insert name
    pure (visited, boundaries)

  let bodyClosureThroughNewModules := fun roots => do
    let mut pending : List Name := roots
    let mut visited : NameSet := {}
    let mut boundaries : NameSet := {}
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      if visited.contains name then continue
      visited := visited.insert name
      if closedInterfaces.contains name then
        boundaries := boundaries.insert name
      else
        match moduleOf? name with
        | some moduleName =>
            if auditedModules.contains moduleName then
              pending := (← directBody name).toList ++ pending
            else
              boundaries := boundaries.insert name
        | none => boundaries := boundaries.insert name
    pure (visited, boundaries)

  let successorDirect ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundGodelSuccessor
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundTheoryHistory.extend,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelProduction.witness,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness] do
    unless successorDirect.contains required do
      throwError "Successor soundness does not directly consume {required}"
  if successorDirect.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundHistoryGodelExecution then
    throwError "Successor soundness reconstructs the source execution"

  let newestProof ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyGodelSentenceProofAtSuccessor
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.newestHistoryCheckedProof,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelProduction.witness,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.production,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelSentenceProduction.sentence] do
    unless newestProof.contains required do
      throwError "Successor sentence proof does not directly consume {required}"
  if newestProof.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundHistoryGodelExecution then
    throwError "Successor sentence proof reconstructs the source execution"
  let newestImplementation ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.newestHistoryCheckedProof
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyCheckedProofOfDerivation,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HistoryAxiom.added,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.TheoryHistory.Contains.newest] do
    unless newestImplementation.contains required do
      throwError "Newest checked proof does not directly consume {required}"

  let positiveRoots := [
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundGodelSuccessor,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyGodelSentenceProofAtSuccessor,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyCheckedProofPreserved,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.preserveOldProof,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.preserveProof,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.preserveProof]
  let forbiddenPositive := [
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.rejectProducedCompleteness,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyRepresentsUnprovabilityForward,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyRepresentsUnprovabilityBackward,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceUnprovable,
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetUnprovable,
    `Empty.elim,
    `False.elim]
  for root in positiveRoots do
    let rootBody ← directBody root
    let (visited, boundaries) ← closureThroughNewModules [root]
    let (bodyVisited, bodyBoundaries) ← bodyClosureThroughNewModules [root]
    for forbidden in forbiddenPositive do
      if rootBody.contains forbidden then
        throwError "Positive producer {root} directly consumes {forbidden}"
      if bodyVisited.contains forbidden then
        throwError "Positive producer body {root} transitively depends on {forbidden}"
      if visited.contains forbidden then
        throwError "Positive producer type or body {root} depends on {forbidden}"
    logInfo m!"GODEL_THEORY_PROGRESSION_POSITIVE_CLOSURE_OK {root} typeAndBody={visited.size} body={bodyVisited.size} boundaries={boundaries.size + bodyBoundaries.size}"

  let some progressionInfo := getStructureInfo? env
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression
    | throwError "Missing executed progression schema"
  unless progressionInfo.fieldNames.toList.map Name.getString! == [
      "sourceExecution", "sourceExecutionExact", "targetSound",
      "targetSoundExact", "oldSentenceProofAtTarget",
      "oldSentenceProofAtTargetExact", "targetExecution",
      "targetExecutionExact"] do
    throwError "Executed progression no longer stores the exact provenance fields"

  let executedStepFrom ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.executeGodelTheoryProgressionFrom
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundGodelSuccessor,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyGodelSentenceProofAtSuccessor,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.mk] do
    unless executedStepFrom.contains required do
      throwError "Retained-execution progression does not directly consume {required}"

  let executedStep ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.executeGodelTheoryProgression
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.executeGodelTheoryProgressionFrom,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundHistoryGodelExecution] do
    unless executedStep.contains required do
      throwError "Canonical first progression does not directly consume {required}"

  let some stageInfo := getStructureInfo? env
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage
    | throwError "Missing sound Godel stage schema"
  unless stageInfo.fieldNames.toList.map Name.getString! == [
      "history", "sound", "execution", "executionExact"] do
    throwError "Sound Godel stage no longer retains its master execution"

  let stageProgression ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progression
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.executeGodelTheoryProgressionFrom,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.execution,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executionExact] do
    unless stageProgression.contains required do
      throwError "Stage progression does not directly consume retained field {required}"
  if stageProgression.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.soundHistoryGodelExecution then
    throwError "Stage progression reconstructs its retained source execution"

  let targetStage ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progressionTarget
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.mk,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetSound,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExecution] do
    unless targetStage.contains required do
      throwError "Target stage does not directly retain {required}"

  let proofPreservation ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.preserveOldProof
  unless proofPreservation.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyCheckedProofPreserved do
    throwError "Forward proof preservation does not call historyCheckedProofPreserved"
  let preservationClosure ← closureThroughNewModules
    [`ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyCheckedProofPreserved]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyDerivationOfCheckedProof,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyDerivationPreserve,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyCheckedProofOfDerivation] do
    unless preservationClosure.1.contains required do
      throwError "Checked proof preservation does not transitively consume {required}"

  let truthToTarget ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldTruthToTargetProof
  unless truthToTarget.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldSentenceProofAtTarget do
    throwError "Positive old-truth conversion does not reuse the produced target proof"
  for forbidden in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceUnprovable,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetUnprovable] do
    if truthToTarget.contains forbidden then
      throwError "Positive old-truth conversion depends on {forbidden}"

  let sentenceDifference ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.successiveGodelSentences_ne
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldSentenceProofAtTarget,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetUnprovable,
      `Eq.mp,
      `congrArg] do
    unless sentenceDifference.contains required do
      throwError "Successive-sentence distinction does not directly consume {required}"
  if sentenceDifference.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceUnprovable then
    throwError "Successive-sentence distinction consumes source nonprovability"

  let reverseRejection ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.rejectUniformReverseProofTransport
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceUnprovable,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.oldSentenceProofAtTarget] do
    unless reverseRejection.contains required do
      throwError "Reverse-proof rejection does not directly consume {required}"
  if reverseRejection.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetUnprovable then
    throwError "Reverse-proof rejection consumes target nonprovability"

  for ⟨label, root, executionProjection, genericRoot⟩ in [
      ("Source positive bridge",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceComputedGroupingToProducedCompleteness,
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceExecution,
        `ConstitutiveCircularity.Instances.Godel.godelComputedGroupingToProducedCompleteness),
      ("Target positive bridge",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetComputedGroupingToProducedCompleteness,
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExecution,
        `ConstitutiveCircularity.Instances.Godel.godelComputedGroupingToProducedCompleteness),
      ("Source rejection",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.rejectSourceComputedGrouping,
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceExecution,
        `ConstitutiveCircularity.Instances.Godel.rejectGodelComputedGroupingToEmpty),
      ("Target rejection",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.rejectTargetComputedGrouping,
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExecution,
        `ConstitutiveCircularity.Instances.Godel.rejectGodelComputedGroupingToEmpty)] do
    let inspected ← directBody root
    for required in [executionProjection, genericRoot] do
      unless inspected.contains required do
        throwError "{label} does not directly consume {required}"

  for ⟨label, root, required⟩ in [
      ("Source grouping",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceOperationalGroupingWithoutRead,
        `ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead),
      ("Source grouping-separator package",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceOperationalSeparationPackage,
        `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage),
      ("Source separator",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceTerminalSeparator,
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceOperationalSeparationPackage),
      ("Source universal separation",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.sourceExactRealizationSeparatesTerminals,
        `ConstitutiveCircularity.Instances.Godel.godelEveryExactRealizationSeparatesTerminals),
      ("Target grouping",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetOperationalGroupingWithoutRead,
        `ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead),
      ("Target grouping-separator package",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetOperationalSeparationPackage,
        `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage),
      ("Target separator",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetTerminalSeparator,
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetOperationalSeparationPackage),
      ("Target universal separation",
        `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.targetExactRealizationSeparatesTerminals,
        `ConstitutiveCircularity.Instances.Godel.godelEveryExactRealizationSeparatesTerminals)] do
    let runtimeDirect ← directBody root
    unless runtimeDirect.contains required do
      throwError "{label} does not directly reuse {required}"

  let traceProofTransport ← bodyClosureThroughNewModules
    [`ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.preserveProof]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.rec,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.ExecutedGodelTheoryProgression.preserveOldProof,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyCheckedProofPreserved] do
    unless traceProofTransport.1.contains required do
      throwError "Trace proof transport does not transitively consume {required}"
  if traceProofTransport.1.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.advance then
    throwError "Trace proof transport reconstructs its endpoint through advance"

  let finiteTransport ← directBody
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.preserveProof
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.preserveProof,
      `Eq.mp] do
    unless finiteTransport.contains required do
      throwError "Finite proof transport does not directly consume {required}"
  if finiteTransport.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.historyCheckedProofPreserved then
    throwError "Finite proof transport bypasses the retained trace"
  let finiteTransportClosure ← bodyClosureThroughNewModules
    [`ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.preserveProof]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace_target_eq_advance,
      `congrArg] do
    unless finiteTransportClosure.1.contains required do
      throwError "Finite proof transport does not transitively consume {required}"

  let traceClosure ← bodyClosureThroughNewModules
    [`ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.ExecutedGodelTheoryTrace.succ,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progression,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.progressionTarget,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.execution,
      `Sigma.fst,
      `Sigma.snd] do
    unless traceClosure.1.contains required do
      throwError "Finite executed trace does not transitively consume {required}"
  if traceClosure.1.contains
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.advance then
    throwError "Finite executed trace reconstructs its source through advance"

  let traceEndpointExact ← bodyClosureThroughNewModules
    [`ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace_target_eq_advance]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.executedTrace,
      `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.advance] do
    unless traceEndpointExact.1.contains required do
      throwError "Trace endpoint comparison does not consume {required}"

  logInfo m!"GODEL_THEORY_PROGRESSION_DEPENDENCIES_OK stepFromDirect={executedStepFrom.size} firstStepDirect={executedStep.size} stageStepDirect={stageProgression.size} preservationClosure={preservationClosure.1.size} distinctionDirect={sentenceDifference.size} reverseDirect={reverseRejection.size} traceClosure={traceClosure.1.size} traceProofClosure={traceProofTransport.1.size} finiteTransportDirect={finiteTransport.size} finiteTransportClosure={finiteTransportClosure.1.size}"

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.SoundGodelTheoryStage.preserveProof
/- AXIOM_AUDIT_END -/
