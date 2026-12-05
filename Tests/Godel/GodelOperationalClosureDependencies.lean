import ConstitutiveCircularity.Instances.Godel.OperationalClosure
import Lean

/-! Inspect every transitive constant type and value. Dependencies already
present in the received ExecutedGodelProduction interface are reported apart
from the positive runtime. Negative witness projections are never exempted. -/
set_option maxHeartbeats 0
open Lean
run_cmd do
  let env ← getEnv
  let rec used (expression : Expr) : List Name :=
    match expression with
    | .const name _ => [name]
    | .app function argument => used function ++ used argument
    | .lam _ domain body _ | .forallE _ domain body _ => used domain ++ used body
    | .letE _ type value body _ => used type ++ used value ++ used body
    | .mdata _ body => used body
    | .proj recordName index body =>
        recordName :: ((getStructureInfo? env recordName).bind (fun info => info.getProjFn? index)).toList ++ used body
    | _ => []
  let dependencies := fun (info : ConstantInfo) =>
    used info.type ++ (info.value? (allowOpaque := true) |>.map used |>.getD []) ++
      (match info with
      | .inductInfo value => value.ctors
      | .recInfo value => value.all
      | _ => [])
  let closure := fun roots => do
    let mut pending : List Name := roots
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      if visited.contains name then continue
      visited := visited.insert name
      let some info := env.find? name | throwError "Missing dependency {name}"
      pending := dependencies info ++ pending
    pure visited
  let interface ← closure [
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelProduction,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelProduction.mk,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelProduction.witness,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelProduction.history]
  let inherent := interface
  logInfo m!"GODEL_RUNTIME_INHERENT_INTERFACE constants={interface.size}; received ExecutedGodelProduction constructor and projections"
  let forbidden := [
    `ConstitutiveCircularity.Instances.Godel.godelCircularPresentation,
    `ConstitutiveCircularity.Instances.Godel.godelPerimetralPresentation,
    `ConstitutiveCircularity.Instances.Godel.godelPerimetralContinuation,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelTotalLoop,
    `StrongPerimetralTurning.ExplicitTotalization,
    `StrongPerimetralTurning.ImplicitTotalization,
    `StrongPerimetralTurning.ExplicitContractionKernel,
    `StrongPerimetralTurning.ImplicitContractionKernel,
    `StrongPerimetralTurning.ContractedClosureDifference,
    `StrongPerimetralTurning.CircularPresentation.TotalLoop,
    `StrongPerimetralTurning.CircularPresentation.rejectInitialContraction,
    `StrongPerimetralTurning.PositiveClosureObstruction.rejectsContraction,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable,
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.rejectProducedCompleteness,
    `ConstitutiveSearch.ContinuationSignatures.FutureEquivalent,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead.event_exact,
    `ConstitutiveSearch.ContinuationSignatures.ExactRealization.event_exact,
    `ConstitutiveSearch.ContinuationSignatures.ExactRealization.events_exact,
    `ConstitutiveSearch.ContinuationSignatures.ExactRealization.equal_memory_same_futures]
  let roots := [
    `ConstitutiveCircularity.Instances.Godel.GodelPositiveExecutionCore,
    `ConstitutiveCircularity.Instances.Godel.godelPositiveExecutionCore,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalH1,
    `ConstitutiveCircularity.Instances.Godel.godelOperationalH1,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalH1.occurrenceOrigin,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalH1.productionOrigin,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalH1.certificationOrigin,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalH1.continuationOrigin,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalH1.executedOriginOrder,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalHistory.extendOccurrenceTransport,
    `ConstitutiveCircularity.Instances.Godel.GodelInitializedAt,
    `ConstitutiveCircularity.Instances.Godel.GodelClosureContextAt,
    `ConstitutiveCircularity.Instances.Godel.godelReceivedClosureContext,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead,
    `ConstitutiveCircularity.Instances.Godel.godelOperationalRealizationWithoutRead,
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead,
    `ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead,
    `ConstitutiveCircularity.Instances.Godel.OperationalSameRegimeClosureAt,
    `ConstitutiveCircularity.Instances.Godel.godelOperationalClosureOfTerminalCollision,
    `ConstitutiveCircularity.Instances.Godel.godelExecutedGroupingToEndpointEquality,
    `ConstitutiveCircularity.Instances.Godel.godelExecutedOperationalGroupingToProducedCompleteness,
    `ConstitutiveCircularity.Instances.Godel.godelExecutedGroupingProjectedTerminalsEqual,
    `ConstitutiveCircularity.Instances.Godel.godelOperationalRunExact,
    `ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToEndpointEquality,
    `ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToProducedCompleteness,
    `ConstitutiveCircularity.Instances.Godel.godelTerminalReadExactToEndpointEquality]
  for root in roots do
    let visited ← closure [root]
    let mut accepted := true
    for name in visited.toList do
      if forbidden.any (fun bad => bad.isPrefixOf name) then
        accepted := false
        logError m!"Positive runtime {root} depends through type or value on forbidden {name}"
      let some info := env.find? name | throwError "Missing inspected constant {name}"
      if !inherent.contains name then
        let direct := dependencies info
        for elimination in [`Empty.elim, `False.elim] do
          if direct.contains elimination then
            accepted := false
            logError m!"Positive runtime {root} introduces {elimination} in {name}"
    let inheritedCount := visited.toList.filter inherent.contains |>.length
    if accepted then
      logInfo m!"GODEL_RUNTIME_DEPENDENCIES_OK {root} constants={visited.size} inherent={inheritedCount}"
  for root in [
      `ConstitutiveCircularity.Instances.Godel.godelExecutedGroupingToEndpointEquality,
      `ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToEndpointEquality,
      `ConstitutiveCircularity.Instances.Godel.godelOperationalClosureToProducedCompleteness] do
    let visited ← closure [root]
    for required in [
        `ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.leftRun,
        `ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.rightRun,
        `ConstitutiveSearch.ContinuationSignatures.ExecutedRun.terminal_eq_run,
        `ConstitutiveCircularity.Instances.Godel.godelExactRunExact,
        `ConstitutiveSearch.ContinuationSignatures.ExactRealization.next_exact,
        `ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping.terminalCollision,
        `ConstitutiveSearch.ContinuationSignatures.ExactRealization.read_exact,
        `ConstitutiveCircularity.Instances.Godel.pole_run,
        `ConstitutiveCircularity.Instances.Godel.read_run] do
      unless visited.contains required do
        throwError "Readout bridge {root} no longer consumes {required}"
  let directedBridge ← closure
    [`ConstitutiveCircularity.Instances.Godel.godelExecutedOperationalGroupingToProducedCompleteness]
  for required in [
      `ConstitutiveSearch.ContinuationSignatures.ExecutedOperationalGrouping.leftRun,
      `ConstitutiveSearch.ContinuationSignatures.ExecutedOperationalGrouping.rightRun,
      `ConstitutiveSearch.ContinuationSignatures.ExecutedRun.terminal_eq_run,
      `ConstitutiveSearch.ContinuationSignatures.ExecutedOperationalGrouping.projectedTerminalsEqual,
      `ConstitutiveSearch.ContinuationSignatures.DirectedTerminalReadoutPreservation.transport,
      `ConstitutiveSearch.ContinuationSignatures.ExecutedOperationalGrouping.directedReadout,
      `ConstitutiveCircularity.Instances.Godel.pole_run,
      `ConstitutiveCircularity.Instances.Godel.read_run] do
    unless directedBridge.contains required do
      throwError "Directed Gödel readout bridge no longer consumes {required}"
  for forbidden in [
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable,
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.read_exact,
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.event_exact,
      `StrongPerimetralTurning.TarskiDiagonalCertification] do
    if directedBridge.contains forbidden then
      throwError "Directed Gödel readout bridge depends on forbidden {forbidden}"
  let operational ← closure [`ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead,
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead,
      `ConstitutiveCircularity.Instances.Godel.godelOperationalRealizationWithoutRead,
      `ConstitutiveCircularity.Instances.Godel.godelReceivedClosureContext,
      `ConstitutiveCircularity.Instances.Godel.godelSearchCloseAction,
      `ConstitutiveCircularity.Instances.Godel.godelAuthorizeCloseAction,
      `ConstitutiveCircularity.Instances.Godel.godelDecomposeCloseAction,
      `ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.leftRun,
      `ConstitutiveCircularity.Instances.Godel.GodelExecutedCloseAction.rightRun] do
    unless operational.contains required do
      throwError "Positive operational grouping no longer consumes {required}"
  for forbidden in [
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.read_exact,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable,
      `ConstitutiveCircularity.Instances.Godel.godelWitnessReadouts_ne,
      `ConstitutiveCircularity.Instances.Godel.godelTerminalSeparatorFromGrouping,
      `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage] do
    if operational.contains forbidden then
      throwError "Positive operational grouping depends on forbidden {forbidden}"
  let separatorFromGrouping ← closure [
    `ConstitutiveCircularity.Instances.Godel.godelTerminalSeparatorFromGrouping]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.leftRun,
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.rightRun,
      `ConstitutiveSearch.ContinuationSignatures.ExecutedRun.terminal_eq_run,
      `ConstitutiveCircularity.Instances.Godel.read_run,
      `ConstitutiveCircularity.Instances.Godel.godelWitnessReadouts_ne,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable] do
    unless separatorFromGrouping.contains required do
      throwError "Grouping-indexed Gödel separator no longer consumes {required}"
  if separatorFromGrouping.contains
      `ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead then
    throwError "Grouping-indexed Gödel separator reconstructs the canonical grouping"
  let sharedPackage ← closure [
    `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage]
  unless sharedPackage.contains
      `ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead do
    throwError "Shared Gödel separation package no longer retains the produced grouping"
  for forbiddenPackage in [
      `ConstitutiveCircularity.Instances.Godel.godelTerminalSeparatorFromGrouping,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable] do
    if sharedPackage.contains forbiddenPackage then
      throwError "Stored Gödel grouping package depends on forbidden {forbiddenPackage}"
  let packagedSeparator ← closure [
    `ConstitutiveCircularity.Instances.Godel.GodelOperationalSeparationPackage.terminalSeparator]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalSeparationPackage.grouping,
      `ConstitutiveCircularity.Instances.Godel.godelTerminalSeparatorFromGrouping] do
    unless packagedSeparator.contains required do
      throwError "Packaged Gödel separator no longer derives from its stored grouping via {required}"
  let terminalSeparator ← closure [`ConstitutiveCircularity.Instances.Godel.godelTerminalSeparator]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.godelOperationalSeparationPackage,
      `ConstitutiveCircularity.Instances.Godel.godelTerminalSeparatorFromGrouping,
      `ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead,
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.leftRun,
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.rightRun,
      `ConstitutiveSearch.ContinuationSignatures.ExecutedRun.terminal_eq_run,
      `ConstitutiveCircularity.Instances.Godel.read_run,
      `ConstitutiveCircularity.Instances.Godel.godelWitnessReadouts_ne,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness,
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable,
      `ConstitutiveSearch.ContinuationSignatures.FutureContract.outcome,
      `ConstitutiveSearch.ContinuationSignatures.Outcome.read] do
    unless terminalSeparator.contains required do
      throwError "Terminal Gödel separator no longer consumes {required}"
  for forbiddenSeparator in [
      `ConstitutiveCircularity.Instances.Godel.godelExactRuntimeRejectsCommonTerminalMemory,
      `ConstitutiveCircularity.Instances.Godel.rejectGodelOperationalClosureToEmpty,
      `ConstitutiveCircularity.Instances.Godel.godelTerminalReadExactToEndpointEquality,
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.read_exact,
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.event_exact] do
    if terminalSeparator.contains forbiddenSeparator then
      throwError "Terminal Gödel separator depends on forbidden {forbiddenSeparator}"
  let universalTerminalSeparation ← closure [
    `ConstitutiveCircularity.Instances.Godel.godelEveryExactRealizationSeparatesTerminals]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.godelTerminalSeparator,
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.distinct_memory_of_separator,
      `ConstitutiveSearch.ContinuationSignatures.ExactRealization.equal_memory_same_futures,
      `ConstitutiveSearch.ContinuationSignatures.FutureSeparator.not_equivalent] do
    unless universalTerminalSeparation.contains required do
      throwError "Universal Gödel terminal separation no longer consumes {required}"
  for forbiddenSeparation in [
      `ConstitutiveCircularity.Instances.Godel.godelExactRuntimeRejectsCommonTerminalMemory,
      `ConstitutiveCircularity.Instances.Godel.rejectGodelOperationalClosureToEmpty] do
    if universalTerminalSeparation.contains forbiddenSeparation then
      throwError "Universal Gödel terminal separation depends on forbidden {forbiddenSeparation}"
  logInfo m!"GODEL_TERMINAL_SEPARATOR_DEPENDENCIES_OK separator={terminalSeparator.size} universal={universalTerminalSeparation.size}"
  let terminalBridge ← closure [`ConstitutiveCircularity.Instances.Godel.godelTerminalReadExactToEndpointEquality]
  for required in [
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.leftRun,
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.rightRun,
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalGroupingWithoutRead.terminalCollision,
      `ConstitutiveSearch.ContinuationSignatures.ExecutedRun.terminal_eq_run,
      `ConstitutiveCircularity.Instances.Godel.godelOperationalRunExact,
      `ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead.next_exact,
      `ConstitutiveCircularity.Instances.Godel.pole_run,
      `ConstitutiveCircularity.Instances.Godel.read_run] do
    unless terminalBridge.contains required do
      throwError "Terminal readout bridge no longer consumes {required}"
  for root in [
      `ConstitutiveCircularity.Instances.Godel.rejectGodelExecutedOperationalGroupingToEmpty,
      `ConstitutiveCircularity.Instances.Godel.rejectGodelOperationalClosureToEmpty,
      `ConstitutiveCircularity.Instances.Godel.rejectGodelTerminalReadExactToEmpty,
      `ConstitutiveCircularity.Instances.Godel.godelExactRuntimeRejectsCommonTerminalMemory] do
    let visited ← closure [root]
    for required in [
        `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness,
        `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable] do
      unless visited.contains required do
        throwError "Terminal rejection {root} no longer consumes {required}"
    for bad in [
        `ConstitutiveCircularity.Instances.Godel.GodelOperationalRealizationWithoutRead.event_exact,
        `ConstitutiveSearch.ContinuationSignatures.ExactRealization.event_exact,
        `ConstitutiveSearch.ContinuationSignatures.ExactRealization.events_exact] do
      if visited.contains bad then
        throwError "Terminal rejection {root} depends on event separation {bad}"
    logInfo m!"GODEL_RUNTIME_REJECTION_DEPENDENCIES_OK {root} constants={visited.size}"
  let some sourceInfo := getStructureInfo? env `ConstitutiveCircularity.Instances.Godel.GodelClosureSource
    | throwError "Missing rich runtime source schema"
  unless sourceInfo.fieldNames.toList.map Name.getString! ==
      ["core", "h1", "pole", "operationalHistory", "phase"] do
    throwError "Runtime source must store the shared positive core, H1, pole, operational history and phase"
  let some eventInfo := getStructureInfo? env `ConstitutiveCircularity.Instances.Godel.GodelRuntimeEvent
    | throwError "Missing runtime event schema"
  unless eventInfo.fieldNames.toList.map Name.getString! ==
      ["beforePhase", "beforeDepth", "request", "afterPhase", "afterDepth"] do
    throwError "Runtime event must expose phases and depths without a pole"
  let some groupingInfo := getStructureInfo? env
      `ConstitutiveSearch.ContinuationSignatures.ExecutedCommonMemoryGrouping
    | throwError "Missing generic grouping schema"
  unless groupingInfo.fieldNames.toList.map Name.getString! |>.contains "trace" do
    throwError "Executed grouping must store a positive nonempty request trace"
  if groupingInfo.fieldNames.toList.map Name.getString! |>.contains "nonempty" then
    throwError "Executed grouping still stores a negative nonemptiness field"
  for removed in [
      `StrongPerimetralTurning.godelRoleBlindReadExactToEndpointEquality,
      `StrongPerimetralTurning.rejectGodelRoleBlindReadExactToEmpty] do
    if env.contains removed then
      throwError "Obsolete static readout shortcut remains public: {removed}"
  logInfo "GODEL_RUNTIME_SCHEMAS_OK: positive H1 stored; dynamic phase; events omit pole; nonempty trace constructed"

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.godelOperationalGroupingWithoutRead
/- AXIOM_AUDIT_END -/
