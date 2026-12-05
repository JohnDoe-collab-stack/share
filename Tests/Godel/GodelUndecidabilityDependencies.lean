import ConstitutiveCircularity.Instances.Godel.Undecidability
import ConstitutiveCircularity.Instances.Godel.AffirmativeUndecidability
import ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.Undecidability
import Lean

/-!
Audit the concrete constants consumed by the bilateral undecidability chain.
The test inspects declaration bodies rather than accepting an alternative proof
with the same terminal type.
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

  let directValue := fun name => do
    let some info := env.find? name
      | throwError "Missing inspected declaration {name}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Declaration {name} has no inspectable value"
    pure value

  let directBody := fun name => do
    let value ← directValue name
    pure (used [value])

  let requireAll := fun root required => do
    let body ← directBody root
    for dependency in required do
      unless body.contains dependency do
        throwError "Declaration {root} does not consume {dependency}"
    pure body

  let stripLambdas := fun value => Id.run do
    let mut body := value
    while true do
      match body with
      | .lam _ _ next _ => body := next
      | _ => break
    return body

  let requireRoutedProducerShape := fun root routeConstructor upstreamProducer => do
    let value ← directValue root
    let body := stripLambdas value
    unless body.getAppFn.isConstOf routeConstructor do
      throwError "Declaration {root} does not actively construct {routeConstructor}"
    let routeArguments := body.getAppArgs
    unless routeArguments.size >= 2 do
      throwError "Declaration {root} has an incomplete routed constructor"
    let routeNegation := routeArguments[routeArguments.size - 2]!
    unless routeNegation == .bvar 1 do
      throwError "Declaration {root} does not retain its received negation contract"
    let decision := routeArguments[routeArguments.size - 1]!
    unless decision.getAppFn.isConstOf ``Sum.inl do
      throwError "Declaration {root} does not actively construct the left decision branch"
    let decisionArguments := decision.getAppArgs
    unless !decisionArguments.isEmpty do
      throwError "Declaration {root} has an empty left decision constructor"
    let proof := decisionArguments[decisionArguments.size - 1]!
    unless proof.getAppFn.isConstOf upstreamProducer do
      throwError "Declaration {root} does not actively consume {upstreamProducer}"
    let proofArguments := proof.getAppArgs
    unless proofArguments.size >= 2 do
      throwError "Declaration {root} has an incomplete upstream producer application"
    let admission := proofArguments[proofArguments.size - 2]!
    unless admission == .bvar 0 do
      throwError "Declaration {root} does not feed its received admission to {upstreamProducer}"
    let truthWitness := proofArguments[proofArguments.size - 1]!
    unless truthWitness.getAppFn.isConstOf
        `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness do
      throwError "Declaration {root} does not apply {upstreamProducer} to trueWitness"
    let truthArguments := truthWitness.getAppArgs
    unless !truthArguments.isEmpty do
      throwError "Declaration {root} has an incomplete trueWitness projection"
    let receivedWitness := truthArguments[truthArguments.size - 1]!
    unless receivedWitness.getAppFn.isConstOf
        `ConstitutiveCircularity.Instances.Godel.ExecutedGodelProduction.witness do
      throwError "Declaration {root} does not project the witness of its received execution"
    let witnessArguments := receivedWitness.getAppArgs
    unless !witnessArguments.isEmpty &&
        witnessArguments[witnessArguments.size - 1]! == .bvar 2 do
      throwError "Declaration {root} does not use the witness of its received execution"
    pure body

  let requireConversionProducerShape := fun root outerRejector innerRejector => do
    let value ← directValue root
    let body := stripLambdas value
    unless body.getAppFn.isConstOf outerRejector do
      throwError "Declaration {root} does not actively consume {outerRejector}"
    let outerArguments := body.getAppArgs
    unless outerArguments.size >= 2 do
      throwError "Declaration {root} has an incomplete outer rejection"
    let receivedCertificate := outerArguments[outerArguments.size - 2]!
    unless receivedCertificate == .bvar 1 do
      throwError "Declaration {root} does not use its received certificate for {outerRejector}"
    let producedProof := outerArguments[outerArguments.size - 1]!
    unless producedProof.getAppFn == .bvar 0 do
      throwError "Declaration {root} does not apply its received producer"
    let producerArguments := producedProof.getAppArgs
    unless !producerArguments.isEmpty do
      throwError "Declaration {root} applies its producer without an argument"
    let suppliedRejection := producerArguments[producerArguments.size - 1]!
    unless suppliedRejection.getAppFn.isConstOf innerRejector do
      throwError "Declaration {root} does not feed {innerRejector} to its producer"
    let rejectionArguments := suppliedRejection.getAppArgs
    unless !rejectionArguments.isEmpty &&
        rejectionArguments[rejectionArguments.size - 1]! == .bvar 1 do
      throwError "Declaration {root} does not project {innerRejector} from its received certificate"
    pure body

  let wrapperHasExactShape := fun value wrapped certificate => Id.run do
    let body := stripLambdas value
    unless body.getAppFn.isConstOf wrapped do return false
    let arguments := body.getAppArgs
    if arguments.size < 2 then return false
    let receivedCertificate := arguments[arguments.size - 2]!
    let receivedProducer := arguments[arguments.size - 1]!
    return receivedCertificate.getAppFn.isConstOf certificate &&
      receivedProducer == .bvar 0

  let requireWrapperExactShape := fun root wrapped certificate => do
    let value ← directValue root
    unless wrapperHasExactShape value wrapped certificate do
      throwError
        "Declaration {root} is not the exact wrapper {wrapped} {certificate} producer"
    pure (stripLambdas value)

  let terminalHasExactShape := fun value toEmpty certificateBinder => Id.run do
    let body := stripLambdas value
    unless body.getAppFn.isConstOf ``Empty.elim do return false
    let eliminationArguments := body.getAppArgs
    if eliminationArguments.isEmpty then return false
    let rejected := eliminationArguments[eliminationArguments.size - 1]!
    unless rejected.getAppFn.isConstOf toEmpty do return false
    let rejectedArguments := rejected.getAppArgs
    if rejectedArguments.isEmpty ||
        rejectedArguments[rejectedArguments.size - 1]! != .bvar 0 then
      return false
    match certificateBinder with
    | none => return true
    | some binder =>
        if rejectedArguments.size < 2 then return false
        return rejectedArguments[rejectedArguments.size - 2]! == .bvar binder

  let requireTerminalExactShape := fun root toEmpty certificateBinder => do
    let value ← directValue root
    unless terminalHasExactShape value toEmpty certificateBinder do
      throwError
        "Declaration {root} is not exactly Empty.elim ({toEmpty} ... producer)"
    pure (stripLambdas value)

  let decorativeDependency := fun dependency body =>
    Expr.letE Name.anonymous (.sort (.succ .zero))
      (.const dependency []) body false

  let requireMutationRejected := fun label accepted => do
    if accepted then
      throwError "Negative AST mutation was accepted: {label}"

  discard <| requireAll
    `ConstitutiveCircularity.Instances.Godel.GodelNegationContract.rejectTruthPair
    [`ConstitutiveSearch.ContinuationSignatures.BilateralNegationCertificate.forward]

  discard <| requireAll
    `ConstitutiveCircularity.Instances.Godel.GodelNegationContract.negatedTruthOfTruthRejection
    [`ConstitutiveSearch.ContinuationSignatures.BilateralNegationCertificate.backward]

  let certificateBody ← requireAll
    `ConstitutiveCircularity.Instances.Godel.executedGodelUndecidabilityCertificate
    [`ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable,
     `ConstitutiveCircularity.Instances.Godel.GodelProvabilityInterpretation.proofSound,
     `ConstitutiveCircularity.Instances.Godel.GodelNegationContract.rejectTruthPair,
     `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.trueWitness]
  unless certificateBody.contains
      `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.mk do
    throwError "The constructor does not build the declared certificate"

  let sentenceUnprovable :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.sentenceUnprovable
  let negatedSentenceUnprovable :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.negatedSentenceUnprovable
  let sentenceToNegatedToEmpty :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovabilityToEmpty
  let negatedToSentenceToEmpty :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovabilityToEmpty
  let sentenceToNegatedTerminal :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovability
  let negatedToSentenceTerminal :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovability

  discard <| requireConversionProducerShape
    sentenceToNegatedToEmpty negatedSentenceUnprovable sentenceUnprovable
  discard <| requireConversionProducerShape
    negatedToSentenceToEmpty sentenceUnprovable negatedSentenceUnprovable

  let sentenceToNegatedTerminalBody ← requireTerminalExactShape
    sentenceToNegatedTerminal sentenceToNegatedToEmpty (some 1)
  let negatedToSentenceTerminalBody ← requireTerminalExactShape
    negatedToSentenceTerminal negatedToSentenceToEmpty (some 1)
  requireMutationRejected "generic sentence-to-negation decorative dependency"
    (terminalHasExactShape
      (decorativeDependency sentenceToNegatedToEmpty sentenceToNegatedTerminalBody)
      sentenceToNegatedToEmpty (some 1))
  requireMutationRejected "generic negation-to-sentence decorative dependency"
    (terminalHasExactShape
      (decorativeDependency negatedToSentenceToEmpty negatedToSentenceTerminalBody)
      negatedToSentenceToEmpty (some 1))

  let haCertificate :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelUndecidability
  let haSentenceToNegatedToEmpty :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejectedToEmpty
  let haSentenceToNegatedTerminal :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejected
  let haNegatedToSentenceToEmpty :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejectedToEmpty
  let haNegatedToSentenceTerminal :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejected

  let haSentenceToNegatedBody ← requireWrapperExactShape
    haSentenceToNegatedToEmpty sentenceToNegatedToEmpty haCertificate
  let haNegatedToSentenceBody ← requireWrapperExactShape
    haNegatedToSentenceToEmpty negatedToSentenceToEmpty haCertificate
  requireMutationRejected "HA sentence-to-negation decorative dependency"
    (wrapperHasExactShape
      (decorativeDependency sentenceToNegatedToEmpty haSentenceToNegatedBody)
      sentenceToNegatedToEmpty haCertificate)
  requireMutationRejected "HA negation-to-sentence decorative dependency"
    (wrapperHasExactShape
      (decorativeDependency negatedToSentenceToEmpty haNegatedToSentenceBody)
      negatedToSentenceToEmpty haCertificate)

  let haSentenceToNegatedTerminalBody ← requireTerminalExactShape
    haSentenceToNegatedTerminal haSentenceToNegatedToEmpty none
  let haNegatedToSentenceTerminalBody ← requireTerminalExactShape
    haNegatedToSentenceTerminal haNegatedToSentenceToEmpty none
  requireMutationRejected "HA sentence-to-negation terminal decorative dependency"
    (terminalHasExactShape
      (decorativeDependency haSentenceToNegatedToEmpty haSentenceToNegatedTerminalBody)
      haSentenceToNegatedToEmpty none)
  requireMutationRejected "HA negation-to-sentence terminal decorative dependency"
    (terminalHasExactShape
      (decorativeDependency haNegatedToSentenceToEmpty haNegatedToSentenceTerminalBody)
      haNegatedToSentenceToEmpty none)

  let decisionRejector :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectDecisionToEmpty
  discard <| requireAll decisionRejector
    [`ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.sentenceUnprovable,
     `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.negatedSentenceUnprovable]
  discard <| requireAll
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectPositiveSyntacticCompletenessToEmpty
    [decisionRejector]
  discard <| requireAll
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectPropositionalSyntacticCompleteness
    [`ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectPropositionalDecision]

  discard <| requireRoutedProducerShape
    `ConstitutiveCircularity.Instances.Godel.godelExplicitAdmissionToDecision
    `ConstitutiveCircularity.Instances.Godel.RoutedExecutedGodelDecision.explicit
    `ConstitutiveCircularity.Instances.Godel.godelExplicitAdmissionToProducedCompleteness

  discard <| requireRoutedProducerShape
    `ConstitutiveCircularity.Instances.Godel.godelImplicitAdmissionToDecision
    `ConstitutiveCircularity.Instances.Godel.RoutedExecutedGodelDecision.implicit
    `ConstitutiveCircularity.Instances.Godel.godelImplicitAdmissionToProducedCompleteness

  let explicitToEmpty :=
    `ConstitutiveCircularity.Instances.Godel.rejectGodelExplicitAdmissionViaUndecidabilityToEmpty
  let implicitToEmpty :=
    `ConstitutiveCircularity.Instances.Godel.rejectGodelImplicitAdmissionViaUndecidabilityToEmpty
  let explicitDecision :=
    `ConstitutiveCircularity.Instances.Godel.godelExplicitAdmissionToDecision
  let implicitDecision :=
    `ConstitutiveCircularity.Instances.Godel.godelImplicitAdmissionToDecision
  let routeEraser :=
    `ConstitutiveCircularity.Instances.Godel.RoutedExecutedGodelDecision.toDecision
  let directUnprovable :=
    `ConstitutiveCircularity.Instances.Godel.ExecutedGodelWitness.unprovable

  let explicitBody ← requireAll explicitToEmpty
    [decisionRejector, routeEraser, explicitDecision]
  if explicitBody.contains implicitDecision then
    throwError "The explicit rejection consumes the implicit decision producer"
  if explicitBody.contains directUnprovable then
    throwError "The explicit rejection bypasses the decision certificate"

  let implicitBody ← requireAll implicitToEmpty
    [decisionRejector, routeEraser, implicitDecision]
  if implicitBody.contains explicitDecision then
    throwError "The implicit rejection consumes the explicit decision producer"
  if implicitBody.contains directUnprovable then
    throwError "The implicit rejection bypasses the decision certificate"

  let packageRoot :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticAffirmativeUndecidability
  let packageConstructor :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.mk
  let some packageInfo := env.find? packageRoot
    | throwError "Missing inspected declaration {packageRoot}"
  let some packageValue := packageInfo.value? (allowOpaque := true)
    | throwError "Declaration {packageRoot} has no inspectable value"
  unless packageValue.getAppFn.isConstOf packageConstructor do
    throwError "Declaration {packageRoot} does not directly construct its package"
  let packageArguments := packageValue.getAppArgs
  unless packageArguments.size == 9 do
    throwError "Expected nine package fields, found {packageArguments.size}"
  let packagedExplicit := packageArguments[7]!
  let packagedImplicit := packageArguments[8]!
  if packagedExplicit == packagedImplicit then
    throwError "The final package collapses the explicit and implicit routes"
  let packageFieldTypesDefinitionallyEqual ←
    Lean.Elab.Command.liftTermElabM do
      let explicitType ← Meta.inferType packagedExplicit
      let implicitType ← Meta.inferType packagedImplicit
      Meta.isDefEq explicitType implicitType
  if packageFieldTypesDefinitionallyEqual then
    throwError "The final package route fields still have definitionally equal types"
  unless packagedExplicit.getAppFn.isConstOf explicitDecision do
    throwError "Package field 8 does not retain the explicit decision producer"
  let packagedExplicitNames := used [packagedExplicit]
  if packagedExplicitNames.contains implicitDecision then
    throwError "Package field 8 consumes the implicit decision producer"
  unless packagedImplicit.getAppFn.isConstOf implicitDecision do
    throwError "Package field 9 does not retain the implicit decision producer"
  let packagedImplicitNames := used [packagedImplicit]
  if packagedImplicitNames.contains explicitDecision then
    throwError "Package field 9 consumes the explicit decision producer"

  let explicitProjection :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.explicitAdmissionDecision
  let implicitProjection :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.implicitAdmissionDecision
  let explicitPackagedRejector :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.explicitAdmissionRejectedToEmpty
  let implicitPackagedRejector :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.implicitAdmissionRejectedToEmpty
  discard <| requireAll explicitPackagedRejector
    [decisionRejector, routeEraser, explicitProjection]
  discard <| requireAll implicitPackagedRejector
    [decisionRejector, routeEraser, implicitProjection]

  let explicitTerminal :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.explicitAdmissionRejected
  let implicitTerminal :=
    `ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.implicitAdmissionRejected
  let explicitTerminalBody ← requireAll explicitTerminal
    [explicitPackagedRejector, `Empty.elim]
  if explicitTerminalBody.contains implicitPackagedRejector then
    throwError "The explicit terminal theorem consumes the implicit rejection"
  let implicitTerminalBody ← requireAll implicitTerminal
    [implicitPackagedRejector, `Empty.elim]
  if implicitTerminalBody.contains explicitPackagedRejector then
    throwError "The implicit terminal theorem consumes the explicit rejection"

  logInfo "GODEL_UNDECIDABILITY_DEPENDENCIES_OK"

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Instances.Godel.executedGodelUndecidabilityCertificate
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovabilityToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovabilityToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.GodelAdmissionRoute
#print axioms ConstitutiveCircularity.Instances.Godel.RoutedExecutedGodelDecision
#print axioms ConstitutiveCircularity.Instances.Godel.RoutedExecutedGodelDecision.toDecision
#print axioms ConstitutiveCircularity.Instances.Godel.godelExplicitAdmissionToDecision
#print axioms ConstitutiveCircularity.Instances.Godel.godelImplicitAdmissionToDecision
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticAffirmativeUndecidability
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticNegatedGodelProofFromGodelUnprovabilityRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.heytingArithmeticGodelProofFromNegatedGodelUnprovabilityRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.explicitAdmissionRejectedToEmpty
#print axioms ConstitutiveCircularity.Instances.Godel.HeytingArithmetic.HeytingArithmeticAffirmativeUndecidability.implicitAdmissionRejectedToEmpty
/- AXIOM_AUDIT_END -/
