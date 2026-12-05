import ConstitutiveCircularity.Theory.Class.FinitaryContextualTheory
import ConstitutiveCircularity.Theory.Contextual.FormedObjects
import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.TheoryBridge.Runtime

/-!
# Certified beta-reduction occurrences

This bridge recognizes only an executed node whose stored raw rule is the
canonical beta constructor.  The source and target typings are taken from the
first two premise references of that same history node.  The resulting
certificate retains the runtime occurrence and the three stored formation
receipts; no derivation is searched for or reconstructed independently.
-/

open StrongPerimetralTurning

structure CertifiedRawBetaInspection
    (signature : ContextualSignature) (code : RawRuleCode signature) : Type where
  payload : RawBetaRulePayload signature
  codeExact : code = .beta payload

def inspectRawBetaRule (signature : ContextualSignature) :
    (code : RawRuleCode signature) ->
      Option (CertifiedRawBetaInspection signature code)
  | .beta payload => some ⟨payload, rfl⟩
  | .nonBeta _ => none

theorem inspectRawBetaRule_nonBeta
    (signature : ContextualSignature)
    (payload : RawNonBetaRuleCode signature) :
    inspectRawBetaRule signature (.nonBeta payload) = none :=
  rfl

theorem checkedDerivationPayloadExact
    {system : CheckedRuleSystem Judgment}
    {left right : Judgment}
    {leftDerivation : system.Derivation left}
    {rightDerivation : system.Derivation right}
    (exact : HEq
      (CheckedRuleSystem.CheckedDerivation.mk left leftDerivation)
      (CheckedRuleSystem.CheckedDerivation.mk right rightDerivation)) :
    HEq leftDerivation rightDerivation := by
  cases exact
  rfl

theorem derivationTransportExact
    {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    HEq derivation (TheoryMorphism.transportDerivation exact derivation) := by
  cases exact
  rfl

theorem checkedTransportExact
    {system : CheckedRuleSystem Judgment}
    {left right : Judgment} (exact : left = right)
    (derivation : system.Derivation left) :
    HEq (CheckedRuleSystem.CheckedDerivation.mk left derivation)
      (CheckedRuleSystem.CheckedDerivation.mk right
        (TheoryMorphism.transportDerivation exact derivation)) := by
  cases exact
  rfl

structure BetaReductionView
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (slot : history.DerivationNode) : Type where
  private mk ::
  scope : Nat
  context : Context theory.signature scope
  domain : RawType theory.signature scope
  codomain : RawType theory.signature (scope + 1)
  body : RawTerm theory.signature (scope + 1)
  argument : RawTerm theory.signature scope
  sourceTypingSlot : history.DerivationNode
  targetTypingSlot : history.DerivationNode
  sourceTyping :
    theory.toPresentation.Derivation
      (.hasType (rawContextCode context)
        (betaSourceTerm domain body argument)
        (betaTargetType codomain argument))
  targetTyping :
    theory.toPresentation.Derivation
      (.hasType (rawContextCode context)
        (betaTargetTerm body argument)
        (betaTargetType codomain argument))
  sourceTypingExact :
    HEq (history.nodes.get sourceTypingSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (RawJudgment.hasType (rawContextCode context)
          (betaSourceTerm domain body argument)
          (betaTargetType codomain argument))
        sourceTyping)
  targetTypingExact :
    HEq (history.nodes.get targetTypingSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (RawJudgment.hasType (rawContextCode context)
          (betaTargetTerm body argument)
          (betaTargetType codomain argument))
        targetTyping)
  ruleCodeExact :
    (history.nodeRule slot).1 =
      .betaEquality context domain codomain body argument

def betaReductionViewOfStoredTyping
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (slot : history.DerivationNode)
    (inspection : CertifiedRawBetaInspection theory.signature
      (history.nodeRule slot).1)
    (sourceTypingSlot targetTypingSlot : history.DerivationNode)
    (sourceTyping :
      theory.toPresentation.Derivation
        (.hasType (rawContextCode inspection.payload.context)
          (betaSourceTerm inspection.payload.domain inspection.payload.body
            inspection.payload.argument)
          (betaTargetType inspection.payload.codomain
            inspection.payload.argument)))
    (targetTyping :
      theory.toPresentation.Derivation
        (.hasType (rawContextCode inspection.payload.context)
          (betaTargetTerm inspection.payload.body inspection.payload.argument)
          (betaTargetType inspection.payload.codomain
            inspection.payload.argument)))
    (sourceTypingExact :
      HEq (history.nodes.get sourceTypingSlot)
        (CheckedRuleSystem.CheckedDerivation.mk _ sourceTyping))
    (targetTypingExact :
      HEq (history.nodes.get targetTypingSlot)
        (CheckedRuleSystem.CheckedDerivation.mk _ targetTyping)) :
    BetaReductionView theory history slot :=
  {
    scope := inspection.payload.scope
    context := inspection.payload.context
    domain := inspection.payload.domain
    codomain := inspection.payload.codomain
    body := inspection.payload.body
    argument := inspection.payload.argument
    sourceTypingSlot := sourceTypingSlot
    targetTypingSlot := targetTypingSlot
    sourceTyping := sourceTyping
    targetTyping := targetTyping
    sourceTypingExact := sourceTypingExact
    targetTypingExact := targetTypingExact
    ruleCodeExact := inspection.codeExact
  }

theorem BetaReductionView.conclusionExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {slot : history.DerivationNode}
    (view : BetaReductionView theory history slot) :
    history.nodeJudgment slot =
      RawJudgment.equalTerm (rawContextCode view.context)
        (betaSourceTerm view.domain view.body view.argument)
        (betaTargetTerm view.body view.argument)
        (betaTargetType view.codomain view.argument) :=
  congrArg rawRuleConclusion view.ruleCodeExact

structure PremiseReferencePair
    (presentation : ContextualPresentation)
    (source : List presentation.ruleSystem.CheckedDerivation) : Type where
  first : PremiseReference presentation source
  second : PremiseReference presentation source

def firstTwoPremiseReferences
    {presentation : ContextualPresentation}
    {source : List presentation.ruleSystem.CheckedDerivation}
    {judgments : List presentation.Judgment}
    {derivations : presentation.DerivationList judgments}
    (references : PremiseReferences presentation source derivations) :
    Option (PremiseReferencePair presentation source) :=
  match references with
  | .cons firstSlot firstJudgmentExact firstDerivationExact
      (.cons secondSlot secondJudgmentExact secondDerivationExact _remaining) =>
      some {
        first := {
          judgment := _
          derivation := _
          slot := firstSlot
          checkedExact := checkedDerivationPairExact
            firstJudgmentExact firstDerivationExact }
        second := {
          judgment := _
          derivation := _
          slot := secondSlot
          checkedExact := checkedDerivationPairExact
            secondJudgmentExact secondDerivationExact }
      }
  | .nil | .cons _ _ _ .nil => none

structure AlignedPremise
    (presentation : ContextualPresentation)
    (source : List presentation.ruleSystem.CheckedDerivation)
    (expected : presentation.Judgment) : Type where
  reference : PremiseReference presentation source
  derivation : presentation.Derivation expected
  checkedExact : HEq (source.get reference.slot)
    (CheckedRuleSystem.CheckedDerivation.mk expected derivation)

def alignPremise
    {presentation : ContextualPresentation}
    {source : List presentation.ruleSystem.CheckedDerivation}
    (reference : PremiseReference presentation source)
    (expected : presentation.Judgment) :
    Option (AlignedPremise presentation source expected) :=
  match presentation.ruleSystem.judgmentEquality
      reference.judgment expected with
  | isFalse _ => none
  | isTrue exact =>
      some {
        reference := reference
        derivation := TheoryMorphism.transportDerivation exact
          reference.derivation
        checkedExact := reference.checkedExact.trans
          (checkedTransportExact exact reference.derivation) }

def betaReductionViewOfAlignedPremises
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (slot : history.DerivationNode)
    (inspection : CertifiedRawBetaInspection theory.signature
      (history.nodeRule slot).1)
    (sourceAligned :
      AlignedPremise theory.toPresentation
        (history.nodeOccurrence slot).locatedStep.source
        (.hasType (rawContextCode inspection.payload.context)
          (betaSourceTerm inspection.payload.domain inspection.payload.body
            inspection.payload.argument)
          (betaTargetType inspection.payload.codomain
            inspection.payload.argument)))
    (targetAligned :
      AlignedPremise theory.toPresentation
        (history.nodeOccurrence slot).locatedStep.source
        (.hasType (rawContextCode inspection.payload.context)
          (betaTargetTerm inspection.payload.body inspection.payload.argument)
          (betaTargetType inspection.payload.codomain
            inspection.payload.argument))) :
    BetaReductionView theory history slot :=
  let occurrence := history.nodeOccurrence slot
  {
    scope := inspection.payload.scope
    context := inspection.payload.context
    domain := inspection.payload.domain
    codomain := inspection.payload.codomain
    body := inspection.payload.body
    argument := inspection.payload.argument
    sourceTypingSlot := occurrenceSourceSlot occurrence sourceAligned.reference.slot
    targetTypingSlot := occurrenceSourceSlot occurrence targetAligned.reference.slot
    sourceTyping := sourceAligned.derivation
    targetTyping := targetAligned.derivation
    sourceTypingExact :=
      (occurrenceSourceSlotExact occurrence
        sourceAligned.reference.slot).trans sourceAligned.checkedExact
    targetTypingExact :=
      (occurrenceSourceSlotExact occurrence
        targetAligned.reference.slot).trans targetAligned.checkedExact
    ruleCodeExact := inspection.codeExact
  }

def classifyBetaReductionNode
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (slot : history.DerivationNode) :
    Option (BetaReductionView theory history slot) :=
  (inspectRawBetaRule theory.signature (history.nodeRule slot).1).bind
    fun inspection =>
      (firstTwoPremiseReferences
        (history.nodeFormation slot).premiseReferences).bind fun references =>
      let sourceJudgment :=
        RawJudgment.hasType
          (rawContextCode inspection.payload.context)
          (betaSourceTerm inspection.payload.domain inspection.payload.body
            inspection.payload.argument)
          (betaTargetType inspection.payload.codomain
            inspection.payload.argument)
      let targetJudgment :=
        RawJudgment.hasType
          (rawContextCode inspection.payload.context)
          (betaTargetTerm inspection.payload.body inspection.payload.argument)
          (betaTargetType inspection.payload.codomain
            inspection.payload.argument)
      (alignPremise references.first sourceJudgment).bind fun sourceAligned =>
      (alignPremise references.second targetJudgment).map fun targetAligned =>
        betaReductionViewOfAlignedPremises theory history slot inspection
          sourceAligned targetAligned

theorem classifyBetaReductionNode_none
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (slot : history.DerivationNode)
    (inspectionNone :
      inspectRawBetaRule theory.signature (history.nodeRule slot).1 = none) :
    classifyBetaReductionNode theory history slot = none := by
  unfold classifyBetaReductionNode
  rw [inspectionNone]
  rfl

abbrev BetaReductionNode
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  Sigma (BetaReductionView theory history)

structure CertifiedReductionOccurrence
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (betaNode : BetaReductionNode theory history) : Type where
  private mk ::
  occurrence : (history.runtimeAuthority).Occurrence history.runtime
  occurrenceExact : occurrence = history.runtimeOccurrence betaNode.1
  sourceReceipt : history.StoredFormationReceipt
  sourceReceiptNodeExact : sourceReceipt.node = betaNode.2.sourceTypingSlot
  targetReceipt : history.StoredFormationReceipt
  targetReceiptNodeExact : targetReceipt.node = betaNode.2.targetTypingSlot
  reductionReceipt : history.StoredFormationReceipt
  reductionReceiptNodeExact : reductionReceipt.node = betaNode.1
  sourceTyping :
    theory.toPresentation.Derivation
      (.hasType (rawContextCode betaNode.2.context)
        (betaSourceTerm betaNode.2.domain betaNode.2.body betaNode.2.argument)
        (betaTargetType betaNode.2.codomain betaNode.2.argument))
  targetTyping :
    theory.toPresentation.Derivation
      (.hasType (rawContextCode betaNode.2.context)
        (betaTargetTerm betaNode.2.body betaNode.2.argument)
        (betaTargetType betaNode.2.codomain betaNode.2.argument))
  reduction :
    theory.toPresentation.Derivation
      (.equalTerm (rawContextCode betaNode.2.context)
        (betaSourceTerm betaNode.2.domain betaNode.2.body betaNode.2.argument)
        (betaTargetTerm betaNode.2.body betaNode.2.argument)
        (betaTargetType betaNode.2.codomain betaNode.2.argument))
  sourceTypingExact : HEq (sourceReceipt.derivation history) sourceTyping
  targetTypingExact : HEq (targetReceipt.derivation history) targetTyping
  reductionExact : HEq (reductionReceipt.derivation history) reduction
  formationExact : HEq occurrence.locatedStep.step
    (history.nodeFormation betaNode.1)

def certifiedReductionOccurrence
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (betaNode : BetaReductionNode theory history) :
    CertifiedReductionOccurrence theory history betaNode :=
  let view := betaNode.2
  let sourceReceipt := history.storedFormationReceipt view.sourceTypingSlot
  let targetReceipt := history.storedFormationReceipt view.targetTypingSlot
  let reductionReceipt := history.storedFormationReceipt betaNode.1
  let sourceNodeExact :=
    checkedDerivationPayloadExact
      ((history.nodeChecked_exact view.sourceTypingSlot).trans
        view.sourceTypingExact)
  let targetNodeExact :=
    checkedDerivationPayloadExact
      ((history.nodeChecked_exact view.targetTypingSlot).trans
        view.targetTypingExact)
  let conclusionExact := view.conclusionExact
  let reduction := TheoryMorphism.transportDerivation conclusionExact
    (history.nodeDerivation betaNode.1)
  {
    occurrence := history.runtimeOccurrence betaNode.1
    occurrenceExact := rfl
    sourceReceipt := sourceReceipt
    sourceReceiptNodeExact := rfl
    targetReceipt := targetReceipt
    targetReceiptNodeExact := rfl
    reductionReceipt := reductionReceipt
    reductionReceiptNodeExact := rfl
    sourceTyping := view.sourceTyping
    targetTyping := view.targetTyping
    reduction := reduction
    sourceTypingExact :=
      (sourceReceipt.derivationExact history).trans sourceNodeExact
    targetTypingExact :=
      (targetReceipt.derivationExact history).trans targetNodeExact
    reductionExact :=
      (reductionReceipt.derivationExact history).trans
        (derivationTransportExact conclusionExact
          (history.nodeDerivation betaNode.1))
    formationExact := HEq.rfl
  }

namespace CertifiedReductionOccurrence

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {betaNode : BetaReductionNode theory history}

def formation
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    History.LocatedStep (DerivationHistoryStep theory.toPresentation) :=
  reduction.reductionReceipt.formation history

def sourceTypingSlot
    (_reduction : CertifiedReductionOccurrence theory history betaNode) :
    history.DerivationNode :=
  betaNode.2.sourceTypingSlot

def targetTypingSlot
    (_reduction : CertifiedReductionOccurrence theory history betaNode) :
    history.DerivationNode :=
  betaNode.2.targetTypingSlot

def equalityData
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    EqualTermsData reduction.reduction :=
  equalTerms reduction.reduction

theorem equalityContextCodeExact
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    reduction.equalityData.context.code = rawContextCode betaNode.2.context :=
  rfl

def sourceTyped
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    TypedTerm theory.toPresentation :=
  typedTerm reduction.sourceTyping

def targetTyped
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    TypedTerm theory.toPresentation :=
  typedTerm reduction.targetTyping

def sourceEqualityContextExact
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    SameFormedContext reduction.sourceTyped.context
      reduction.equalityData.context :=
  ⟨rfl⟩

def targetEqualityContextExact
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    SameFormedContext reduction.targetTyped.context
      reduction.equalityData.context :=
  ⟨rfl⟩

end CertifiedReductionOccurrence

/- AXIOM_AUDIT_BEGIN -/
#print axioms CertifiedRawBetaInspection
#print axioms inspectRawBetaRule
#print axioms inspectRawBetaRule_nonBeta
#print axioms checkedDerivationPayloadExact
#print axioms derivationTransportExact
#print axioms checkedTransportExact
#print axioms BetaReductionView
#print axioms betaReductionViewOfStoredTyping
#print axioms BetaReductionView.conclusionExact
#print axioms PremiseReferencePair
#print axioms firstTwoPremiseReferences
#print axioms AlignedPremise
#print axioms alignPremise
#print axioms betaReductionViewOfAlignedPremises
#print axioms classifyBetaReductionNode
#print axioms classifyBetaReductionNode_none
#print axioms BetaReductionNode
#print axioms CertifiedReductionOccurrence
#print axioms certifiedReductionOccurrence
#print axioms CertifiedReductionOccurrence.formation
#print axioms CertifiedReductionOccurrence.sourceTypingSlot
#print axioms CertifiedReductionOccurrence.targetTypingSlot
#print axioms CertifiedReductionOccurrence.equalityData
#print axioms CertifiedReductionOccurrence.equalityContextCodeExact
#print axioms CertifiedReductionOccurrence.sourceTyped
#print axioms CertifiedReductionOccurrence.targetTyped
#print axioms CertifiedReductionOccurrence.sourceEqualityContextExact
#print axioms CertifiedReductionOccurrence.targetEqualityContextExact
/- AXIOM_AUDIT_END -/
