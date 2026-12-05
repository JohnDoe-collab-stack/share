import ConstitutiveCircularity.Theory.Model.InterpretationTransport
import ConstitutiveCircularity.Theory.Model.Soundness
import ConstitutiveCircularity.TheoryBridge.SlotAuthorization
import ConstitutiveCircularity.TheoryBridge.Grouping

/-!
# Model-derived executable configurations

Typing nodes, their runtime occurrences, and their formation receipts are
computed from one derivation history of `K₀`.  An executable scope selects
such nodes and computes one semantic environment for each admitted node.
Configurations therefore store neither a free environment nor a parallel
typed derivation.
-/


open StrongPerimetralTurning

universe u

theorem sigmaValueHEq
    {Index : Type} {Fiber : Index → Type}
    {left right : Sigma Fiber} (exact : left = right) :
    HEq left.2 right.2 := by
  cases exact
  rfl

structure RawTypingInspection
    {signature : ContextualSignature}
    (judgment : RawJudgment signature) : Type where
  payload : RawTypingJudgmentPayload signature
  judgmentExact :
    judgment = RawJudgment.hasType payload.context payload.term payload.type

def inspectRawTypingJudgment
    {signature : ContextualSignature}
    (judgment : RawJudgment signature) :
    Option (RawTypingInspection judgment) :=
  match judgment with
  | .typing payload =>
      some ⟨payload, rfl⟩
  | .nonTyping _ => none

def isTypingNode
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (slot : history.DerivationNode) : Bool :=
  match history.nodeJudgment slot with
  | .typing _ => true
  | .nonTyping _ => false

theorem isTypingNode_of_judgmentExact
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (slot : history.DerivationNode)
    {payload : RawTypingJudgmentPayload theory.signature}
    (judgmentExact : history.nodeJudgment slot = .typing payload) :
    isTypingNode theory history slot = true := by
  unfold isTypingNode
  rw [judgmentExact]

def TypedDerivationNode
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  { slot : history.DerivationNode // isTypingNode theory history slot = true }

def typingInspectionOfAdmission
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    {slot : history.DerivationNode}
    (isTyping : isTypingNode theory history slot = true) :
    RawTypingInspection (history.nodeJudgment slot) := by
  match judgmentExact : history.nodeJudgment slot with
  | .typing payload => exact ⟨payload, rfl⟩
  | .nonTyping _ =>
      have impossible : false = true := by
        unfold isTypingNode at isTyping
        rw [judgmentExact] at isTyping
        exact isTyping
      exact False.elim (Bool.noConfusion impossible)

def typingDerivationFromReceipt
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    {slot : history.DerivationNode}
    (receipt : history.StoredFormationReceipt)
    (nodeExact : receipt.node = slot)
    (inspection : RawTypingInspection (history.nodeJudgment slot)) :
    theory.toPresentation.Derivation
      (RawJudgment.hasType inspection.payload.context
        inspection.payload.term inspection.payload.type) :=
  let checkedExact : HEq (receipt.checked history) (history.nodeChecked slot) := by
    cases nodeExact
    exact heq_of_eq (receipt.checkedExact history)
  let judgmentExact := checkedJudgmentExactOfHEq checkedExact
  TheoryMorphism.transportDerivation
    (judgmentExact.trans inspection.judgmentExact)
    (receipt.derivation history)

def typedTermFromTypingReceipt
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    {slot : history.DerivationNode}
    (receipt : history.StoredFormationReceipt)
    (nodeExact : receipt.node = slot)
    (isTyping : isTypingNode theory history slot = true) :
    TypedTerm theory.toPresentation :=
  let inspection := typingInspectionOfAdmission theory history isTyping
  typedTerm
    (typingDerivationFromReceipt theory history receipt nodeExact inspection)

structure ExecutedTypedNode
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type where
  private mk ::
  typedSlot : TypedDerivationNode theory history

def executedTypedNode
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (typedSlot : TypedDerivationNode theory history) :
    ExecutedTypedNode theory history :=
  ⟨typedSlot⟩

namespace ExecutedTypedNode

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}

def slot (node : ExecutedTypedNode theory history) : history.DerivationNode :=
  node.typedSlot.1

theorem admission (node : ExecutedTypedNode theory history) :
    isTypingNode theory history node.slot = true :=
  node.typedSlot.2

def occurrence (node : ExecutedTypedNode theory history) :
    History.Occurrence history.history :=
  history.nodeOccurrence node.slot

def receipt (node : ExecutedTypedNode theory history) :
    history.StoredFormationReceipt :=
  history.storedFormationReceipt node.slot

theorem receiptNodeExact (node : ExecutedTypedNode theory history) :
    node.receipt.node = node.slot :=
  rfl

theorem receiptJudgmentExact (node : ExecutedTypedNode theory history) :
    (node.receipt.checked history).judgment =
      history.nodeJudgment node.slot := by
  exact checkedJudgmentExactOfHEq
    (heq_of_eq (node.receipt.checkedExact history))

def typed (node : ExecutedTypedNode theory history) :
    TypedTerm theory.toPresentation :=
  typedTermFromTypingReceipt theory history node.receipt
    node.receiptNodeExact node.admission

def typingInspection (node : ExecutedTypedNode theory history) :
    RawTypingInspection (history.nodeJudgment node.slot) :=
  typingInspectionOfAdmission theory history node.admission

def typingDerivation (node : ExecutedTypedNode theory history) :
    theory.toPresentation.Derivation
      (RawJudgment.hasType node.typingInspection.payload.context
        node.typingInspection.payload.term node.typingInspection.payload.type) :=
  typingDerivationFromReceipt theory history node.receipt
    node.receiptNodeExact node.typingInspection

theorem occurrenceExact (node : ExecutedTypedNode theory history) :
    node.occurrence = node.receipt.occurrence :=
  node.receipt.occurrenceExact.symm

theorem typingExact (node : ExecutedTypedNode theory history) :
    HEq node.typed.typing (node.receipt.derivation history) := by
  exact (derivationTransportExact
    (node.receiptJudgmentExact.trans node.typingInspection.judgmentExact)
    (node.receipt.derivation history)).symm

theorem typeFormationExact (node : ExecutedTypedNode theory history) :
    HEq node.typed.typeFormation
      (theory.toPresentation.formationInversion.wellFormedTypeOfTyping
        node.typingDerivation) :=
  HEq.rfl

theorem ext {left right : ExecutedTypedNode theory history}
    (slotExact : left.slot = right.slot) : left = right := by
  cases left
  cases right
  congr
  apply Subtype.ext
  exact slotExact

theorem slotDeterminesNode
    (left right : ExecutedTypedNode theory history)
    (slotIdExact : left.receipt.slotId = right.receipt.slotId) :
    left = right := by
  apply ext
  apply history.slotIdInjective
  exact (left.receipt.slotIdExact.symm.trans slotIdExact).trans
    right.receipt.slotIdExact

end ExecutedTypedNode

namespace CertifiedReductionOccurrence

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {betaNode : BetaReductionNode theory history}

def sourceTypedSlot
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    TypedDerivationNode theory history :=
  ⟨reduction.sourceTypingSlot, by
    apply isTypingNode_of_judgmentExact
    exact checkedJudgmentExactOfHEq
      ((history.nodeChecked_exact reduction.sourceTypingSlot).trans
        betaNode.2.sourceTypingExact)⟩

def targetTypedSlot
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    TypedDerivationNode theory history :=
  ⟨reduction.targetTypingSlot, by
    apply isTypingNode_of_judgmentExact
    exact checkedJudgmentExactOfHEq
      ((history.nodeChecked_exact reduction.targetTypingSlot).trans
        betaNode.2.targetTypingExact)⟩

def sourceExecutedNode
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    ExecutedTypedNode theory history :=
  executedTypedNode theory reduction.sourceTypedSlot

def targetExecutedNode
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    ExecutedTypedNode theory history :=
  executedTypedNode theory reduction.targetTypedSlot

theorem sourceExecutedNode_slotExact
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    reduction.sourceExecutedNode.slot = reduction.sourceTypingSlot :=
  rfl

theorem targetExecutedNode_slotExact
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    reduction.targetExecutedNode.slot = reduction.targetTypingSlot :=
  rfl

theorem canonicalSourceReceiptExact
    (betaNode : BetaReductionNode theory history) :
    HEq
      (certifiedReductionOccurrence theory history betaNode).sourceExecutedNode.receipt
      (certifiedReductionOccurrence theory history betaNode).sourceReceipt :=
  HEq.rfl

theorem canonicalTargetReceiptExact
    (betaNode : BetaReductionNode theory history) :
    HEq
      (certifiedReductionOccurrence theory history betaNode).targetExecutedNode.receipt
      (certifiedReductionOccurrence theory history betaNode).targetReceipt :=
  HEq.rfl

theorem canonicalSourceOccurrenceExact
    (betaNode : BetaReductionNode theory history) :
    HEq
      (certifiedReductionOccurrence theory history betaNode).sourceExecutedNode.occurrence
      (certifiedReductionOccurrence theory history betaNode).sourceReceipt.occurrence :=
  HEq.rfl

theorem canonicalTargetOccurrenceExact
    (betaNode : BetaReductionNode theory history) :
    HEq
      (certifiedReductionOccurrence theory history betaNode).targetExecutedNode.occurrence
      (certifiedReductionOccurrence theory history betaNode).targetReceipt.occurrence :=
  HEq.rfl

theorem canonicalSourceTypingExact
    (betaNode : BetaReductionNode theory history) :
    HEq
      (certifiedReductionOccurrence theory history betaNode).sourceExecutedNode.typed.typing
      (certifiedReductionOccurrence theory history betaNode).sourceTyping := by
  exact
    (certifiedReductionOccurrence theory history betaNode).sourceExecutedNode.typingExact.trans
      (certifiedReductionOccurrence theory history betaNode).sourceTypingExact

theorem canonicalTargetTypingExact
    (betaNode : BetaReductionNode theory history) :
    HEq
      (certifiedReductionOccurrence theory history betaNode).targetExecutedNode.typed.typing
      (certifiedReductionOccurrence theory history betaNode).targetTyping := by
  exact
    (certifiedReductionOccurrence theory history betaNode).targetExecutedNode.typingExact.trans
      (certifiedReductionOccurrence theory history betaNode).targetTypingExact

end CertifiedReductionOccurrence

structure ExecutableScope
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (model : Model.{u} theory.toPresentation) : Type (u + 1) where
  isExecutable : ExecutedTypedNode theory history → Bool
  environment :
    (node : ExecutedTypedNode theory history) →
    isExecutable node = true →
      (model.interpretation.ContextEnvironment node.typed.context).Carrier

def twoNodeExecutableIndicator
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (left right node : ExecutedTypedNode theory history) : Bool :=
  if node.receipt.slotId = left.receipt.slotId then
    true
  else if node.receipt.slotId = right.receipt.slotId then
    true
  else
    false

theorem twoNodeExecutableIndicator_left
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (left right : ExecutedTypedNode theory history) :
    twoNodeExecutableIndicator left right left = true := by
  unfold twoNodeExecutableIndicator
  rw [if_pos rfl]

theorem twoNodeExecutableIndicator_right
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (left right : ExecutedTypedNode theory history) :
    twoNodeExecutableIndicator left right right = true := by
  unfold twoNodeExecutableIndicator
  split
  · rfl
  · rw [if_pos rfl]

def SmallConfiguration
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    (scope : ExecutableScope theory history model) : Type :=
  { node : ExecutedTypedNode theory history //
      scope.isExecutable node = true }

def Configuration
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (model : Model.{u} theory.toPresentation)
    (scope : ExecutableScope theory history model) : Type u :=
  ULift.{u, 0} (SmallConfiguration scope)

namespace Configuration

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {model : Model.{u} theory.toPresentation}
  {scope : ExecutableScope theory history model}

def node (configuration : Configuration model scope) :
    ExecutedTypedNode theory history :=
  configuration.down.1

theorem admission (configuration : Configuration model scope) :
    scope.isExecutable configuration.node = true :=
  configuration.down.2

def environment (configuration : Configuration model scope) :
    (model.interpretation.ContextEnvironment
      configuration.node.typed.context).Carrier :=
  scope.environment configuration.node configuration.admission

theorem ext {left right : Configuration model scope}
    (nodeExact : left.node = right.node) : left = right := by
  cases left
  cases right
  congr
  apply Subtype.ext
  exact nodeExact

theorem sameOfSlotId (left right : Configuration model scope)
    (slotIdExact : left.node.receipt.slotId = right.node.receipt.slotId) :
    left = right :=
  ext (ExecutedTypedNode.slotDeterminesNode left.node right.node slotIdExact)

end Configuration

structure CertifiedReductionTargetExactData
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (target : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode) : Type where
  slotExact : target.node.slot = reduction.targetTypingSlot
  occurrenceExact :
    HEq target.node.occurrence reduction.targetReceipt.occurrence
  typingExact : HEq target.node.typed.typing reduction.targetTyping
  receiptExact : HEq target.node.receipt reduction.targetReceipt

structure CertifiedReductionSourceExactData
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (source : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode) : Type where
  slotExact : source.node.slot = reduction.sourceTypingSlot
  occurrenceExact :
    HEq source.node.occurrence reduction.sourceReceipt.occurrence
  typingExact : HEq source.node.typed.typing reduction.sourceTyping
  receiptExact : HEq source.node.receipt reduction.sourceReceipt

def canonicalCertifiedReductionSourceExactData
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (source : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode)
    (reductionExact :
      reduction = certifiedReductionOccurrence theory history betaNode)
    (nodeExact : source.node = reduction.sourceExecutedNode) :
    CertifiedReductionSourceExactData source reduction := by
  cases reductionExact
  let canonicalSource : Configuration model scope :=
    ⟨⟨(certifiedReductionOccurrence theory history betaNode).sourceExecutedNode,
      by
        rw [← nodeExact]
        exact source.admission⟩⟩
  have sourceExact : source = canonicalSource :=
    Configuration.ext nodeExact
  let canonicalData : CertifiedReductionSourceExactData canonicalSource
      (certifiedReductionOccurrence theory history betaNode) := {
    slotExact :=
      (certifiedReductionOccurrence theory history betaNode).sourceExecutedNode_slotExact
    occurrenceExact :=
      CertifiedReductionOccurrence.canonicalSourceOccurrenceExact betaNode
    typingExact :=
      CertifiedReductionOccurrence.canonicalSourceTypingExact betaNode
    receiptExact :=
      CertifiedReductionOccurrence.canonicalSourceReceiptExact betaNode
  }
  exact sourceExact.symm ▸ canonicalData

def canonicalCertifiedReductionTargetExactData
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (target : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode)
    (reductionExact :
      reduction = certifiedReductionOccurrence theory history betaNode)
    (nodeExact : target.node = reduction.targetExecutedNode) :
    CertifiedReductionTargetExactData target reduction := by
  cases reductionExact
  let canonicalTarget : Configuration model scope :=
    ⟨⟨(certifiedReductionOccurrence theory history betaNode).targetExecutedNode,
      by
        rw [← nodeExact]
        exact target.admission⟩⟩
  have targetExact : target = canonicalTarget :=
    Configuration.ext nodeExact
  let canonicalData : CertifiedReductionTargetExactData canonicalTarget
      (certifiedReductionOccurrence theory history betaNode) := {
    slotExact :=
      (certifiedReductionOccurrence theory history betaNode).targetExecutedNode_slotExact
    occurrenceExact :=
      CertifiedReductionOccurrence.canonicalTargetOccurrenceExact betaNode
    typingExact :=
      CertifiedReductionOccurrence.canonicalTargetTypingExact betaNode
    receiptExact :=
      CertifiedReductionOccurrence.canonicalTargetReceiptExact betaNode
  }
  exact targetExact.symm ▸ canonicalData

structure CertifiedReductionContextExactData
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (source target : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode) : Type where
  sourceToEquality :
    SameFormedContext source.node.typed.context reduction.equalityData.context
  equalityToTarget :
    SameFormedContext reduction.equalityData.context target.node.typed.context

def certifiedReductionSourceContextExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (source : ExecutedTypedNode theory history)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode)
    (slotExact : source.slot = reduction.sourceTypingSlot) :
    SameFormedContext source.typed.context reduction.equalityData.context := by
  have checkedExact : HEq
      (history.nodeChecked source.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (RawJudgment.hasType
          (rawContextCode betaNode.2.context)
          (betaSourceTerm betaNode.2.domain betaNode.2.body
            betaNode.2.argument)
          (betaTargetType betaNode.2.codomain betaNode.2.argument))
        betaNode.2.sourceTyping) := by
    exact (history.nodeChecked_exact source.slot).trans
      (by
        rw [slotExact]
        exact betaNode.2.sourceTypingExact)
  have judgmentExact := checkedJudgmentExactOfHEq checkedExact
  have typingExact :=
    source.typingInspection.judgmentExact.symm.trans judgmentExact
  have payloadExact := RawJudgment.typing.inj typingExact
  exact ⟨congrArg RawTypingJudgmentPayload.context payloadExact⟩

def certifiedReductionTargetContextExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (target : ExecutedTypedNode theory history)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode)
    (slotExact : target.slot = reduction.targetTypingSlot) :
    SameFormedContext reduction.equalityData.context target.typed.context := by
  have checkedExact : HEq
      (history.nodeChecked target.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (RawJudgment.hasType
          (rawContextCode betaNode.2.context)
          (betaTargetTerm betaNode.2.body betaNode.2.argument)
          (betaTargetType betaNode.2.codomain betaNode.2.argument))
        betaNode.2.targetTyping) := by
    exact (history.nodeChecked_exact target.slot).trans
      (by
        rw [slotExact]
        exact betaNode.2.targetTypingExact)
  have judgmentExact := checkedJudgmentExactOfHEq checkedExact
  have typingExact :=
    judgmentExact.symm.trans target.typingInspection.judgmentExact
  have payloadExact := RawJudgment.typing.inj typingExact
  exact ⟨congrArg RawTypingJudgmentPayload.context payloadExact⟩

def CertifiedReductionEqualityEnvironment
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (source target : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode)
    (contextExact :
      CertifiedReductionContextExactData source target reduction) :
    (model.interpretation.ContextEnvironment
      reduction.equalityData.context).Carrier :=
  (model.interpretation.contextCoherence _ _
    contextExact.sourceToEquality).forward source.environment

def CertifiedReductionTargetEnvironment
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (source target : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode)
    (contextExact :
      CertifiedReductionContextExactData source target reduction) :
    (model.interpretation.ContextEnvironment target.node.typed.context).Carrier :=
  (model.interpretation.contextCoherence _ _
    contextExact.equalityToTarget).forward
      (CertifiedReductionEqualityEnvironment source target reduction contextExact)

def CertifiedReductionEnvironmentExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (source target : Configuration model scope)
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode)
    (contextExact :
      CertifiedReductionContextExactData source target reduction) : Type u :=
  (model.interpretation.ContextEnvironment target.node.typed.context).Agreement
    (CertifiedReductionTargetEnvironment source target reduction contextExact)
    target.environment

structure ExecutableCertifiedReduction
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (model : Model.{u} theory.toPresentation)
    (scope : ExecutableScope theory history model) : Type u where
  betaNode : BetaReductionNode theory history
  reduction : CertifiedReductionOccurrence theory history betaNode
  source : Configuration model scope
  target : Configuration model scope
  sourceExact : CertifiedReductionSourceExactData source reduction
  targetExact : CertifiedReductionTargetExactData target reduction
  contextExact : CertifiedReductionContextExactData source target reduction
  environmentExact :
    CertifiedReductionEnvironmentExact source target reduction contextExact

structure CertifiedReductionCommand
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (model : Model.{u} theory.toPresentation)
    (scope : ExecutableScope theory history model) : Type u where
  private mk ::
  source : Configuration model scope
  target : Configuration model scope
  betaNode : BetaReductionNode theory history
  reduction : CertifiedReductionOccurrence theory history betaNode
  sourceExact : CertifiedReductionSourceExactData source reduction
  targetExact : CertifiedReductionTargetExactData target reduction
  contextExact : CertifiedReductionContextExactData source target reduction
  environmentExact :
    CertifiedReductionEnvironmentExact source target reduction contextExact

namespace CertifiedReductionCommand

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {model : Model.{u} theory.toPresentation}
  {scope : ExecutableScope theory history model}

def reductionSlot
    (command : CertifiedReductionCommand theory history model scope) :
    history.DerivationNode :=
  command.betaNode.1

end CertifiedReductionCommand

def CertifiedReductionTargetExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (command : CertifiedReductionCommand theory history model scope) : Type :=
  CertifiedReductionTargetExactData command.target command.reduction

def CertifiedReductionSourceTermExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (command : CertifiedReductionCommand theory history model scope) :
    SameTypedTerm command.source.node.typed
      command.reduction.equalityData.left := by
  have checkedExact : HEq
      (history.nodeChecked command.source.node.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (RawJudgment.hasType
          (rawContextCode command.betaNode.2.context)
          (betaSourceTerm command.betaNode.2.domain command.betaNode.2.body
            command.betaNode.2.argument)
          (betaTargetType command.betaNode.2.codomain
            command.betaNode.2.argument))
        command.betaNode.2.sourceTyping) := by
    exact (history.nodeChecked_exact command.source.node.slot).trans
      (by
        rw [command.sourceExact.slotExact]
        exact command.betaNode.2.sourceTypingExact)
  have judgmentExact := checkedJudgmentExactOfHEq checkedExact
  have typingExact :=
    command.source.node.typingInspection.judgmentExact.symm.trans
      judgmentExact
  have payloadExact := RawJudgment.typing.inj typingExact
  exact
    { contextExact := ⟨congrArg RawTypingJudgmentPayload.context payloadExact⟩
      typeCodeExact := sigmaValueHEq (congrArg
        (fun payload : RawTypingJudgmentPayload theory.signature =>
          Sigma.mk payload.context payload.type)
        payloadExact)
      termCodeExact := sigmaValueHEq (congrArg
        (fun payload : RawTypingJudgmentPayload theory.signature =>
          Sigma.mk payload.context payload.term)
        payloadExact) }

def CertifiedReductionTargetTermExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (command : CertifiedReductionCommand theory history model scope) :
    SameTypedTerm command.reduction.equalityData.right
      command.target.node.typed := by
  have checkedExact : HEq
      (history.nodeChecked command.target.node.slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (RawJudgment.hasType
          (rawContextCode command.betaNode.2.context)
          (betaTargetTerm command.betaNode.2.body command.betaNode.2.argument)
          (betaTargetType command.betaNode.2.codomain
            command.betaNode.2.argument))
        command.betaNode.2.targetTyping) := by
    exact (history.nodeChecked_exact command.target.node.slot).trans
      (by
        rw [command.targetExact.slotExact]
        exact command.betaNode.2.targetTypingExact)
  have judgmentExact := checkedJudgmentExactOfHEq checkedExact
  have typingExact :=
    judgmentExact.symm.trans
      command.target.node.typingInspection.judgmentExact
  have payloadExact := RawJudgment.typing.inj typingExact
  exact
    { contextExact := ⟨congrArg RawTypingJudgmentPayload.context payloadExact⟩
      typeCodeExact := sigmaValueHEq (congrArg
        (fun payload : RawTypingJudgmentPayload theory.signature =>
          Sigma.mk payload.context payload.type)
        payloadExact)
      termCodeExact := sigmaValueHEq (congrArg
        (fun payload : RawTypingJudgmentPayload theory.signature =>
          Sigma.mk payload.context payload.term)
        payloadExact) }

def CertifiedReductionSourceTypeExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (command : CertifiedReductionCommand theory history model scope) :
    SameFormedType command.source.node.typed.type
      command.reduction.equalityData.type :=
  let exact := CertifiedReductionSourceTermExact command
  ⟨exact.contextExact, exact.typeCodeExact⟩

def CertifiedReductionTargetTypeExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (command : CertifiedReductionCommand theory history model scope) :
    SameFormedType command.reduction.equalityData.type
      command.target.node.typed.type :=
  let exact := CertifiedReductionTargetTermExact command
  ⟨exact.contextExact, exact.typeCodeExact⟩

def CertifiedReductionSemanticTransport
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : Configuration model scope)
    (command : CertifiedReductionCommand theory history model scope)
    (authorization : SlotAuthorization.{u}
      current.node.receipt.slotId command.source.node.receipt.slotId) :
    ExactSemanticTransport
      (model.interpretation.TypeMeaning current.node.typed.type
        current.environment)
      (model.interpretation.TypeMeaning command.target.node.typed.type
        command.target.environment) := by
  have currentExact :=
    Configuration.sameOfSlotId current command.source authorization.exact
  cases currentExact
  let sourceToEquality :=
    model.interpretation.typeCoherence
      command.source.node.typed.type command.reduction.equalityData.type
      (CertifiedReductionSourceTypeExact command)
      command.source.environment
  let equalityToTarget :=
    model.interpretation.typeCoherence
      command.reduction.equalityData.type command.target.node.typed.type
      (CertifiedReductionTargetTypeExact command)
      (CertifiedReductionEqualityEnvironment command.source command.target
        command.reduction command.contextExact)
  let targetEnvironmentExact :=
    (model.interpretation.TypeMeaningFamily
      command.target.node.typed.type).transport command.environmentExact
  exact ExactSemanticTransport.compose sourceToEquality
    (ExactSemanticTransport.compose equalityToTarget targetEnvironmentExact)

def CertifiedReductionSemanticStep
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : Configuration model scope)
    (command : CertifiedReductionCommand theory history model scope)
    (authorization : SlotAuthorization.{u}
      current.node.receipt.slotId command.source.node.receipt.slotId) : Type u :=
  (model.interpretation.TypeMeaning command.target.node.typed.type
    command.target.environment).Agreement
    ((CertifiedReductionSemanticTransport current command authorization).forward
      (model.TermMeaning current.node.typed current.environment))
    (model.TermMeaning command.target.node.typed command.target.environment)

def commandOfCertifiedReduction
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (certified :
      ExecutableCertifiedReduction theory history model scope) :
    CertifiedReductionCommand theory history model scope :=
  ⟨certified.source, certified.target, certified.betaNode,
    certified.reduction, certified.sourceExact, certified.targetExact,
    certified.contextExact, certified.environmentExact⟩

theorem command_sourceExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (certified :
      ExecutableCertifiedReduction theory history model scope) :
    (commandOfCertifiedReduction certified).source = certified.source :=
  rfl

theorem command_targetExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (certified :
      ExecutableCertifiedReduction theory history model scope) :
    (commandOfCertifiedReduction certified).target = certified.target :=
  rfl

theorem command_betaNodeExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (certified :
      ExecutableCertifiedReduction theory history model scope) :
    (commandOfCertifiedReduction certified).betaNode = certified.betaNode :=
  rfl

theorem command_reductionExact
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (certified :
      ExecutableCertifiedReduction theory history model scope) :
    HEq (commandOfCertifiedReduction certified).reduction certified.reduction :=
  HEq.rfl

structure SemanticConfiguration
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    (model : Model.{u} theory.toPresentation)
    (scope : ExecutableScope theory history model) : Type u where
  private mk ::
  source : Configuration model scope

def interpretConfiguration
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (source : Configuration model scope) :
    SemanticConfiguration model scope :=
  ⟨source⟩

namespace SemanticConfiguration

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {model : Model.{u} theory.toPresentation}
  {scope : ExecutableScope theory history model}

def node (configuration : SemanticConfiguration model scope) :
    ExecutedTypedNode theory history :=
  configuration.source.node

def environment (configuration : SemanticConfiguration model scope) :
    (model.interpretation.ContextEnvironment
      configuration.node.typed.context).Carrier :=
  configuration.source.environment

def value (configuration : SemanticConfiguration model scope) :
    (model.interpretation.TypeMeaning
      configuration.node.typed.type configuration.environment).Carrier :=
  model.TermMeaning configuration.node.typed configuration.environment

def receipt (configuration : SemanticConfiguration model scope) :
    history.StoredFormationReceipt :=
  configuration.node.receipt

end SemanticConfiguration

abbrev Input
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (model : Model.{u} theory.toPresentation)
    (scope : ExecutableScope theory history model) : Type u :=
  CertifiedReductionCommand theory history model scope

def CertifiedReductionEvent
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  Σ betaNode : BetaReductionNode theory history,
    CertifiedReductionOccurrence theory history betaNode

abbrev Event
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  CertifiedReductionEvent theory history

abbrev PositiveSlotId
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  Fin history.nodeCount

abbrev Observation
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  PositiveSlotId history

def sourceAllow
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : Configuration model scope)
    (command : Input theory history model scope) : Type u :=
  SlotAuthorization.{u} current.node.receipt.slotId
    command.source.node.receipt.slotId

def sourceNext
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (_current : Configuration model scope)
    (command : Input theory history model scope) : Configuration model scope :=
  command.target

def sourceEvent
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (_current : Configuration model scope)
    (command : Input theory history model scope) : Event theory history :=
  ⟨command.betaNode, command.reduction⟩

def sourceRead
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : Configuration model scope) : Observation history :=
  current.node.receipt.slotId

def sourceDecision
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : Configuration model scope)
    (command : Input theory history model scope) :
    PSum (sourceAllow current command) (sourceAllow current command → False) :=
  slotAuthorizationDecision _ _

def semanticAllow
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : SemanticConfiguration model scope)
    (command : Input theory history model scope) : Type u :=
  SlotAuthorization.{u} current.receipt.slotId
    command.source.node.receipt.slotId

def semanticNext
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (_current : SemanticConfiguration model scope)
    (command : Input theory history model scope) :
    SemanticConfiguration model scope :=
  interpretConfiguration command.target

def semanticEvent
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (_current : SemanticConfiguration model scope)
    (command : Input theory history model scope) : Event theory history :=
  ⟨command.betaNode, command.reduction⟩

def semanticRead
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : SemanticConfiguration model scope) : Observation history :=
  current.receipt.slotId

def semanticDecision
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {model : Model.{u} theory.toPresentation}
    {scope : ExecutableScope theory history model}
    (current : SemanticConfiguration model scope)
    (command : Input theory history model scope) :
    PSum (semanticAllow current command)
      (semanticAllow current command → False) :=
  slotAuthorizationDecision _ _

abbrev ExecutableInterpretation
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation)
    (model : Model.{u} theory.toPresentation) : Type (u + 1) :=
  ExecutableScope theory history model

def equalTermDerivationSatisfaction
    (theory : FinitaryContextualTheory)
    (model : Model.{u} theory.toPresentation)
    {context : RawContextCode theory.signature}
    {left right : RawTermCode theory.signature context}
    {type : RawTypeCode theory.signature context}
    (derivation : theory.toPresentation.Derivation
      (RawJudgment.equalTerm context left right type)) :
    DerivationSatisfactionAtView model.interpretation
      (.equalTerm context left right type) derivation :=
  derivationSatisfaction model derivation

namespace ExecutableInterpretation

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}
  {model : Model.{u} theory.toPresentation}
  {scope : ExecutableInterpretation theory history model}

def allowTransport
    (configuration : Configuration model scope)
    (command : Input theory history model scope) :
    ExactTypeTransport
      (sourceAllow configuration command)
      (semanticAllow (interpretConfiguration configuration) command) :=
  ExactTypeTransport.reflexive _

theorem nextAdequate
    (configuration : Configuration model scope)
    (command : Input theory history model scope) :
    interpretConfiguration (sourceNext configuration command) =
      semanticNext (interpretConfiguration configuration) command :=
  rfl

theorem eventAdequate
    (configuration : Configuration model scope)
    (command : Input theory history model scope) :
    sourceEvent configuration command =
      semanticEvent (interpretConfiguration configuration) command :=
  rfl

theorem readAdequate
    (configuration : Configuration model scope) :
    sourceRead configuration = semanticRead (interpretConfiguration configuration) :=
  rfl

def reductionAdequate
    (_configuration : Configuration model scope)
    (command : Input theory history model scope)
    (_authorization : sourceAllow _configuration command) :
    CertifiedReductionTargetExact command :=
  command.targetExact

def satisfactionAdequate
    (configuration : Configuration model scope)
    (command : Input theory history model scope)
    (authorization : sourceAllow configuration command) :
    CertifiedReductionSemanticStep configuration command authorization := by
  have currentExact :=
    Configuration.sameOfSlotId configuration command.source
      authorization.exact
  cases currentExact
  let sourceRealizes :=
    model.termMeaningRealizes command.source.node.typed
      command.source.environment
  let sourceReindexed :=
    model.interpretation.termRealizationReindex
      command.source.node.typed command.reduction.equalityData.left
      (CertifiedReductionSourceTermExact command)
      command.source.environment sourceRealizes
  have reductionSatisfaction :=
    equalTermDerivationSatisfaction theory model command.reduction.reduction
  let equalityEnvironment :=
    CertifiedReductionEqualityEnvironment command.source command.target
      command.reduction command.contextExact
  let equalitySatisfaction := reductionSatisfaction equalityEnvironment
  let leftFunctional :=
    model.interpretation.termRealizationFunctional
      command.reduction.equalityData.left equalityEnvironment
      sourceReindexed.2.1 equalitySatisfaction.2.2.1
  let equalityAgreement := equalitySatisfaction.2.2.2.2
  let targetReindexed :=
    model.interpretation.termRealizationReindex
      command.reduction.equalityData.right command.target.node.typed
      (CertifiedReductionTargetTermExact command)
      equalityEnvironment equalitySatisfaction.2.2.2.1
  let targetEnvironmentResult :=
    model.interpretation.termRealizationRespectsEnvironment
      command.target.node.typed command.environmentExact
      targetReindexed.2.1
  let targetCanonical :=
    model.termMeaningRealizes command.target.node.typed
      command.target.environment
  let targetFunctional :=
    model.interpretation.termRealizationFunctional
      command.target.node.typed command.target.environment
      targetEnvironmentResult.2.1 targetCanonical
  let sourceToEquality :=
    model.interpretation.typeCoherence
      command.source.node.typed.type command.reduction.equalityData.type
      (CertifiedReductionSourceTypeExact command)
      command.source.environment
  let equalityToTarget :=
    model.interpretation.typeCoherence
      command.reduction.equalityData.type command.target.node.typed.type
      (CertifiedReductionTargetTypeExact command) equalityEnvironment
  let targetEnvironmentTransport :=
    (model.interpretation.TypeMeaningFamily
      command.target.node.typed.type).transport command.environmentExact
  let equalityTypeMeaning :=
    model.interpretation.TypeMeaning command.reduction.equalityData.type
      equalityEnvironment
  let calculatedTargetTypeMeaning :=
    model.interpretation.TypeMeaning command.target.node.typed.type
      (CertifiedReductionTargetEnvironment command.source command.target
        command.reduction command.contextExact)
  let targetTypeMeaning :=
    model.interpretation.TypeMeaning command.target.node.typed.type
      command.target.environment
  let equalityPath :=
    equalityTypeMeaning.transitive sourceReindexed.2.2
      (equalityTypeMeaning.transitive leftFunctional equalityAgreement)
  let calculatedTargetPath :=
    calculatedTargetTypeMeaning.transitive
      (equalityToTarget.forwardRespects equalityPath) targetReindexed.2.2
  let targetPath :=
    targetEnvironmentTransport.forwardRespects calculatedTargetPath
  exact targetTypeMeaning.transitive targetPath
    (targetTypeMeaning.transitive targetEnvironmentResult.2.2
      targetFunctional)

end ExecutableInterpretation

/- AXIOM_AUDIT_BEGIN -/
#print axioms sigmaValueHEq
#print axioms RawTypingInspection
#print axioms inspectRawTypingJudgment
#print axioms isTypingNode
#print axioms isTypingNode_of_judgmentExact
#print axioms TypedDerivationNode
#print axioms typingInspectionOfAdmission
#print axioms typingDerivationFromReceipt
#print axioms typedTermFromTypingReceipt
#print axioms ExecutedTypedNode
#print axioms executedTypedNode
#print axioms ExecutedTypedNode.slot
#print axioms ExecutedTypedNode.admission
#print axioms ExecutedTypedNode.occurrence
#print axioms ExecutedTypedNode.receipt
#print axioms ExecutedTypedNode.receiptNodeExact
#print axioms ExecutedTypedNode.receiptJudgmentExact
#print axioms ExecutedTypedNode.typed
#print axioms ExecutedTypedNode.typingInspection
#print axioms ExecutedTypedNode.typingDerivation
#print axioms ExecutedTypedNode.occurrenceExact
#print axioms ExecutedTypedNode.typingExact
#print axioms ExecutedTypedNode.typeFormationExact
#print axioms ExecutedTypedNode.ext
#print axioms ExecutedTypedNode.slotDeterminesNode
#print axioms CertifiedReductionOccurrence.sourceTypedSlot
#print axioms CertifiedReductionOccurrence.targetTypedSlot
#print axioms CertifiedReductionOccurrence.sourceExecutedNode
#print axioms CertifiedReductionOccurrence.targetExecutedNode
#print axioms CertifiedReductionOccurrence.sourceExecutedNode_slotExact
#print axioms CertifiedReductionOccurrence.targetExecutedNode_slotExact
#print axioms CertifiedReductionOccurrence.canonicalSourceReceiptExact
#print axioms CertifiedReductionOccurrence.canonicalTargetReceiptExact
#print axioms CertifiedReductionOccurrence.canonicalSourceOccurrenceExact
#print axioms CertifiedReductionOccurrence.canonicalTargetOccurrenceExact
#print axioms CertifiedReductionOccurrence.canonicalSourceTypingExact
#print axioms CertifiedReductionOccurrence.canonicalTargetTypingExact
#print axioms ExecutableScope
#print axioms twoNodeExecutableIndicator
#print axioms twoNodeExecutableIndicator_left
#print axioms twoNodeExecutableIndicator_right
#print axioms SmallConfiguration
#print axioms Configuration
#print axioms Configuration.node
#print axioms Configuration.admission
#print axioms Configuration.environment
#print axioms Configuration.ext
#print axioms Configuration.sameOfSlotId
#print axioms CertifiedReductionTargetExactData
#print axioms CertifiedReductionSourceExactData
#print axioms canonicalCertifiedReductionSourceExactData
#print axioms canonicalCertifiedReductionTargetExactData
#print axioms CertifiedReductionContextExactData
#print axioms certifiedReductionSourceContextExact
#print axioms certifiedReductionTargetContextExact
#print axioms CertifiedReductionEqualityEnvironment
#print axioms CertifiedReductionTargetEnvironment
#print axioms CertifiedReductionEnvironmentExact
#print axioms ExecutableCertifiedReduction
#print axioms CertifiedReductionCommand
#print axioms CertifiedReductionCommand.reductionSlot
#print axioms CertifiedReductionTargetExact
#print axioms CertifiedReductionSourceTermExact
#print axioms CertifiedReductionTargetTermExact
#print axioms CertifiedReductionSourceTypeExact
#print axioms CertifiedReductionTargetTypeExact
#print axioms CertifiedReductionSemanticTransport
#print axioms CertifiedReductionSemanticStep
#print axioms commandOfCertifiedReduction
#print axioms command_sourceExact
#print axioms command_targetExact
#print axioms command_betaNodeExact
#print axioms command_reductionExact
#print axioms SemanticConfiguration
#print axioms interpretConfiguration
#print axioms SemanticConfiguration.node
#print axioms SemanticConfiguration.environment
#print axioms SemanticConfiguration.value
#print axioms SemanticConfiguration.receipt
#print axioms Input
#print axioms CertifiedReductionEvent
#print axioms Event
#print axioms PositiveSlotId
#print axioms Observation
#print axioms sourceAllow
#print axioms sourceNext
#print axioms sourceEvent
#print axioms sourceRead
#print axioms sourceDecision
#print axioms semanticAllow
#print axioms semanticNext
#print axioms semanticEvent
#print axioms semanticRead
#print axioms semanticDecision
#print axioms ExecutableInterpretation
#print axioms equalTermDerivationSatisfaction
#print axioms ExecutableInterpretation.allowTransport
#print axioms ExecutableInterpretation.nextAdequate
#print axioms ExecutableInterpretation.eventAdequate
#print axioms ExecutableInterpretation.readAdequate
#print axioms ExecutableInterpretation.reductionAdequate
#print axioms ExecutableInterpretation.satisfactionAdequate
/- AXIOM_AUDIT_END -/
