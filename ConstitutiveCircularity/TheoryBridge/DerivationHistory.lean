import ConstitutiveCircularity.Theory.Contextual.ContextualPresentation
import ConstitutiveCircularity.Foundation.FiniteOccurrencePersistence

/-!
# Exact postfix histories of derivations

The bridge retains one checked derivation tree as one postfix generated
history.  Every rule application contributes one fresh occurrence.  Premise
references point into the already produced prefix, and stored formation
receipts are calculated views of the same history.
-/

open StrongPerimetralTurning

inductive PremiseReferences
    (presentation : ContextualPresentation)
    (source : List presentation.ruleSystem.CheckedDerivation) :
    {judgments : List presentation.Judgment} →
      presentation.DerivationList judgments → Type
  | nil : PremiseReferences presentation source
      (CheckedRuleSystem.DerivationList.nil (system := presentation.ruleSystem))
  | cons
      {headJudgment : presentation.Judgment}
      {tailJudgments : List presentation.Judgment}
      {head : presentation.Derivation headJudgment}
      {tail : presentation.DerivationList tailJudgments}
      (slot : Fin source.length)
      (judgmentExact : (source.get slot).judgment = headJudgment)
      (derivationExact : HEq (source.get slot).derivation head)
      (remaining : PremiseReferences presentation source tail) :
      PremiseReferences presentation source (.cons head tail)

structure PremiseReference
    (presentation : ContextualPresentation)
    (source : List presentation.ruleSystem.CheckedDerivation) : Type where
  judgment : presentation.Judgment
  derivation : presentation.Derivation judgment
  slot : Fin source.length
  checkedExact : HEq (source.get slot)
    (CheckedRuleSystem.CheckedDerivation.mk judgment derivation)

theorem checkedDerivationPairExact
    {presentation : ContextualPresentation}
    {judgment : presentation.Judgment}
    {source : List presentation.ruleSystem.CheckedDerivation}
    {derivation : presentation.Derivation judgment}
    {slot : Fin source.length}
    (judgmentExact : (source.get slot).judgment = judgment)
    (derivationExact : HEq (source.get slot).derivation derivation) :
    HEq (source.get slot)
      (CheckedRuleSystem.CheckedDerivation.mk judgment derivation) := by
  cases judgmentExact
  cases derivationExact
  rfl

def PremiseReferences.toList
    {presentation : ContextualPresentation}
    {source : List presentation.ruleSystem.CheckedDerivation}
    {judgments : List presentation.Judgment}
    {derivations : presentation.DerivationList judgments} :
    PremiseReferences presentation source derivations →
      List (PremiseReference presentation source)
  | .nil => []
  | .cons slot judgmentExact derivationExact remaining =>
      { judgment := _
        derivation := _
        slot := slot
        checkedExact :=
          checkedDerivationPairExact judgmentExact derivationExact } ::
        PremiseReferences.toList remaining

structure DerivationHistoryStep
    (presentation : ContextualPresentation)
    (source target : List presentation.ruleSystem.CheckedDerivation) : Type where
  rule : presentation.Rule
  premises : presentation.DerivationList
    (presentation.ruleSystem.premises rule)
  premiseReferences : PremiseReferences presentation source premises
  targetExact :
    target = source ++
      [⟨presentation.ruleSystem.conclusion rule,
        CheckedRuleSystem.Derivation.apply rule premises⟩]

def DerivationHistoryStep.checked
    {presentation : ContextualPresentation}
    {source target : List presentation.ruleSystem.CheckedDerivation}
    (step : DerivationHistoryStep presentation source target) :
    presentation.ruleSystem.CheckedDerivation :=
  ⟨presentation.ruleSystem.conclusion step.rule,
    CheckedRuleSystem.Derivation.apply step.rule step.premises⟩

def checkedDerivationRule
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {judgment : Judgment} : system.Derivation judgment → system.Rule
  | .apply rule _ => rule

def CheckedRuleSystem.CheckedDerivation.rule
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (checked : system.CheckedDerivation) : system.Rule :=
  checkedDerivationRule checked.derivation

theorem CheckedRuleSystem.CheckedDerivation.ruleExactOfHEq
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : system.CheckedDerivation}
    (exact : HEq left right) : left.rule = right.rule := by
  cases exact
  rfl

theorem CheckedRuleSystem.CheckedDerivation.ruleOfApply
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (rule : system.Rule)
    (premises : system.DerivationList (system.premises rule)) :
    (CheckedRuleSystem.CheckedDerivation.mk
      (system.conclusion rule)
      (CheckedRuleSystem.Derivation.apply rule premises)).rule = rule :=
  rfl

def appendLeftSlot {Carrier : Type} {initialSegment : List Carrier}
    (suffix : List Carrier) (slot : Fin initialSegment.length) :
    Fin (initialSegment ++ suffix).length :=
  match initialSegment with
  | [] => Fin.elim0 slot
  | _ :: remaining =>
      match slot with
      | ⟨0, _⟩ =>
          ⟨0, Nat.zero_lt_succ (remaining ++ suffix).length⟩
      | ⟨position + 1, bound⟩ =>
          Fin.succ (appendLeftSlot suffix
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

theorem appendLeftSlotGetExact
    {Carrier : Type} {initialSegment : List Carrier}
    (suffix : List Carrier) (slot : Fin initialSegment.length) :
    (initialSegment ++ suffix).get (appendLeftSlot suffix slot) =
      initialSegment.get slot := by
  induction initialSegment with
  | nil => exact Fin.elim0 slot
  | cons head remaining inductionHypothesis =>
      rcases slot with ⟨position, bound⟩
      cases position with
      | zero => rfl
      | succ position =>
          exact inductionHypothesis
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem appendLeftSlotVal
    {Carrier : Type} {initialSegment : List Carrier}
    (suffix : List Carrier) (slot : Fin initialSegment.length) :
    (appendLeftSlot suffix slot).val = slot.val := by
  induction initialSegment with
  | nil => exact Fin.elim0 slot
  | cons head remaining inductionHypothesis =>
      rcases slot with ⟨position, bound⟩
      cases position with
      | zero => rfl
      | succ position =>
          exact congrArg Nat.succ
            (inductionHypothesis
              ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

theorem snocLengthExact {Carrier : Type} (initial : List Carrier)
    (value : Carrier) :
    (initial ++ [value]).length = initial.length + 1 := by
  induction initial with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg Nat.succ inductionHypothesis

def snocLastSlot {Carrier : Type} (initial : List Carrier)
    (value : Carrier) : Fin (initial ++ [value]).length :=
  Fin.cast (snocLengthExact initial value).symm (Fin.last initial.length)

theorem snocLastSlotVal {Carrier : Type} (initial : List Carrier)
    (value : Carrier) : (snocLastSlot initial value).val = initial.length :=
  rfl

theorem snocLastSlotGetExact {Carrier : Type} (initial : List Carrier)
    (value : Carrier) :
    (initial ++ [value]).get (snocLastSlot initial value) = value := by
  induction initial with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact inductionHypothesis

theorem appendLeftSlot_lt_snocLastSlot
    {Carrier : Type} {initial : List Carrier}
    (value : Carrier) (slot : Fin initial.length) :
    (appendLeftSlot [value] slot).val <
      (snocLastSlot initial value).val := by
  rw [appendLeftSlotVal, snocLastSlotVal]
  exact slot.isLt

def finSnocSplit {Carrier : Type} (initial : List Carrier) (value : Carrier) :
    ExactTypeTransport
      (Fin (initial ++ [value]).length) (Fin initial.length ⊕ Unit) where
  forward := fun slot =>
    if bound : slot.val < initial.length then
      .inl ⟨slot.val, bound⟩
    else
      .inr ()
  backward := fun classified =>
    match classified with
    | .inl slot => appendLeftSlot [value] slot
    | .inr _ => snocLastSlot initial value
  forwardBackward := by
    intro slot
    by_cases bound : slot.val < initial.length
    next =>
      rw [dif_pos bound]
      apply Fin.ext
      exact appendLeftSlotVal [value] ⟨slot.val, bound⟩
    next =>
      rw [dif_neg bound]
      apply Fin.ext
      rw [snocLastSlotVal]
      have upper : slot.val ≤ initial.length := by
        apply Nat.le_of_lt_succ
        exact Nat.lt_of_lt_of_eq slot.isLt (snocLengthExact initial value)
      exact Nat.le_antisymm
        (Nat.le_of_not_gt bound)
        upper
  backwardForward := by
    intro classified
    cases classified with
    | inl slot =>
        have bound : (appendLeftSlot [value] slot).val < initial.length := by
          rw [appendLeftSlotVal]
          exact slot.isLt
        rw [dif_pos bound]
        apply congrArg Sum.inl
        apply Fin.ext
        exact appendLeftSlotVal [value] slot
    | inr witness =>
        cases witness
        rw [dif_neg (by rw [snocLastSlotVal]; exact Nat.lt_irrefl _)]

theorem finSnocSplitGetExact
    {Carrier : Type} (initial : List Carrier) (value : Carrier)
    (slot : Fin (initial ++ [value]).length) :
    match (finSnocSplit initial value).forward slot with
    | .inl old => HEq ((initial ++ [value]).get slot) (initial.get old)
    | .inr _ => HEq ((initial ++ [value]).get slot) value := by
  unfold finSnocSplit
  dsimp
  by_cases bound : slot.val < initial.length
  next =>
    rw [dif_pos bound]
    let old : Fin initial.length := ⟨slot.val, bound⟩
    have slotExact : appendLeftSlot [value] old = slot := by
      apply Fin.ext
      exact appendLeftSlotVal [value] old
    exact heq_of_eq
      ((congrArg (fun index => (initial ++ [value]).get index)
        slotExact.symm).trans (appendLeftSlotGetExact [value] old))
  next =>
    rw [dif_neg bound]
    have slotExact : snocLastSlot initial value = slot := by
      apply Fin.ext
      have upper : slot.val ≤ initial.length :=
        Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_eq slot.isLt (snocLengthExact initial value))
      exact Nat.le_antisymm
        (Nat.le_of_not_gt bound)
        upper
    exact heq_of_eq
      ((congrArg (fun index => (initial ++ [value]).get index)
        slotExact.symm).trans (snocLastSlotGetExact initial value))

def DerivationHistoryStep.embedSourceSlot
    {presentation : ContextualPresentation}
    {source target : List presentation.ruleSystem.CheckedDerivation}
    (step : DerivationHistoryStep presentation source target)
    (slot : Fin source.length) : Fin target.length :=
  Fin.cast (congrArg List.length step.targetExact).symm
    (appendLeftSlot [_] slot)

def DerivationHistoryStep.freshSlot
    {presentation : ContextualPresentation}
    {source target : List presentation.ruleSystem.CheckedDerivation}
    (step : DerivationHistoryStep presentation source target) :
    Fin target.length :=
  Fin.cast (congrArg List.length step.targetExact).symm
    (snocLastSlot source step.checked)

theorem DerivationHistoryStep.sourceSlotPrecedesFresh
    {presentation : ContextualPresentation}
    {source target : List presentation.ruleSystem.CheckedDerivation}
    (step : DerivationHistoryStep presentation source target)
    (slot : Fin source.length) :
    (step.embedSourceSlot slot).val < step.freshSlot.val := by
  rcases step with ⟨rule, premises, references, targetExact⟩
  subst target
  exact appendLeftSlot_lt_snocLastSlot
    ⟨presentation.ruleSystem.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩ slot

theorem DerivationHistoryStep.sourceReferencePrecedesFresh
    {presentation : ContextualPresentation}
    {source target : List presentation.ruleSystem.CheckedDerivation}
    (step : DerivationHistoryStep presentation source target)
    (reference : PremiseReference presentation source) :
    (step.embedSourceSlot reference.slot).val < step.freshSlot.val :=
  step.sourceSlotPrecedesFresh reference.slot

theorem DerivationHistoryStep.embedSourceSlotExact
    {presentation : ContextualPresentation}
    {source target : List presentation.ruleSystem.CheckedDerivation}
    (step : DerivationHistoryStep presentation source target)
    (slot : Fin source.length) :
    HEq (target.get (step.embedSourceSlot slot)) (source.get slot) := by
  rcases step with ⟨rule, premises, references, targetExact⟩
  subst target
  let checked : presentation.ruleSystem.CheckedDerivation :=
    ⟨presentation.ruleSystem.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩
  have exact := appendLeftSlotGetExact [checked] slot
  exact exact.rec HEq.rfl

def occurrenceSourceSlot
    {presentation : ContextualPresentation}
    {initial final : List presentation.ruleSystem.CheckedDerivation}
    {path : History (DerivationHistoryStep presentation) initial final} :
    (occurrence : History.Occurrence path) →
      Fin occurrence.locatedStep.source.length → Fin final.length
  | @History.Occurrence.last _ _ _ _ _ _ step =>
      DerivationHistoryStep.embedSourceSlot step
  | @History.Occurrence.earlier _ _ _ _ _ _ step earlier => fun slot =>
      DerivationHistoryStep.embedSourceSlot step
        (occurrenceSourceSlot earlier slot)

theorem occurrenceSourceSlotExact
    {presentation : ContextualPresentation}
    {initial final : List presentation.ruleSystem.CheckedDerivation}
    {path : History (DerivationHistoryStep presentation) initial final}
    (occurrence : History.Occurrence path)
    (slot : Fin occurrence.locatedStep.source.length) :
    HEq (final.get (occurrenceSourceSlot occurrence slot))
      (occurrence.locatedStep.source.get slot) := by
  exact History.Occurrence.rec
    (motive := fun
      {final : List presentation.ruleSystem.CheckedDerivation}
      (path : History (DerivationHistoryStep presentation) initial final)
      occurrence =>
      (slot : Fin occurrence.locatedStep.source.length) →
        HEq (final.get (occurrenceSourceSlot occurrence slot))
          (occurrence.locatedStep.source.get slot))
    (fun {_ _} {_} {step} slot =>
      DerivationHistoryStep.embedSourceSlotExact step slot)
    (fun {_ _} {_} {step} earlier inductionHypothesis slot =>
      (DerivationHistoryStep.embedSourceSlotExact step
        (occurrenceSourceSlot earlier slot)).trans
          (inductionHypothesis slot))
    occurrence slot

structure DerivationHistoryPrefix
    (presentation : ContextualPresentation) : Type where
  nodes : List presentation.ruleSystem.CheckedDerivation
  history : History (DerivationHistoryStep presentation) [] nodes
  occurrenceTransport : ExactTypeTransport
    (Fin nodes.length) (History.Occurrence history)
  nodeCheckedExact :
    (slot : Fin nodes.length) →
      let occurrence := occurrenceTransport.forward slot
      HEq occurrence.locatedStep.step.checked (nodes.get slot)

def emptyDerivationHistoryPrefix
    (presentation : ContextualPresentation) :
    DerivationHistoryPrefix presentation where
  nodes := []
  history := .root
  occurrenceTransport := {
    forward := fun slot => Fin.elim0 slot
    backward := fun occurrence => nomatch occurrence
    forwardBackward := fun slot => Fin.elim0 slot
    backwardForward := fun occurrence => nomatch occurrence
  }
  nodeCheckedExact := fun slot => Fin.elim0 slot

def extendDerivationHistoryPrefix
    {presentation : ContextualPresentation}
    (initial : DerivationHistoryPrefix presentation)
    (rule : presentation.Rule)
    (premises : presentation.DerivationList
      (presentation.ruleSystem.premises rule))
    (references : PremiseReferences presentation initial.nodes premises) :
    DerivationHistoryPrefix presentation := by
  let checked : presentation.ruleSystem.CheckedDerivation :=
    ⟨presentation.ruleSystem.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩
  let step : DerivationHistoryStep presentation initial.nodes
      (initial.nodes ++ [checked]) :=
    { rule := rule
      premises := premises
      premiseReferences := references
      targetExact := rfl }
  let slotSplit := finSnocSplit initial.nodes checked
  let occurrenceStep :=
    History.appendExactlyOneOccurrenceTransport initial.history
      (.single step)
  let occurrenceTransport :=
    ExactTypeTransport.compose slotSplit
      (ExactTypeTransport.compose initial.occurrenceTransport.sumUnit
        occurrenceStep)
  refine {
    nodes := initial.nodes ++ [checked]
    history := .extend initial.history step
    occurrenceTransport := occurrenceTransport
    nodeCheckedExact := ?_
  }
  intro slot
  have getExact := finSnocSplitGetExact initial.nodes checked slot
  cases splitExact : slotSplit.forward slot with
  | inl old =>
      change (finSnocSplit initial.nodes checked).forward slot = .inl old
        at splitExact
      rw [splitExact] at getExact
      have oldExact := initial.nodeCheckedExact old
      change HEq
        ((occurrenceTransport.forward slot).locatedStep.step.checked)
        ((initial.nodes ++ [checked]).get slot)
      simp only [occurrenceTransport, ExactTypeTransport.compose, slotSplit,
        ExactTypeTransport.sumUnit, occurrenceStep,
        History.appendExactlyOneOccurrenceTransport]
      rw [splitExact]
      exact oldExact.trans getExact.symm
  | inr fresh =>
      change (finSnocSplit initial.nodes checked).forward slot = .inr fresh
        at splitExact
      rw [splitExact] at getExact
      change HEq
        ((occurrenceTransport.forward slot).locatedStep.step.checked)
        ((initial.nodes ++ [checked]).get slot)
      simp only [occurrenceTransport, ExactTypeTransport.compose, slotSplit,
        ExactTypeTransport.sumUnit, occurrenceStep,
        History.appendExactlyOneOccurrenceTransport]
      rw [splitExact]
      exact getExact.symm

structure DerivationHistoryPrefixExtension
    {presentation : ContextualPresentation}
    (initial final : DerivationHistoryPrefix presentation) : Type where
  suffix : List presentation.ruleSystem.CheckedDerivation
  nodesExact : final.nodes = initial.nodes ++ suffix

namespace DerivationHistoryPrefixExtension

theorem appendNilExact {Carrier : Type} (values : List Carrier) :
    values ++ [] = values := by
  induction values with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg (List.cons head) inductionHypothesis

theorem appendAssociativeExact {Carrier : Type}
    (first second third : List Carrier) :
    (first ++ second) ++ third = first ++ (second ++ third) := by
  induction first with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg (List.cons head) inductionHypothesis

theorem listGetTransportExact
    {Carrier : Type} {left right : List Carrier}
    (exact : left = right) (slot : Fin left.length) :
    HEq (right.get (Fin.cast (congrArg List.length exact) slot))
      (left.get slot) := by
  cases exact
  rfl

def reflexive
    {presentation : ContextualPresentation}
    (initial : DerivationHistoryPrefix presentation) :
    DerivationHistoryPrefixExtension initial initial where
  suffix := []
  nodesExact := (appendNilExact initial.nodes).symm

def compose
    {presentation : ContextualPresentation}
    {first middle last : DerivationHistoryPrefix presentation}
    (left : DerivationHistoryPrefixExtension first middle)
    (right : DerivationHistoryPrefixExtension middle last) :
    DerivationHistoryPrefixExtension first last where
  suffix := left.suffix ++ right.suffix
  nodesExact :=
    right.nodesExact.trans
      ((congrArg (fun values => values ++ right.suffix)
        left.nodesExact).trans
          (appendAssociativeExact first.nodes left.suffix right.suffix))

def embedSlot
    {presentation : ContextualPresentation}
    {initial final : DerivationHistoryPrefix presentation}
    (extension : DerivationHistoryPrefixExtension initial final)
    (slot : Fin initial.nodes.length) : Fin final.nodes.length :=
  Fin.cast (congrArg List.length extension.nodesExact).symm
    (appendLeftSlot extension.suffix slot)

theorem embedSlotVal
    {presentation : ContextualPresentation}
    {initial final : DerivationHistoryPrefix presentation}
    (extension : DerivationHistoryPrefixExtension initial final)
    (slot : Fin initial.nodes.length) :
    (extension.embedSlot slot).val = slot.val := by
  rcases extension with ⟨suffix, nodesExact⟩
  exact appendLeftSlotVal suffix slot

theorem embedSlotExact
    {presentation : ContextualPresentation}
    {initial final : DerivationHistoryPrefix presentation}
    (extension : DerivationHistoryPrefixExtension initial final)
    (slot : Fin initial.nodes.length) :
    HEq (final.nodes.get (extension.embedSlot slot))
      (initial.nodes.get slot) := by
  rcases extension with ⟨suffix, nodesExact⟩
  exact
    (listGetTransportExact nodesExact.symm
      (appendLeftSlot suffix slot)).trans
        (heq_of_eq (appendLeftSlotGetExact suffix slot))

end DerivationHistoryPrefixExtension

def extendDerivationHistoryPrefixExtension
    {presentation : ContextualPresentation}
    (initial : DerivationHistoryPrefix presentation)
    (rule : presentation.Rule)
    (premises : presentation.DerivationList
      (presentation.ruleSystem.premises rule))
    (references : PremiseReferences presentation initial.nodes premises) :
    DerivationHistoryPrefixExtension initial
      (extendDerivationHistoryPrefix initial rule premises references) where
  suffix :=
    [⟨presentation.ruleSystem.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩]
  nodesExact := rfl

structure AppendedDerivation
    {presentation : ContextualPresentation}
    (initial : DerivationHistoryPrefix presentation)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) : Type where
  result : DerivationHistoryPrefix presentation
  extension : DerivationHistoryPrefixExtension initial result
  rootSlot : Fin result.nodes.length
  rootExact : HEq (result.nodes.get rootSlot)
    (CheckedRuleSystem.CheckedDerivation.mk judgment derivation)

structure AppendedDerivationList
    {presentation : ContextualPresentation}
    (initial : DerivationHistoryPrefix presentation)
    {judgments : List presentation.Judgment}
    (derivations : presentation.DerivationList judgments) : Type where
  result : DerivationHistoryPrefix presentation
  extension : DerivationHistoryPrefixExtension initial result
  references : PremiseReferences presentation result.nodes derivations

theorem checkedJudgmentExactOfHEq
    {presentation : ContextualPresentation}
    {left right : presentation.ruleSystem.CheckedDerivation}
    (exact : HEq left right) : left.judgment = right.judgment := by
  cases exact
  rfl

theorem checkedDerivationExactOfHEq
    {presentation : ContextualPresentation}
    {left right : presentation.ruleSystem.CheckedDerivation}
    (exact : HEq left right) : HEq left.derivation right.derivation := by
  cases exact
  rfl

mutual
  def appendDerivation
      {presentation : ContextualPresentation}
      (initial : DerivationHistoryPrefix presentation) :
      {judgment : presentation.Judgment} →
      (derivation : presentation.Derivation judgment) →
        AppendedDerivation initial derivation
    | _, .apply rule premises =>
        let appendedPremises := appendDerivationList initial premises
        let result :=
          extendDerivationHistoryPrefix appendedPremises.result rule premises
            appendedPremises.references
        let finalExtension :=
          extendDerivationHistoryPrefixExtension appendedPremises.result rule
            premises appendedPremises.references
        let rootSlot := snocLastSlot appendedPremises.result.nodes
          ⟨presentation.ruleSystem.conclusion rule,
            CheckedRuleSystem.Derivation.apply rule premises⟩
        { result := result
          extension := appendedPremises.extension.compose finalExtension
          rootSlot := rootSlot
          rootExact := heq_of_eq
            (snocLastSlotGetExact appendedPremises.result.nodes
              ⟨presentation.ruleSystem.conclusion rule,
                CheckedRuleSystem.Derivation.apply rule premises⟩) }

  def appendDerivationList
      {presentation : ContextualPresentation}
      (initial : DerivationHistoryPrefix presentation) :
      {judgments : List presentation.Judgment} →
      (derivations : presentation.DerivationList judgments) →
        AppendedDerivationList initial derivations
    | _, .nil =>
        { result := initial
          extension := .reflexive initial
          references := .nil }
    | _, .cons head tail =>
        let appendedHead := appendDerivation initial head
        let appendedTail := appendDerivationList appendedHead.result tail
        let headSlot :=
          appendedTail.extension.embedSlot appendedHead.rootSlot
        let headCheckedExact :=
          (appendedTail.extension.embedSlotExact
            appendedHead.rootSlot).trans appendedHead.rootExact
        { result := appendedTail.result
          extension :=
            appendedHead.extension.compose appendedTail.extension
          references :=
            .cons headSlot
              (checkedJudgmentExactOfHEq headCheckedExact)
              (checkedDerivationExactOfHEq headCheckedExact)
              appendedTail.references }
end

structure DerivationHistory
    (presentation : ContextualPresentation)
    {rootJudgment : presentation.Judgment}
    (rootDerivation : presentation.Derivation rootJudgment) : Type where
  nodes : List presentation.ruleSystem.CheckedDerivation
  history : History (DerivationHistoryStep presentation) [] nodes
  occurrenceTransport : ExactTypeTransport
    (Fin nodes.length) (History.Occurrence history)
  nodeCheckedExact :
    (slot : Fin nodes.length) →
      let occurrence := occurrenceTransport.forward slot
      HEq occurrence.locatedStep.step.checked (nodes.get slot)
  rootSlot : Fin nodes.length
  rootExact : HEq (nodes.get rootSlot)
    (CheckedRuleSystem.CheckedDerivation.mk
      (system := presentation.ruleSystem) rootJudgment rootDerivation)

def derivationHistory
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    (rootDerivation : presentation.Derivation rootJudgment) :
    DerivationHistory presentation rootDerivation := by
  let appended :=
    appendDerivation (emptyDerivationHistoryPrefix presentation) rootDerivation
  exact {
    nodes := appended.result.nodes
    history := appended.result.history
    occurrenceTransport := appended.result.occurrenceTransport
    nodeCheckedExact := appended.result.nodeCheckedExact
    rootSlot := appended.rootSlot
    rootExact := appended.rootExact
  }

namespace DerivationHistory

variable {presentation : ContextualPresentation}
  {rootJudgment : presentation.Judgment}
  {rootDerivation : presentation.Derivation rootJudgment}
  (history : DerivationHistory presentation rootDerivation)

abbrev DerivationNode : Type := Fin history.nodes.length

def nodeCount : Nat := history.nodes.length

def slotId (node : history.DerivationNode) : Fin history.nodeCount := node

theorem slotIdInjective : Function.Injective history.slotId := by
  intro left right exact
  exact exact

def nodeOccurrence (node : history.DerivationNode) :
    History.Occurrence history.history :=
  history.occurrenceTransport.forward node

def occurrenceNode (occurrence : History.Occurrence history.history) :
    history.DerivationNode :=
  history.occurrenceTransport.backward occurrence

theorem occurrenceNode_nodeOccurrence (node : history.DerivationNode) :
    history.occurrenceNode (history.nodeOccurrence node) = node :=
  history.occurrenceTransport.forwardBackward node

theorem nodeOccurrence_occurrenceNode
    (occurrence : History.Occurrence history.history) :
    history.nodeOccurrence (history.occurrenceNode occurrence) = occurrence :=
  history.occurrenceTransport.backwardForward occurrence

def nodeLocatedFormation (node : history.DerivationNode) :
    History.LocatedStep (DerivationHistoryStep presentation) :=
  (history.nodeOccurrence node).locatedStep

def nodeFormation (node : history.DerivationNode) :
    DerivationHistoryStep presentation
      (history.nodeOccurrence node).locatedStep.source
      (history.nodeOccurrence node).locatedStep.target :=
  (history.nodeLocatedFormation node).step

def nodeRule (node : history.DerivationNode) : presentation.Rule :=
  (history.nodeFormation node).rule

def nodeJudgment (node : history.DerivationNode) : presentation.Judgment :=
  presentation.ruleSystem.conclusion (history.nodeRule node)

def nodeDerivation (node : history.DerivationNode) :
    presentation.Derivation (history.nodeJudgment node) :=
  CheckedRuleSystem.Derivation.apply
    (history.nodeRule node) (history.nodeFormation node).premises

def nodeChecked (node : history.DerivationNode) :
    presentation.ruleSystem.CheckedDerivation :=
  ⟨history.nodeJudgment node, history.nodeDerivation node⟩

theorem nodeChecked_exact (node : history.DerivationNode) :
    HEq (history.nodeChecked node) (history.nodes.get node) :=
  history.nodeCheckedExact node

theorem nodeRule_eq_checkedRule (node : history.DerivationNode) :
    history.nodeRule node = (history.nodeChecked node).rule :=
  rfl

theorem nodeRuleExactOfCheckedExact
    (node : history.DerivationNode)
    (rule : presentation.Rule)
    (premises : presentation.DerivationList
      (presentation.ruleSystem.premises rule))
    (exact : HEq (history.nodes.get node)
      (CheckedRuleSystem.CheckedDerivation.mk
        (presentation.ruleSystem.conclusion rule)
        (CheckedRuleSystem.Derivation.apply rule premises))) :
    history.nodeRule node = rule := by
  have checkedExact := (history.nodeChecked_exact node).trans exact
  calc
    history.nodeRule node = (history.nodeChecked node).rule :=
      history.nodeRule_eq_checkedRule node
    _ = (CheckedRuleSystem.CheckedDerivation.mk
          (presentation.ruleSystem.conclusion rule)
          (CheckedRuleSystem.Derivation.apply rule premises)).rule :=
      CheckedRuleSystem.CheckedDerivation.ruleExactOfHEq checkedExact
    _ = rule :=
      CheckedRuleSystem.CheckedDerivation.ruleOfApply rule premises

theorem rootNodeExact :
    HEq (history.nodeChecked history.rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk rootJudgment rootDerivation) := by
  exact (history.nodeChecked_exact history.rootSlot).trans history.rootExact

structure StoredFormationReceipt : Type where
  private mk ::
  node : history.DerivationNode
  slotId : Fin history.nodeCount
  slotIdExact : slotId = history.slotId node
  occurrence : History.Occurrence history.history
  occurrenceExact : occurrence = history.nodeOccurrence node
  rule : presentation.Rule
  ruleExact : rule = history.nodeRule node

namespace StoredFormationReceipt

def formation (receipt : history.StoredFormationReceipt) :
    History.LocatedStep (DerivationHistoryStep presentation) :=
  receipt.occurrence.locatedStep

def checked (receipt : history.StoredFormationReceipt) :
    presentation.ruleSystem.CheckedDerivation :=
  (receipt.formation history).step.checked

def derivation (receipt : history.StoredFormationReceipt) :
    presentation.Derivation (receipt.checked history).judgment :=
  (receipt.checked history).derivation

theorem formationExact (receipt : history.StoredFormationReceipt) :
    receipt.formation history =
      history.nodeLocatedFormation receipt.node :=
  congrArg History.Occurrence.locatedStep receipt.occurrenceExact

theorem formationRuleExact (receipt : history.StoredFormationReceipt) :
    (receipt.formation history).step.rule = receipt.rule := by
  rw [receipt.formationExact history]
  exact receipt.ruleExact.symm

theorem checkedExact (receipt : history.StoredFormationReceipt) :
    receipt.checked history = history.nodeChecked receipt.node :=
  congrArg
    (fun located : History.LocatedStep
        (DerivationHistoryStep presentation) => located.step.checked)
    (receipt.formationExact history)

theorem derivationExact (receipt : history.StoredFormationReceipt) :
    HEq (receipt.derivation history)
      (history.nodeDerivation receipt.node) := by
  exact checkedDerivationExactOfHEq
    (heq_of_eq (receipt.checkedExact history))

end StoredFormationReceipt

def storedFormationReceipt (node : history.DerivationNode) :
    history.StoredFormationReceipt :=
  { node := node
    slotId := history.slotId node
    slotIdExact := rfl
    occurrence := history.nodeOccurrence node
    occurrenceExact := rfl
    rule := history.nodeRule node
    ruleExact := rfl }

theorem storedFormationReceipt_nodeExact (node : history.DerivationNode) :
    (history.storedFormationReceipt node).node = node :=
  rfl

end DerivationHistory

/- AXIOM_AUDIT_BEGIN -/
#print axioms PremiseReferences
#print axioms PremiseReference
#print axioms checkedDerivationPairExact
#print axioms PremiseReferences.toList
#print axioms DerivationHistoryStep
#print axioms DerivationHistoryStep.checked
#print axioms checkedDerivationRule
#print axioms CheckedRuleSystem.CheckedDerivation.rule
#print axioms CheckedRuleSystem.CheckedDerivation.ruleExactOfHEq
#print axioms CheckedRuleSystem.CheckedDerivation.ruleOfApply
#print axioms appendLeftSlot
#print axioms appendLeftSlotGetExact
#print axioms appendLeftSlotVal
#print axioms snocLengthExact
#print axioms snocLastSlot
#print axioms snocLastSlotVal
#print axioms snocLastSlotGetExact
#print axioms appendLeftSlot_lt_snocLastSlot
#print axioms finSnocSplit
#print axioms finSnocSplitGetExact
#print axioms DerivationHistoryStep.embedSourceSlot
#print axioms DerivationHistoryStep.freshSlot
#print axioms DerivationHistoryStep.sourceSlotPrecedesFresh
#print axioms DerivationHistoryStep.sourceReferencePrecedesFresh
#print axioms DerivationHistoryStep.embedSourceSlotExact
#print axioms occurrenceSourceSlot
#print axioms occurrenceSourceSlotExact
#print axioms DerivationHistoryPrefix
#print axioms emptyDerivationHistoryPrefix
#print axioms extendDerivationHistoryPrefix
#print axioms DerivationHistoryPrefixExtension
#print axioms DerivationHistoryPrefixExtension.appendNilExact
#print axioms DerivationHistoryPrefixExtension.appendAssociativeExact
#print axioms DerivationHistoryPrefixExtension.listGetTransportExact
#print axioms DerivationHistoryPrefixExtension.reflexive
#print axioms DerivationHistoryPrefixExtension.compose
#print axioms DerivationHistoryPrefixExtension.embedSlot
#print axioms DerivationHistoryPrefixExtension.embedSlotVal
#print axioms DerivationHistoryPrefixExtension.embedSlotExact
#print axioms extendDerivationHistoryPrefixExtension
#print axioms AppendedDerivation
#print axioms AppendedDerivationList
#print axioms checkedJudgmentExactOfHEq
#print axioms checkedDerivationExactOfHEq
#print axioms appendDerivation
#print axioms appendDerivationList
#print axioms DerivationHistory
#print axioms derivationHistory
#print axioms DerivationHistory.DerivationNode
#print axioms DerivationHistory.nodeCount
#print axioms DerivationHistory.slotId
#print axioms DerivationHistory.slotIdInjective
#print axioms DerivationHistory.nodeOccurrence
#print axioms DerivationHistory.occurrenceNode
#print axioms DerivationHistory.occurrenceNode_nodeOccurrence
#print axioms DerivationHistory.nodeOccurrence_occurrenceNode
#print axioms DerivationHistory.nodeLocatedFormation
#print axioms DerivationHistory.nodeFormation
#print axioms DerivationHistory.nodeRule
#print axioms DerivationHistory.nodeJudgment
#print axioms DerivationHistory.nodeDerivation
#print axioms DerivationHistory.nodeChecked
#print axioms DerivationHistory.nodeChecked_exact
#print axioms DerivationHistory.nodeRule_eq_checkedRule
#print axioms DerivationHistory.nodeRuleExactOfCheckedExact
#print axioms DerivationHistory.rootNodeExact
#print axioms DerivationHistory.StoredFormationReceipt
#print axioms DerivationHistory.StoredFormationReceipt.formation
#print axioms DerivationHistory.StoredFormationReceipt.checked
#print axioms DerivationHistory.StoredFormationReceipt.derivation
#print axioms DerivationHistory.StoredFormationReceipt.formationExact
#print axioms DerivationHistory.StoredFormationReceipt.formationRuleExact
#print axioms DerivationHistory.StoredFormationReceipt.checkedExact
#print axioms DerivationHistory.StoredFormationReceipt.derivationExact
#print axioms DerivationHistory.storedFormationReceipt
#print axioms DerivationHistory.storedFormationReceipt_nodeExact
/- AXIOM_AUDIT_END -/
