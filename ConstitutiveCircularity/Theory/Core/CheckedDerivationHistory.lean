import ConstitutiveCircularity.Theory.Core.TheoryMorphism
import ConstitutiveCircularity.Foundation.FiniteOccurrencePersistence

/-!
# Generic exact postfix histories of checked derivations

The bridge retains one checked derivation tree as one postfix generated
history.  Every rule application contributes one fresh occurrence.  Premise
references point into the already produced prefix, and stored formation
receipts are calculated views of the same history.
-/

open StrongPerimetralTurning

namespace ConstitutiveSearch
namespace TheoryCore

inductive CheckedPremiseReferences
    {Judgment : Type} (system : CheckedRuleSystem Judgment)
    (source : List system.CheckedDerivation) :
    {judgments : List Judgment} →
      system.DerivationList judgments → Type
  | nil : CheckedPremiseReferences system source
      (CheckedRuleSystem.DerivationList.nil (system := system))
  | cons
      {headJudgment : Judgment}
      {tailJudgments : List Judgment}
      {head : system.Derivation headJudgment}
      {tail : system.DerivationList tailJudgments}
      (slot : Fin source.length)
      (judgmentExact : (source.get slot).judgment = headJudgment)
      (derivationExact : HEq (source.get slot).derivation head)
      (remaining : CheckedPremiseReferences system source tail) :
      CheckedPremiseReferences system source (.cons head tail)

structure CheckedPremiseReference
    {Judgment : Type} (system : CheckedRuleSystem Judgment)
    (source : List system.CheckedDerivation) : Type where
  judgment : Judgment
  derivation : system.Derivation judgment
  slot : Fin source.length
  checkedExact : HEq (source.get slot)
    (CheckedRuleSystem.CheckedDerivation.mk judgment derivation)

theorem checkedDerivationPairExact
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {judgment : Judgment}
    {source : List system.CheckedDerivation}
    {derivation : system.Derivation judgment}
    {slot : Fin source.length}
    (judgmentExact : (source.get slot).judgment = judgment)
    (derivationExact : HEq (source.get slot).derivation derivation) :
    HEq (source.get slot)
      (CheckedRuleSystem.CheckedDerivation.mk judgment derivation) := by
  cases judgmentExact
  cases derivationExact
  rfl

def CheckedPremiseReferences.toList
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {source : List system.CheckedDerivation}
    {judgments : List Judgment}
    {derivations : system.DerivationList judgments} :
    CheckedPremiseReferences system source derivations →
      List (CheckedPremiseReference system source)
  | .nil => []
  | .cons slot judgmentExact derivationExact remaining =>
      { judgment := _
        derivation := _
        slot := slot
        checkedExact :=
          checkedDerivationPairExact judgmentExact derivationExact } ::
        CheckedPremiseReferences.toList remaining

structure CheckedDerivationHistoryStep
    {Judgment : Type} (system : CheckedRuleSystem Judgment)
    (source target : List system.CheckedDerivation) : Type where
  rule : system.Rule
  premises : system.DerivationList
    (system.premises rule)
  premiseReferences : CheckedPremiseReferences system source premises
  targetExact :
    target = source ++
      [⟨system.conclusion rule,
        CheckedRuleSystem.Derivation.apply rule premises⟩]

def CheckedDerivationHistoryStep.checked
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {source target : List system.CheckedDerivation}
    (step : CheckedDerivationHistoryStep system source target) :
    system.CheckedDerivation :=
  ⟨system.conclusion step.rule,
    CheckedRuleSystem.Derivation.apply step.rule step.premises⟩

def checkedDerivationRule
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {judgment : Judgment} : system.Derivation judgment → system.Rule
  | .apply rule _ => rule

def checkedDerivationRuleView
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (checked : system.CheckedDerivation) : system.Rule :=
  checkedDerivationRule checked.derivation

theorem checkedDerivationRuleViewExactOfHEq
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : system.CheckedDerivation}
    (exact : HEq left right) :
    checkedDerivationRuleView left = checkedDerivationRuleView right := by
  cases exact
  rfl

theorem checkedDerivationRuleViewOfApply
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (rule : system.Rule)
    (premises : system.DerivationList (system.premises rule)) :
    checkedDerivationRuleView
      (CheckedRuleSystem.CheckedDerivation.mk
        (system.conclusion rule)
        (CheckedRuleSystem.Derivation.apply rule premises)) = rule :=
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

def CheckedDerivationHistoryStep.embedSourceSlot
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {source target : List system.CheckedDerivation}
    (step : CheckedDerivationHistoryStep system source target)
    (slot : Fin source.length) : Fin target.length :=
  Fin.cast (congrArg List.length step.targetExact).symm
    (appendLeftSlot [_] slot)

def CheckedDerivationHistoryStep.freshSlot
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {source target : List system.CheckedDerivation}
    (step : CheckedDerivationHistoryStep system source target) :
    Fin target.length :=
  Fin.cast (congrArg List.length step.targetExact).symm
    (snocLastSlot source step.checked)

theorem CheckedDerivationHistoryStep.sourceSlotPrecedesFresh
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {source target : List system.CheckedDerivation}
    (step : CheckedDerivationHistoryStep system source target)
    (slot : Fin source.length) :
    (step.embedSourceSlot slot).val < step.freshSlot.val := by
  rcases step with ⟨rule, premises, references, targetExact⟩
  subst target
  exact appendLeftSlot_lt_snocLastSlot
    ⟨system.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩ slot

theorem CheckedDerivationHistoryStep.sourceReferencePrecedesFresh
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {source target : List system.CheckedDerivation}
    (step : CheckedDerivationHistoryStep system source target)
    (reference : CheckedPremiseReference system source) :
    (step.embedSourceSlot reference.slot).val < step.freshSlot.val :=
  step.sourceSlotPrecedesFresh reference.slot

theorem CheckedDerivationHistoryStep.embedSourceSlotExact
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {source target : List system.CheckedDerivation}
    (step : CheckedDerivationHistoryStep system source target)
    (slot : Fin source.length) :
    HEq (target.get (step.embedSourceSlot slot)) (source.get slot) := by
  rcases step with ⟨rule, premises, references, targetExact⟩
  subst target
  let checked : system.CheckedDerivation :=
    ⟨system.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩
  have exact := appendLeftSlotGetExact [checked] slot
  exact exact.rec HEq.rfl

def occurrenceSourceSlot
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {initial final : List system.CheckedDerivation}
    {path : History (CheckedDerivationHistoryStep system) initial final} :
    (occurrence : History.Occurrence path) →
      Fin occurrence.locatedStep.source.length → Fin final.length
  | @History.Occurrence.last _ _ _ _ _ _ step =>
      CheckedDerivationHistoryStep.embedSourceSlot step
  | @History.Occurrence.earlier _ _ _ _ _ _ step earlier => fun slot =>
      CheckedDerivationHistoryStep.embedSourceSlot step
        (occurrenceSourceSlot earlier slot)

theorem occurrenceSourceSlotExact
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {initial final : List system.CheckedDerivation}
    {path : History (CheckedDerivationHistoryStep system) initial final}
    (occurrence : History.Occurrence path)
    (slot : Fin occurrence.locatedStep.source.length) :
    HEq (final.get (occurrenceSourceSlot occurrence slot))
      (occurrence.locatedStep.source.get slot) := by
  exact History.Occurrence.rec
    (motive := fun
      {final : List system.CheckedDerivation}
      (path : History (CheckedDerivationHistoryStep system) initial final)
      occurrence =>
      (slot : Fin occurrence.locatedStep.source.length) →
        HEq (final.get (occurrenceSourceSlot occurrence slot))
          (occurrence.locatedStep.source.get slot))
    (fun {_ _} {_} {step} slot =>
      CheckedDerivationHistoryStep.embedSourceSlotExact step slot)
    (fun {_ _} {_} {step} earlier inductionHypothesis slot =>
      (CheckedDerivationHistoryStep.embedSourceSlotExact step
        (occurrenceSourceSlot earlier slot)).trans
          (inductionHypothesis slot))
    occurrence slot

structure CheckedDerivationHistoryPrefix
    {Judgment : Type} (system : CheckedRuleSystem Judgment) : Type where
  nodes : List system.CheckedDerivation
  history : History (CheckedDerivationHistoryStep system) [] nodes
  occurrenceTransport : ExactTypeTransport
    (Fin nodes.length) (History.Occurrence history)
  nodeCheckedExact :
    (slot : Fin nodes.length) →
      let occurrence := occurrenceTransport.forward slot
      HEq occurrence.locatedStep.step.checked (nodes.get slot)

def emptyCheckedDerivationHistoryPrefix
    {Judgment : Type} (system : CheckedRuleSystem Judgment) :
    CheckedDerivationHistoryPrefix system where
  nodes := []
  history := .root
  occurrenceTransport := {
    forward := fun slot => Fin.elim0 slot
    backward := fun occurrence => nomatch occurrence
    forwardBackward := fun slot => Fin.elim0 slot
    backwardForward := fun occurrence => nomatch occurrence
  }
  nodeCheckedExact := fun slot => Fin.elim0 slot

def extendCheckedDerivationHistoryPrefix
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (initial : CheckedDerivationHistoryPrefix system)
    (rule : system.Rule)
    (premises : system.DerivationList
      (system.premises rule))
    (references : CheckedPremiseReferences system initial.nodes premises) :
    CheckedDerivationHistoryPrefix system := by
  let checked : system.CheckedDerivation :=
    ⟨system.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩
  let step : CheckedDerivationHistoryStep system initial.nodes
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

structure CheckedDerivationHistoryPrefixExtension
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (initial final : CheckedDerivationHistoryPrefix system) : Type where
  suffix : List system.CheckedDerivation
  nodesExact : final.nodes = initial.nodes ++ suffix

namespace CheckedDerivationHistoryPrefixExtension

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
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (initial : CheckedDerivationHistoryPrefix system) :
    CheckedDerivationHistoryPrefixExtension initial initial where
  suffix := []
  nodesExact := (appendNilExact initial.nodes).symm

def compose
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {first middle last : CheckedDerivationHistoryPrefix system}
    (left : CheckedDerivationHistoryPrefixExtension first middle)
    (right : CheckedDerivationHistoryPrefixExtension middle last) :
    CheckedDerivationHistoryPrefixExtension first last where
  suffix := left.suffix ++ right.suffix
  nodesExact :=
    right.nodesExact.trans
      ((congrArg (fun values => values ++ right.suffix)
        left.nodesExact).trans
          (appendAssociativeExact first.nodes left.suffix right.suffix))

def embedSlot
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {initial final : CheckedDerivationHistoryPrefix system}
    (extension : CheckedDerivationHistoryPrefixExtension initial final)
    (slot : Fin initial.nodes.length) : Fin final.nodes.length :=
  Fin.cast (congrArg List.length extension.nodesExact).symm
    (appendLeftSlot extension.suffix slot)

theorem embedSlotVal
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {initial final : CheckedDerivationHistoryPrefix system}
    (extension : CheckedDerivationHistoryPrefixExtension initial final)
    (slot : Fin initial.nodes.length) :
    (extension.embedSlot slot).val = slot.val := by
  rcases extension with ⟨suffix, nodesExact⟩
  exact appendLeftSlotVal suffix slot

theorem embedSlotExact
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {initial final : CheckedDerivationHistoryPrefix system}
    (extension : CheckedDerivationHistoryPrefixExtension initial final)
    (slot : Fin initial.nodes.length) :
    HEq (final.nodes.get (extension.embedSlot slot))
      (initial.nodes.get slot) := by
  rcases extension with ⟨suffix, nodesExact⟩
  exact
    (listGetTransportExact nodesExact.symm
      (appendLeftSlot suffix slot)).trans
        (heq_of_eq (appendLeftSlotGetExact suffix slot))

end CheckedDerivationHistoryPrefixExtension

def extendCheckedDerivationHistoryPrefixExtension
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (initial : CheckedDerivationHistoryPrefix system)
    (rule : system.Rule)
    (premises : system.DerivationList
      (system.premises rule))
    (references : CheckedPremiseReferences system initial.nodes premises) :
    CheckedDerivationHistoryPrefixExtension initial
      (extendCheckedDerivationHistoryPrefix initial rule premises references) where
  suffix :=
    [⟨system.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩]
  nodesExact := rfl

structure CheckedAppendedDerivation
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (initial : CheckedDerivationHistoryPrefix system)
    {judgment : Judgment}
    (derivation : system.Derivation judgment) : Type where
  result : CheckedDerivationHistoryPrefix system
  extension : CheckedDerivationHistoryPrefixExtension initial result
  rootSlot : Fin result.nodes.length
  rootExact : HEq (result.nodes.get rootSlot)
    (CheckedRuleSystem.CheckedDerivation.mk judgment derivation)

structure CheckedAppendedDerivationList
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (initial : CheckedDerivationHistoryPrefix system)
    {judgments : List Judgment}
    (derivations : system.DerivationList judgments) : Type where
  result : CheckedDerivationHistoryPrefix system
  extension : CheckedDerivationHistoryPrefixExtension initial result
  references : CheckedPremiseReferences system result.nodes derivations

theorem checkedJudgmentExactOfHEq
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : system.CheckedDerivation}
    (exact : HEq left right) : left.judgment = right.judgment := by
  cases exact
  rfl

theorem checkedDerivationExactOfHEq
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {left right : system.CheckedDerivation}
    (exact : HEq left right) : HEq left.derivation right.derivation := by
  cases exact
  rfl

mutual
  def appendDerivation
      {Judgment : Type} {system : CheckedRuleSystem Judgment}
      (initial : CheckedDerivationHistoryPrefix system) :
      {judgment : Judgment} →
      (derivation : system.Derivation judgment) →
        CheckedAppendedDerivation initial derivation
    | _, .apply rule premises =>
        let appendedPremises := appendDerivationList initial premises
        let result :=
          extendCheckedDerivationHistoryPrefix appendedPremises.result rule premises
            appendedPremises.references
        let finalExtension :=
          extendCheckedDerivationHistoryPrefixExtension appendedPremises.result rule
            premises appendedPremises.references
        let rootSlot := snocLastSlot appendedPremises.result.nodes
          ⟨system.conclusion rule,
            CheckedRuleSystem.Derivation.apply rule premises⟩
        { result := result
          extension := appendedPremises.extension.compose finalExtension
          rootSlot := rootSlot
          rootExact := heq_of_eq
            (snocLastSlotGetExact appendedPremises.result.nodes
              ⟨system.conclusion rule,
                CheckedRuleSystem.Derivation.apply rule premises⟩) }

  def appendDerivationList
      {Judgment : Type} {system : CheckedRuleSystem Judgment}
      (initial : CheckedDerivationHistoryPrefix system) :
      {judgments : List Judgment} →
      (derivations : system.DerivationList judgments) →
        CheckedAppendedDerivationList initial derivations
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

structure CheckedDerivationHistory
    {Judgment : Type} (system : CheckedRuleSystem Judgment)
    {rootJudgment : Judgment}
    (rootDerivation : system.Derivation rootJudgment) : Type where
  nodes : List system.CheckedDerivation
  history : History (CheckedDerivationHistoryStep system) [] nodes
  occurrenceTransport : ExactTypeTransport
    (Fin nodes.length) (History.Occurrence history)
  nodeCheckedExact :
    (slot : Fin nodes.length) →
      let occurrence := occurrenceTransport.forward slot
      HEq occurrence.locatedStep.step.checked (nodes.get slot)
  rootSlot : Fin nodes.length
  rootExact : HEq (nodes.get rootSlot)
    (CheckedRuleSystem.CheckedDerivation.mk
      (system := system) rootJudgment rootDerivation)

def checkedDerivationHistory
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    {rootJudgment : Judgment}
    (rootDerivation : system.Derivation rootJudgment) :
    CheckedDerivationHistory system rootDerivation := by
  let appended :=
    appendDerivation (emptyCheckedDerivationHistoryPrefix system) rootDerivation
  exact {
    nodes := appended.result.nodes
    history := appended.result.history
    occurrenceTransport := appended.result.occurrenceTransport
    nodeCheckedExact := appended.result.nodeCheckedExact
    rootSlot := appended.rootSlot
    rootExact := appended.rootExact
  }

namespace CheckedDerivationHistory

variable {Judgment : Type} {system : CheckedRuleSystem Judgment}
  {rootJudgment : Judgment}
  {rootDerivation : system.Derivation rootJudgment}
  (history : CheckedDerivationHistory system rootDerivation)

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
    History.LocatedStep (CheckedDerivationHistoryStep system) :=
  (history.nodeOccurrence node).locatedStep

def nodeFormation (node : history.DerivationNode) :
    CheckedDerivationHistoryStep system
      (history.nodeOccurrence node).locatedStep.source
      (history.nodeOccurrence node).locatedStep.target :=
  (history.nodeLocatedFormation node).step

def nodeRule (node : history.DerivationNode) : system.Rule :=
  (history.nodeFormation node).rule

def nodeJudgment (node : history.DerivationNode) : Judgment :=
  system.conclusion (history.nodeRule node)

def nodeDerivation (node : history.DerivationNode) :
    system.Derivation (history.nodeJudgment node) :=
  CheckedRuleSystem.Derivation.apply
    (history.nodeRule node) (history.nodeFormation node).premises

def nodeChecked (node : history.DerivationNode) :
    system.CheckedDerivation :=
  ⟨history.nodeJudgment node, history.nodeDerivation node⟩

theorem nodeChecked_exact (node : history.DerivationNode) :
    HEq (history.nodeChecked node) (history.nodes.get node) :=
  history.nodeCheckedExact node

theorem nodeRule_eq_checkedRule (node : history.DerivationNode) :
    history.nodeRule node =
      checkedDerivationRuleView (history.nodeChecked node) :=
  rfl

theorem nodeRuleExactOfCheckedExact
    (node : history.DerivationNode)
    (rule : system.Rule)
    (premises : system.DerivationList
      (system.premises rule))
    (exact : HEq (history.nodes.get node)
      (CheckedRuleSystem.CheckedDerivation.mk
        (system.conclusion rule)
        (CheckedRuleSystem.Derivation.apply rule premises))) :
    history.nodeRule node = rule := by
  have checkedExact := (history.nodeChecked_exact node).trans exact
  calc
    history.nodeRule node =
        checkedDerivationRuleView (history.nodeChecked node) :=
      history.nodeRule_eq_checkedRule node
    _ = checkedDerivationRuleView
          (CheckedRuleSystem.CheckedDerivation.mk
            (system.conclusion rule)
            (CheckedRuleSystem.Derivation.apply rule premises)) :=
      checkedDerivationRuleViewExactOfHEq checkedExact
    _ = rule :=
      checkedDerivationRuleViewOfApply rule premises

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
  rule : system.Rule
  ruleExact : rule = history.nodeRule node

namespace StoredFormationReceipt

def formation (receipt : history.StoredFormationReceipt) :
    History.LocatedStep (CheckedDerivationHistoryStep system) :=
  receipt.occurrence.locatedStep

def checked (receipt : history.StoredFormationReceipt) :
    system.CheckedDerivation :=
  (receipt.formation history).step.checked

def derivation (receipt : history.StoredFormationReceipt) :
    system.Derivation (receipt.checked history).judgment :=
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
        (CheckedDerivationHistoryStep system) => located.step.checked)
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

end CheckedDerivationHistory

/-! ## Exact transport of a produced dependency presentation

This transport deliberately consumes an already produced source history.  It
maps its stored node list and reuses every stored premise slot.  It is not a
second execution of `checkedDerivationHistory` on the final judgment.
-/

def mappedCheckedDerivationHistoryNodes
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {rootJudgment : SourceJudgment}
    {rootDerivation : Source.Derivation rootJudgment}
    (history : CheckedDerivationHistory Source rootDerivation) :
    List Target.CheckedDerivation :=
  history.nodes.map morphism.mapCheckedDerivation

theorem listMapLengthExact
    {SourceCarrier TargetCarrier : Type}
    (values : List SourceCarrier)
    (mapValue : SourceCarrier → TargetCarrier) :
    (values.map mapValue).length = values.length := by
  induction values with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg Nat.succ inductionHypothesis

theorem listGetMapExact
    {SourceCarrier TargetCarrier : Type}
    (values : List SourceCarrier)
    (mapValue : SourceCarrier → TargetCarrier)
    (slot : Fin values.length) :
    (values.map mapValue).get
        (Fin.cast (listMapLengthExact values mapValue).symm slot) =
      mapValue (values.get slot) := by
  induction values with
  | nil => exact Fin.elim0 slot
  | cons head tail inductionHypothesis =>
      rcases slot with ⟨position, bound⟩
      cases position with
      | zero => rfl
      | succ position =>
          exact inductionHypothesis
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem mapCheckedDerivationHEq
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {left right : Source.CheckedDerivation}
    (exact : HEq left right) :
    HEq (morphism.mapCheckedDerivation left)
      (morphism.mapCheckedDerivation right) := by
  cases exact
  rfl

def mappedCheckedDerivationHistorySlot
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {rootJudgment : SourceJudgment}
    {rootDerivation : Source.Derivation rootJudgment}
    (history : CheckedDerivationHistory Source rootDerivation)
    (slot : Fin history.nodes.length) :
    Fin (mappedCheckedDerivationHistoryNodes morphism history).length :=
  Fin.cast
    (listMapLengthExact history.nodes morphism.mapCheckedDerivation).symm
    slot

theorem mappedCheckedDerivationHistorySlot_val
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {rootJudgment : SourceJudgment}
    {rootDerivation : Source.Derivation rootJudgment}
    (history : CheckedDerivationHistory Source rootDerivation)
    (slot : Fin history.nodes.length) :
    (mappedCheckedDerivationHistorySlot morphism history slot).val = slot.val :=
  rfl

theorem mappedCheckedDerivationHistorySlot_exact
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {rootJudgment : SourceJudgment}
    {rootDerivation : Source.Derivation rootJudgment}
    (history : CheckedDerivationHistory Source rootDerivation)
    (slot : Fin history.nodes.length) :
    (mappedCheckedDerivationHistoryNodes morphism history).get
        (mappedCheckedDerivationHistorySlot morphism history slot) =
      morphism.mapCheckedDerivation (history.nodes.get slot) := by
  exact listGetMapExact history.nodes morphism.mapCheckedDerivation slot

structure MappedCheckedDerivationHistory
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {rootJudgment : SourceJudgment}
    {rootDerivation : Source.Derivation rootJudgment}
    (source : CheckedDerivationHistory Source rootDerivation) : Type where
  nodes : List Target.CheckedDerivation
  nodesExact : nodes = mappedCheckedDerivationHistoryNodes morphism source
  rootSlot : Fin nodes.length
  rootExact : HEq (nodes.get rootSlot)
    (CheckedRuleSystem.CheckedDerivation.mk
      (morphism.mapJudgment rootJudgment)
      (morphism.mapDerivation rootDerivation))

def mapCheckedDerivationHistory
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {rootJudgment : SourceJudgment}
    {rootDerivation : Source.Derivation rootJudgment}
    (source : CheckedDerivationHistory Source rootDerivation) :
    MappedCheckedDerivationHistory morphism source where
  nodes := mappedCheckedDerivationHistoryNodes morphism source
  nodesExact := rfl
  rootSlot := mappedCheckedDerivationHistorySlot morphism source source.rootSlot
  rootExact := by
    rw [mappedCheckedDerivationHistorySlot_exact]
    exact mapCheckedDerivationHEq morphism source.rootExact

theorem mapCheckedDerivationHistory_rootExact
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {rootJudgment : SourceJudgment}
    {rootDerivation : Source.Derivation rootJudgment}
    (source : CheckedDerivationHistory Source rootDerivation) :
    HEq
      ((mapCheckedDerivationHistory morphism source).nodes.get
        (mapCheckedDerivationHistory morphism source).rootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (morphism.mapJudgment rootJudgment)
        (morphism.mapDerivation rootDerivation)) :=
  (mapCheckedDerivationHistory morphism source).rootExact

def mapCheckedPremiseReference
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {source : List Source.CheckedDerivation}
    (reference : CheckedPremiseReference Source source) :
    CheckedPremiseReference Target
      (source.map morphism.mapCheckedDerivation) where
  judgment := morphism.mapJudgment reference.judgment
  derivation := morphism.mapDerivation reference.derivation
  slot := Fin.cast
    (listMapLengthExact source morphism.mapCheckedDerivation).symm
    reference.slot
  checkedExact := by
    rw [listGetMapExact]
    exact mapCheckedDerivationHEq morphism reference.checkedExact

theorem mapCheckedDerivationHistory_premiseReferenceExact
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    {source : List Source.CheckedDerivation}
    (reference : CheckedPremiseReference Source source) :
    HEq
      ((source.map morphism.mapCheckedDerivation).get
        (mapCheckedPremiseReference morphism reference).slot)
      (CheckedRuleSystem.CheckedDerivation.mk
        (morphism.mapJudgment reference.judgment)
        (morphism.mapDerivation reference.derivation)) :=
  (mapCheckedPremiseReference morphism reference).checkedExact

end TheoryCore
end ConstitutiveSearch

open ConstitutiveSearch.TheoryCore

/- AXIOM_AUDIT_BEGIN -/
#print axioms CheckedPremiseReferences
#print axioms CheckedPremiseReference
#print axioms checkedDerivationPairExact
#print axioms CheckedPremiseReferences.toList
#print axioms CheckedDerivationHistoryStep
#print axioms CheckedDerivationHistoryStep.checked
#print axioms checkedDerivationRule
#print axioms checkedDerivationRuleView
#print axioms checkedDerivationRuleViewExactOfHEq
#print axioms checkedDerivationRuleViewOfApply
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
#print axioms CheckedDerivationHistoryStep.embedSourceSlot
#print axioms CheckedDerivationHistoryStep.freshSlot
#print axioms CheckedDerivationHistoryStep.sourceSlotPrecedesFresh
#print axioms CheckedDerivationHistoryStep.sourceReferencePrecedesFresh
#print axioms CheckedDerivationHistoryStep.embedSourceSlotExact
#print axioms occurrenceSourceSlot
#print axioms occurrenceSourceSlotExact
#print axioms CheckedDerivationHistoryPrefix
#print axioms emptyCheckedDerivationHistoryPrefix
#print axioms extendCheckedDerivationHistoryPrefix
#print axioms CheckedDerivationHistoryPrefixExtension
#print axioms CheckedDerivationHistoryPrefixExtension.appendNilExact
#print axioms CheckedDerivationHistoryPrefixExtension.appendAssociativeExact
#print axioms CheckedDerivationHistoryPrefixExtension.listGetTransportExact
#print axioms CheckedDerivationHistoryPrefixExtension.reflexive
#print axioms CheckedDerivationHistoryPrefixExtension.compose
#print axioms CheckedDerivationHistoryPrefixExtension.embedSlot
#print axioms CheckedDerivationHistoryPrefixExtension.embedSlotVal
#print axioms CheckedDerivationHistoryPrefixExtension.embedSlotExact
#print axioms extendCheckedDerivationHistoryPrefixExtension
#print axioms CheckedAppendedDerivation
#print axioms CheckedAppendedDerivationList
#print axioms checkedJudgmentExactOfHEq
#print axioms checkedDerivationExactOfHEq
#print axioms appendDerivation
#print axioms appendDerivationList
#print axioms CheckedDerivationHistory
#print axioms checkedDerivationHistory
#print axioms CheckedDerivationHistory.DerivationNode
#print axioms CheckedDerivationHistory.nodeCount
#print axioms CheckedDerivationHistory.slotId
#print axioms CheckedDerivationHistory.slotIdInjective
#print axioms CheckedDerivationHistory.nodeOccurrence
#print axioms CheckedDerivationHistory.occurrenceNode
#print axioms CheckedDerivationHistory.occurrenceNode_nodeOccurrence
#print axioms CheckedDerivationHistory.nodeOccurrence_occurrenceNode
#print axioms CheckedDerivationHistory.nodeLocatedFormation
#print axioms CheckedDerivationHistory.nodeFormation
#print axioms CheckedDerivationHistory.nodeRule
#print axioms CheckedDerivationHistory.nodeJudgment
#print axioms CheckedDerivationHistory.nodeDerivation
#print axioms CheckedDerivationHistory.nodeChecked
#print axioms CheckedDerivationHistory.nodeChecked_exact
#print axioms CheckedDerivationHistory.nodeRule_eq_checkedRule
#print axioms CheckedDerivationHistory.nodeRuleExactOfCheckedExact
#print axioms CheckedDerivationHistory.rootNodeExact
#print axioms CheckedDerivationHistory.StoredFormationReceipt
#print axioms CheckedDerivationHistory.StoredFormationReceipt.formation
#print axioms CheckedDerivationHistory.StoredFormationReceipt.checked
#print axioms CheckedDerivationHistory.StoredFormationReceipt.derivation
#print axioms CheckedDerivationHistory.StoredFormationReceipt.formationExact
#print axioms CheckedDerivationHistory.StoredFormationReceipt.formationRuleExact
#print axioms CheckedDerivationHistory.StoredFormationReceipt.checkedExact
#print axioms CheckedDerivationHistory.StoredFormationReceipt.derivationExact
#print axioms CheckedDerivationHistory.storedFormationReceipt
#print axioms CheckedDerivationHistory.storedFormationReceipt_nodeExact
#print axioms mappedCheckedDerivationHistoryNodes
#print axioms listMapLengthExact
#print axioms listGetMapExact
#print axioms mapCheckedDerivationHEq
#print axioms mappedCheckedDerivationHistorySlot
#print axioms mappedCheckedDerivationHistorySlot_val
#print axioms mappedCheckedDerivationHistorySlot_exact
#print axioms MappedCheckedDerivationHistory
#print axioms mapCheckedDerivationHistory
#print axioms mapCheckedDerivationHistory_rootExact
#print axioms mapCheckedPremiseReference
#print axioms mapCheckedDerivationHistory_premiseReferenceExact
/- AXIOM_AUDIT_END -/
