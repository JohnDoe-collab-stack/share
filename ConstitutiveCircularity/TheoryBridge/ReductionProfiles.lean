import ConstitutiveCircularity.TheoryBridge.CertifiedReductionOccurrence
import ConstitutiveCircularity.Grouping.HistoricalProfiles

/-!
# Historical profiles of certified reductions

The common grouping fibre is specialized to the exact nodes, runtime
occurrences, and stored formation receipts of one derivation history.  A
focused profile contains a certified beta reduction already produced by that
history; no profile searches for or reconstructs another reduction.
-/

open StrongPerimetralTurning
open ConstitutiveSearch
open ConstitutiveSearch.ConstitutiveGrouping

def DerivationHistory.reductionParentScope
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation) :
    ParentScope history.runtime.runtime where
  Slot := history.DerivationNode
  parent := history.runtimeOccurrence

def ReductionPosition
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (slot : history.reductionParentScope.Slot) : Type :=
  { node : history.DerivationNode // node = slot }

def ReductionOccurrence
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (slot : history.reductionParentScope.Slot) : Type :=
  { occurrence :
      (history.runtimeAuthority).Occurrence history.runtime //
      occurrence = history.reductionParentScope.parent slot }

structure ReductionSourceEvidence
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (slot : history.reductionParentScope.Slot)
    (source : history.runtimeAuthority.Node)
    (position : ReductionPosition history slot) : Type where
  private mk ::
  sourceExact :
    source =
      (history.runtimeAuthority.located
        (history.reductionParentScope.parent slot)).1
  positionExact : position.1 = slot

structure ReductionFormationEvidence
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (slot : history.reductionParentScope.Slot)
    {source target : history.runtimeAuthority.Node}
    (formation : history.runtimeAuthority.Formation source target)
    (position : ReductionPosition history slot)
    (occurrence : ReductionOccurrence history slot) : Type where
  private mk ::
  formationExact :
    HEq formation
      (history.runtimeAuthority.located
        (history.reductionParentScope.parent slot)).2.2
  occurrenceExact : occurrence.1 = history.reductionParentScope.parent slot

structure ReductionTargetEvidence
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (slot : history.reductionParentScope.Slot)
    (target : history.runtimeAuthority.Node)
    (position : ReductionPosition history slot) : Type where
  private mk ::
  targetExact :
    target =
      (history.runtimeAuthority.located
        (history.reductionParentScope.parent slot)).2.1
  positionExact : position.1 = slot

structure ReductionProvenanceEvidence
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (slot : history.reductionParentScope.Slot)
    {source target : history.runtimeAuthority.Node}
    (formation : history.runtimeAuthority.Formation source target)
    (position : ReductionPosition history slot)
    (occurrence : ReductionOccurrence history slot) : Type where
  private mk ::
  receipt : history.StoredFormationReceipt
  nodeExact : receipt.node = slot
  slotExact : receipt.slotId = history.slotId slot
  ruleExact : receipt.rule = history.nodeRule slot
  occurrenceExact : receipt.occurrence = occurrence.1
  formationExact : HEq (receipt.formation history).step formation

def DerivationHistory.reductionFiber
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation) :
    ConstitutiveFiber history.reductionParentScope where
  Position := ReductionPosition history
  Occurrence := ReductionOccurrence history
  realize := fun slot _position =>
    ⟨history.reductionParentScope.parent slot, rfl⟩
  classify := fun slot _occurrence => ⟨slot, rfl⟩
  realizeClassify := by
    intro slot occurrence
    apply Subtype.ext
    exact occurrence.2.symm
  classifyRealize := by
    intro slot position
    apply Subtype.ext
    exact position.2.symm
  SourceEvidence := ReductionSourceEvidence history
  FormationEvidence := ReductionFormationEvidence history
  TargetEvidence := ReductionTargetEvidence history
  ProvenanceEvidence := ReductionProvenanceEvidence history
  sourceEvidence := by
    intro slot position
    exact ⟨rfl, position.2⟩
  formationEvidence := by
    intro slot position
    exact ⟨HEq.rfl, rfl⟩
  targetEvidence := by
    intro slot position
    exact ⟨rfl, position.2⟩
  provenanceEvidence := by
    intro slot position
    let receipt := history.storedFormationReceipt slot
    exact {
      receipt := receipt
      nodeExact := rfl
      slotExact := receipt.slotIdExact
      ruleExact := receipt.ruleExact
      occurrenceExact := rfl
      formationExact := HEq.rfl
    }

def DerivationHistory.reductionComponent
    {presentation : ContextualPresentation}
    {rootJudgment : presentation.Judgment}
    {rootDerivation : presentation.Derivation rootJudgment}
    (history : DerivationHistory presentation rootDerivation)
    (slot : history.reductionParentScope.Slot) :
    LocalIdentity history.reductionFiber slot :=
  LocalIdentity.ofPosition history.reductionFiber slot ⟨slot, rfl⟩

structure ReductionFocusReceipt
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode) : Type where
  private mk ::
  occurrenceExact :
    reduction.occurrence = history.reductionParentScope.parent betaNode.1
  formationExact :
    HEq reduction.occurrence.locatedStep.step
      (history.nodeFormation betaNode.1)

def reductionFocusReceipt
    {theory : FinitaryContextualTheory}
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    {history : DerivationHistory theory.toPresentation rootDerivation}
    {betaNode : BetaReductionNode theory history}
    (reduction : CertifiedReductionOccurrence theory history betaNode) :
    ReductionFocusReceipt reduction :=
  ⟨reduction.occurrenceExact, reduction.formationExact⟩

def ReductionProfile
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) : Type :=
  Sigma fun betaNode : BetaReductionNode theory history =>
    Sigma fun reduction : CertifiedReductionOccurrence theory history betaNode =>
      ReductionFocusReceipt reduction

def DerivationHistory.reductionProfiles
    (theory : FinitaryContextualTheory)
    {rootJudgment : theory.toPresentation.Judgment}
    {rootDerivation : theory.toPresentation.Derivation rootJudgment}
    (history : DerivationHistory theory.toPresentation rootDerivation) :
    ConstitutedProfiles history.reductionFiber where
  Profile := ReductionProfile theory history
  component := fun _profile slot => history.reductionComponent slot

namespace ReductionProfile

variable {theory : FinitaryContextualTheory}
  {rootJudgment : theory.toPresentation.Judgment}
  {rootDerivation : theory.toPresentation.Derivation rootJudgment}
  {history : DerivationHistory theory.toPresentation rootDerivation}

def focusBetaNode (profile : ReductionProfile theory history) :
    BetaReductionNode theory history :=
  profile.1

def focusSlot (profile : ReductionProfile theory history) :
    history.reductionParentScope.Slot :=
  profile.focusBetaNode.1

def focusReduction (profile : ReductionProfile theory history) :
    CertifiedReductionOccurrence theory history profile.focusBetaNode :=
  profile.2.1

def focusReceipt (profile : ReductionProfile theory history) :
    ReductionFocusReceipt profile.focusReduction :=
  profile.2.2

theorem focusExact (profile : ReductionProfile theory history) :
    ((history.reductionProfiles theory).component profile
      profile.focusSlot).occurrence.1 =
        profile.focusReduction.occurrence :=
  profile.focusReceipt.occurrenceExact.symm

end ReductionProfile

/- AXIOM_AUDIT_BEGIN -/
#print axioms DerivationHistory.reductionParentScope
#print axioms ReductionPosition
#print axioms ReductionOccurrence
#print axioms ReductionSourceEvidence
#print axioms ReductionFormationEvidence
#print axioms ReductionTargetEvidence
#print axioms ReductionProvenanceEvidence
#print axioms DerivationHistory.reductionFiber
#print axioms DerivationHistory.reductionComponent
#print axioms ReductionFocusReceipt
#print axioms reductionFocusReceipt
#print axioms ReductionProfile
#print axioms DerivationHistory.reductionProfiles
#print axioms ReductionProfile.focusBetaNode
#print axioms ReductionProfile.focusSlot
#print axioms ReductionProfile.focusReduction
#print axioms ReductionProfile.focusReceipt
#print axioms ReductionProfile.focusExact
/- AXIOM_AUDIT_END -/
