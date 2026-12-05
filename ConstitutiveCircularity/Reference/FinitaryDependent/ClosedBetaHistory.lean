import ConstitutiveCircularity.Reference.FinitaryDependent.Nontriviality
import ConstitutiveCircularity.TheoryBridge.CertifiedReductionOccurrence

/-!
# Closed beta history in the independent finitary reference

A closed equality derivation contains two distinct executed occurrences of the
same beta rule. This module constructs the derivation, its exact postfix
history, the two chronological occurrences, and their exact located
formations. Downstream profiles consume these stored occurrences.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace ConstitutiveCircularity.Reference.FinitaryDependent

open ConstitutiveSearch
open StrongPerimetralTurning

def referenceBaseAt (scope : Nat) : RawType referenceTheory.signature scope :=
  .base referenceBaseSymbol

def referenceFunctionAt (scope : Nat) : RawType referenceTheory.signature scope :=
  .pi (referenceBaseAt scope) (referenceBaseAt (scope + 1))

def referenceIdentityAt (scope : Nat) : RawTerm referenceTheory.signature scope :=
  .abstraction (referenceBaseAt scope) (.var ⟨0, Nat.zero_lt_succ scope⟩)

def referenceEmptyContext : Context referenceTheory.signature 0 := .empty

def referenceEmptyContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedContext (rawContextCode referenceEmptyContext)) :=
  .apply (acceptedNonBetaRule .emptyContextFormation rfl) .nil

def referenceEmptyBaseFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceEmptyContext)
        (referenceBaseAt 0)) :=
  .apply
    (acceptedNonBetaRule
      (.baseTypeFormation referenceEmptyContext referenceBaseSymbol) rfl)
    (.cons referenceEmptyContextFormation .nil)

def referenceBaseContext : Context referenceTheory.signature 1 :=
  .extend referenceEmptyContext (referenceBaseAt 0)

def referenceBaseContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedContext (rawContextCode referenceBaseContext)) :=
  .apply
    (acceptedNonBetaRule
      (.extendContextFormation referenceEmptyContext (referenceBaseAt 0)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceEmptyBaseFormation .nil))

def referenceBaseInBaseContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceBaseContext)
        (referenceBaseAt 1)) :=
  .apply
    (acceptedNonBetaRule
      (.baseTypeFormation referenceBaseContext referenceBaseSymbol) rfl)
    (.cons referenceBaseContextFormation .nil)

def referenceIdentityBodyTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceBaseContext)
        (.var ⟨0, Nat.zero_lt_succ 0⟩) (referenceBaseAt 1)) :=
  .apply
    (acceptedNonBetaRule
      (.variableTyping referenceBaseContext ⟨0, Nat.zero_lt_succ 0⟩) rfl)
    (.cons referenceBaseContextFormation
      (.cons referenceBaseInBaseContextFormation .nil))

def referenceFunctionFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceEmptyContext)
        (referenceFunctionAt 0)) :=
  .apply
    (acceptedNonBetaRule
      (.piTypeFormation referenceEmptyContext
        (referenceBaseAt 0) (referenceBaseAt 1)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceEmptyBaseFormation
        (.cons referenceBaseInBaseContextFormation .nil)))

def referenceIdentityTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceEmptyContext)
        (referenceIdentityAt 0) (referenceFunctionAt 0)) :=
  .apply
    (acceptedNonBetaRule
      (.abstractionTyping referenceEmptyContext
        (referenceBaseAt 0) (.var ⟨0, Nat.zero_lt_succ 0⟩)
        (referenceBaseAt 1)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceFunctionFormation
        (.cons referenceEmptyBaseFormation
          (.cons referenceIdentityBodyTyping .nil))))

def referenceFunctionContext : Context referenceTheory.signature 1 :=
  .extend referenceEmptyContext (referenceFunctionAt 0)

def referenceFunctionContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedContext (rawContextCode referenceFunctionContext)) :=
  .apply
    (acceptedNonBetaRule
      (.extendContextFormation referenceEmptyContext (referenceFunctionAt 0)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceFunctionFormation .nil))

def referenceBaseInFunctionContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceFunctionContext)
        (referenceBaseAt 1)) :=
  .apply
    (acceptedNonBetaRule
      (.baseTypeFormation referenceFunctionContext referenceBaseSymbol) rfl)
    (.cons referenceFunctionContextFormation .nil)

def referenceFunctionBaseContext : Context referenceTheory.signature 2 :=
  .extend referenceFunctionContext (referenceBaseAt 1)

def referenceFunctionBaseContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedContext (rawContextCode referenceFunctionBaseContext)) :=
  .apply
    (acceptedNonBetaRule
      (.extendContextFormation referenceFunctionContext (referenceBaseAt 1)) rfl)
    (.cons referenceFunctionContextFormation
      (.cons referenceBaseInFunctionContextFormation .nil))

def referenceBaseInFunctionBaseContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceFunctionBaseContext)
        (referenceBaseAt 2)) :=
  .apply
    (acceptedNonBetaRule
      (.baseTypeFormation referenceFunctionBaseContext referenceBaseSymbol) rfl)
    (.cons referenceFunctionBaseContextFormation .nil)

def referenceFunctionInFunctionContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceFunctionContext)
        (referenceFunctionAt 1)) :=
  .apply
    (acceptedNonBetaRule
      (.piTypeFormation referenceFunctionContext
        (referenceBaseAt 1) (referenceBaseAt 2)) rfl)
    (.cons referenceFunctionContextFormation
      (.cons referenceBaseInFunctionContextFormation
        (.cons referenceBaseInFunctionBaseContextFormation .nil)))

def referenceOuterBody : RawTerm referenceTheory.signature 1 :=
  .var ⟨0, Nat.zero_lt_succ 0⟩

def referenceOuterBodyTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceFunctionContext)
        referenceOuterBody (referenceFunctionAt 1)) :=
  .apply
    (acceptedNonBetaRule
      (.variableTyping referenceFunctionContext ⟨0, Nat.zero_lt_succ 0⟩) rfl)
    (.cons referenceFunctionContextFormation
      (.cons referenceFunctionInFunctionContextFormation .nil))

def referenceOuterFunctionFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceEmptyContext)
        (.pi (referenceFunctionAt 0) (referenceFunctionAt 1))) :=
  .apply
    (acceptedNonBetaRule
      (.piTypeFormation referenceEmptyContext
        (referenceFunctionAt 0) (referenceFunctionAt 1)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceFunctionFormation
        (.cons referenceFunctionInFunctionContextFormation .nil)))

def referenceOuterFunctionTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceEmptyContext)
        (.abstraction (referenceFunctionAt 0) referenceOuterBody)
        (.pi (referenceFunctionAt 0) (referenceFunctionAt 1))) :=
  .apply
    (acceptedNonBetaRule
      (.abstractionTyping referenceEmptyContext
        (referenceFunctionAt 0) referenceOuterBody (referenceFunctionAt 1)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceOuterFunctionFormation
        (.cons referenceFunctionFormation
          (.cons referenceOuterBodyTyping .nil))))

def referenceSecondOuterBody : RawTerm referenceTheory.signature 1 :=
  referenceIdentityAt 1

def referenceSecondOuterIdentityBodyTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceFunctionBaseContext)
        (.var ⟨0, Nat.zero_lt_succ 1⟩) (referenceBaseAt 2)) :=
  .apply
    (acceptedNonBetaRule
      (.variableTyping referenceFunctionBaseContext
        ⟨0, Nat.zero_lt_succ 1⟩) rfl)
    (.cons referenceFunctionBaseContextFormation
      (.cons referenceBaseInFunctionBaseContextFormation .nil))

def referenceSecondOuterBodyTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceFunctionContext)
        referenceSecondOuterBody (referenceFunctionAt 1)) :=
  .apply
    (acceptedNonBetaRule
      (.abstractionTyping referenceFunctionContext
        (referenceBaseAt 1) (.var ⟨0, Nat.zero_lt_succ 1⟩)
        (referenceBaseAt 2)) rfl)
    (.cons referenceFunctionContextFormation
      (.cons referenceFunctionInFunctionContextFormation
        (.cons referenceBaseInFunctionContextFormation
          (.cons referenceSecondOuterIdentityBodyTyping .nil))))

def referenceSecondOuterFunctionTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceEmptyContext)
        (.abstraction (referenceFunctionAt 0) referenceSecondOuterBody)
        (.pi (referenceFunctionAt 0) (referenceFunctionAt 1))) :=
  .apply
    (acceptedNonBetaRule
      (.abstractionTyping referenceEmptyContext
        (referenceFunctionAt 0) referenceSecondOuterBody
        (referenceFunctionAt 1)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceOuterFunctionFormation
        (.cons referenceFunctionFormation
          (.cons referenceSecondOuterBodyTyping .nil))))

def referenceBetaBodyContext : Context referenceTheory.signature 2 :=
  .extend referenceBaseContext (referenceBaseAt 1)

def referenceBetaBodyContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedContext (rawContextCode referenceBetaBodyContext)) :=
  .apply
    (acceptedNonBetaRule
      (.extendContextFormation referenceBaseContext (referenceBaseAt 1)) rfl)
    (.cons referenceBaseContextFormation
      (.cons referenceBaseInBaseContextFormation .nil))

def referenceBaseInBetaBodyContextFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceBetaBodyContext)
        (referenceBaseAt 2)) :=
  .apply
    (acceptedNonBetaRule
      (.baseTypeFormation referenceBetaBodyContext referenceBaseSymbol) rfl)
    (.cons referenceBetaBodyContextFormation .nil)

def referenceBetaBody : RawTerm referenceTheory.signature 2 :=
  .var ⟨0, Nat.zero_lt_succ 1⟩

def referenceBetaArgument : RawTerm referenceTheory.signature 1 :=
  .var ⟨0, Nat.zero_lt_succ 0⟩

def referenceBetaBodyTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceBetaBodyContext)
        referenceBetaBody (referenceBaseAt 2)) :=
  .apply
    (acceptedNonBetaRule
      (.variableTyping referenceBetaBodyContext ⟨0, Nat.zero_lt_succ 1⟩) rfl)
    (.cons referenceBetaBodyContextFormation
      (.cons referenceBaseInBetaBodyContextFormation .nil))

def referenceBetaFunctionFormation :
    referenceTheory.toPresentation.Derivation
      (.wellFormedType (rawContextCode referenceBaseContext)
        (.pi (referenceBaseAt 1) (referenceBaseAt 2))) :=
  .apply
    (acceptedNonBetaRule
      (.piTypeFormation referenceBaseContext
        (referenceBaseAt 1) (referenceBaseAt 2)) rfl)
    (.cons referenceBaseContextFormation
      (.cons referenceBaseInBaseContextFormation
        (.cons referenceBaseInBetaBodyContextFormation .nil)))

def referenceBetaFunctionTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceBaseContext)
        (.abstraction (referenceBaseAt 1) referenceBetaBody)
        (.pi (referenceBaseAt 1) (referenceBaseAt 2))) :=
  .apply
    (acceptedNonBetaRule
      (.abstractionTyping referenceBaseContext
        (referenceBaseAt 1) referenceBetaBody (referenceBaseAt 2)) rfl)
    (.cons referenceBaseContextFormation
      (.cons referenceBetaFunctionFormation
        (.cons referenceBaseInBaseContextFormation
          (.cons referenceBetaBodyTyping .nil))))

def referenceBetaPayload : RawBetaRulePayload referenceTheory.signature where
  scope := 0
  context := referenceEmptyContext
  domain := referenceFunctionAt 0
  codomain := referenceFunctionAt 1
  body := referenceOuterBody
  argument := referenceIdentityAt 0

def referenceBetaSourceTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceEmptyContext)
        (betaSourceTerm (referenceFunctionAt 0) referenceOuterBody
          (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) :=
  .apply
    (acceptedNonBetaRule
      (.applicationTyping referenceEmptyContext
        (.abstraction (referenceFunctionAt 0) referenceOuterBody)
        (referenceIdentityAt 0) (referenceFunctionAt 0)
        (referenceFunctionAt 1)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceFunctionFormation
        (.cons referenceOuterFunctionTyping
          (.cons referenceIdentityTyping .nil))))

def referenceBetaTargetTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceEmptyContext)
        (betaTargetTerm referenceOuterBody (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) :=
  referenceIdentityTyping

def referenceBetaDerivation :
    referenceTheory.toPresentation.Derivation
      (rawRuleConclusion (.beta referenceBetaPayload)) :=
  .apply (acceptedBetaRule referenceBetaPayload rfl)
    (.cons referenceBetaSourceTyping
      (.cons referenceBetaTargetTyping
        (.cons referenceEmptyContextFormation
          (.cons referenceFunctionFormation .nil))))

def referenceSecondBetaPayload : RawBetaRulePayload referenceTheory.signature where
  scope := 0
  context := referenceEmptyContext
  domain := referenceFunctionAt 0
  codomain := referenceFunctionAt 1
  body := referenceSecondOuterBody
  argument := referenceIdentityAt 0

def referenceSecondBetaSourceTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceEmptyContext)
        (betaSourceTerm (referenceFunctionAt 0) referenceSecondOuterBody
          (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) :=
  .apply
    (acceptedNonBetaRule
      (.applicationTyping referenceEmptyContext
        (.abstraction (referenceFunctionAt 0) referenceSecondOuterBody)
        (referenceIdentityAt 0) (referenceFunctionAt 0)
        (referenceFunctionAt 1)) rfl)
    (.cons referenceEmptyContextFormation
      (.cons referenceFunctionFormation
        (.cons referenceSecondOuterFunctionTyping
          (.cons referenceIdentityTyping .nil))))

def referenceSecondBetaTargetTyping :
    referenceTheory.toPresentation.Derivation
      (.hasType (rawContextCode referenceEmptyContext)
        (betaTargetTerm referenceSecondOuterBody (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) :=
  referenceIdentityTyping

def referenceSecondBetaDerivation :
    referenceTheory.toPresentation.Derivation
      (rawRuleConclusion (.beta referenceSecondBetaPayload)) :=
  .apply (acceptedBetaRule referenceSecondBetaPayload rfl)
    (.cons referenceSecondBetaSourceTyping
      (.cons referenceSecondBetaTargetTyping
        (.cons referenceEmptyContextFormation
          (.cons referenceFunctionFormation .nil))))

def referenceSecondBetaSymmetry :
    referenceTheory.toPresentation.Derivation
      (.equalTerm (rawContextCode referenceEmptyContext)
        (betaTargetTerm referenceOuterBody (referenceIdentityAt 0))
        (betaSourceTerm (referenceFunctionAt 0) referenceSecondOuterBody
          (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) :=
  .apply
    (acceptedNonBetaRule
      (.termSymmetry referenceEmptyContext
        (betaSourceTerm (referenceFunctionAt 0) referenceSecondOuterBody
          (referenceIdentityAt 0))
        (betaTargetTerm referenceSecondOuterBody (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) rfl)
    (.cons referenceSecondBetaTargetTyping
      (.cons referenceSecondBetaSourceTyping
        (.cons referenceSecondBetaDerivation .nil)))

def referenceTwoBetaDerivation :
    referenceTheory.toPresentation.Derivation
      (.equalTerm (rawContextCode referenceEmptyContext)
        (betaSourceTerm (referenceFunctionAt 0) referenceOuterBody
          (referenceIdentityAt 0))
        (betaSourceTerm (referenceFunctionAt 0) referenceSecondOuterBody
          (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) :=
  .apply
    (acceptedNonBetaRule
      (.termTransitivity referenceEmptyContext
        (betaSourceTerm (referenceFunctionAt 0) referenceOuterBody
          (referenceIdentityAt 0))
        (betaTargetTerm referenceOuterBody (referenceIdentityAt 0))
        (betaSourceTerm (referenceFunctionAt 0) referenceSecondOuterBody
          (referenceIdentityAt 0))
        (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) rfl)
    (.cons referenceBetaSourceTyping
      (.cons referenceSecondBetaSourceTyping
        (.cons referenceBetaDerivation
          (.cons referenceSecondBetaSymmetry .nil))))

def referenceHistoryInitial :
    DerivationHistoryPrefix referenceTheory.toPresentation :=
  emptyDerivationHistoryPrefix referenceTheory.toPresentation

def referenceSourceAppend :=
  appendDerivation referenceHistoryInitial referenceBetaSourceTyping

def referenceTargetAppend :=
  appendDerivation referenceSourceAppend.result referenceBetaTargetTyping

def referenceContextAppend :=
  appendDerivation referenceTargetAppend.result referenceEmptyContextFormation

def referenceFunctionFormationAppend :=
  appendDerivation referenceContextAppend.result referenceFunctionFormation

def referenceSecondSourceAppend :=
  appendDerivation referenceFunctionFormationAppend.result
    referenceSecondBetaSourceTyping

def referenceSourceInTargetSlot :
    Fin referenceTargetAppend.result.nodes.length :=
  referenceTargetAppend.extension.embedSlot referenceSourceAppend.rootSlot

theorem referenceSourceInTargetExact :
    HEq (referenceTargetAppend.result.nodes.get referenceSourceInTargetSlot)
      (CheckedRuleSystem.CheckedDerivation.mk
        _ referenceBetaSourceTyping) :=
  (referenceTargetAppend.extension.embedSlotExact
    referenceSourceAppend.rootSlot).trans referenceSourceAppend.rootExact

def referenceSourceInBetaBaseSlot :
    Fin referenceSecondSourceAppend.result.nodes.length :=
  referenceSecondSourceAppend.extension.embedSlot
    (referenceFunctionFormationAppend.extension.embedSlot
      (referenceContextAppend.extension.embedSlot referenceSourceInTargetSlot))

def referenceTargetInBetaBaseSlot :
    Fin referenceSecondSourceAppend.result.nodes.length :=
  referenceSecondSourceAppend.extension.embedSlot
    (referenceFunctionFormationAppend.extension.embedSlot
      (referenceContextAppend.extension.embedSlot referenceTargetAppend.rootSlot))

def referenceContextInBetaBaseSlot :
    Fin referenceSecondSourceAppend.result.nodes.length :=
  referenceSecondSourceAppend.extension.embedSlot
    (referenceFunctionFormationAppend.extension.embedSlot referenceContextAppend.rootSlot)

def referenceFunctionFormationInBetaBaseSlot :
    Fin referenceSecondSourceAppend.result.nodes.length :=
  referenceSecondSourceAppend.extension.embedSlot
    referenceFunctionFormationAppend.rootSlot

def referenceSecondSourceInBetaBaseSlot :
    Fin referenceSecondSourceAppend.result.nodes.length :=
  referenceSecondSourceAppend.rootSlot

theorem referenceSourceInBetaBaseExact :
    HEq (referenceSecondSourceAppend.result.nodes.get
      referenceSourceInBetaBaseSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaSourceTyping) :=
  (referenceSecondSourceAppend.extension.embedSlotExact
    (referenceFunctionFormationAppend.extension.embedSlot
      (referenceContextAppend.extension.embedSlot referenceSourceInTargetSlot))).trans
    ((referenceFunctionFormationAppend.extension.embedSlotExact
      (referenceContextAppend.extension.embedSlot referenceSourceInTargetSlot)).trans
      ((referenceContextAppend.extension.embedSlotExact
        referenceSourceInTargetSlot).trans referenceSourceInTargetExact))

theorem referenceTargetInBetaBaseExact :
    HEq (referenceSecondSourceAppend.result.nodes.get
      referenceTargetInBetaBaseSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaTargetTyping) :=
  (referenceSecondSourceAppend.extension.embedSlotExact
    (referenceFunctionFormationAppend.extension.embedSlot
      (referenceContextAppend.extension.embedSlot
        referenceTargetAppend.rootSlot))).trans
    ((referenceFunctionFormationAppend.extension.embedSlotExact
      (referenceContextAppend.extension.embedSlot
        referenceTargetAppend.rootSlot)).trans
      ((referenceContextAppend.extension.embedSlotExact
        referenceTargetAppend.rootSlot).trans referenceTargetAppend.rootExact))

theorem referenceContextInBetaBaseExact :
    HEq (referenceSecondSourceAppend.result.nodes.get
      referenceContextInBetaBaseSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceEmptyContextFormation) :=
  (referenceSecondSourceAppend.extension.embedSlotExact
    (referenceFunctionFormationAppend.extension.embedSlot
      referenceContextAppend.rootSlot)).trans
    ((referenceFunctionFormationAppend.extension.embedSlotExact
      referenceContextAppend.rootSlot).trans referenceContextAppend.rootExact)

theorem referenceFunctionFormationInBetaBaseExact :
    HEq (referenceSecondSourceAppend.result.nodes.get
      referenceFunctionFormationInBetaBaseSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceFunctionFormation) :=
  (referenceSecondSourceAppend.extension.embedSlotExact
    referenceFunctionFormationAppend.rootSlot).trans
    referenceFunctionFormationAppend.rootExact

theorem referenceSecondSourceInBetaBaseExact :
    HEq (referenceSecondSourceAppend.result.nodes.get
      referenceSecondSourceInBetaBaseSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceSecondBetaSourceTyping) :=
  referenceSecondSourceAppend.rootExact

def referenceBetaRule : referenceTheory.toPresentation.Rule :=
  acceptedBetaRule referenceBetaPayload rfl

def referenceBetaPremises :
    referenceTheory.toPresentation.DerivationList
      (referenceTheory.toPresentation.ruleSystem.premises referenceBetaRule) :=
  .cons referenceBetaSourceTyping
    (.cons referenceBetaTargetTyping
      (.cons referenceEmptyContextFormation
        (.cons referenceFunctionFormation .nil)))

def referenceBetaChecked :
    referenceTheory.toPresentation.ruleSystem.CheckedDerivation :=
  ⟨referenceTheory.toPresentation.ruleSystem.conclusion referenceBetaRule,
    CheckedRuleSystem.Derivation.apply referenceBetaRule
      referenceBetaPremises⟩

def referenceFirstBetaReferences :
    PremiseReferences referenceTheory.toPresentation
      referenceSecondSourceAppend.result.nodes referenceBetaPremises :=
  let source := referenceSourceInBetaBaseExact
  let target := referenceTargetInBetaBaseExact
  let context := referenceContextInBetaBaseExact
  let type := referenceFunctionFormationInBetaBaseExact
  .cons referenceSourceInBetaBaseSlot
    (checkedJudgmentExactOfHEq source)
    (checkedDerivationExactOfHEq source)
    (.cons referenceTargetInBetaBaseSlot
      (checkedJudgmentExactOfHEq target)
      (checkedDerivationExactOfHEq target)
      (.cons referenceContextInBetaBaseSlot
        (checkedJudgmentExactOfHEq context)
        (checkedDerivationExactOfHEq context)
        (.cons referenceFunctionFormationInBetaBaseSlot
          (checkedJudgmentExactOfHEq type)
          (checkedDerivationExactOfHEq type)
          .nil)))

def appendReferenceStep
    (initial : DerivationHistoryPrefix referenceTheory.toPresentation)
    (rule : referenceTheory.toPresentation.Rule)
    (premises : referenceTheory.toPresentation.DerivationList
      (referenceTheory.toPresentation.ruleSystem.premises rule))
    (references : PremiseReferences referenceTheory.toPresentation
      initial.nodes premises) :
    AppendedDerivation initial
      (CheckedRuleSystem.Derivation.apply rule premises) where
  result := extendDerivationHistoryPrefix initial rule premises references
  extension :=
    extendDerivationHistoryPrefixExtension initial rule premises references
  rootSlot := snocLastSlot initial.nodes
    ⟨referenceTheory.toPresentation.ruleSystem.conclusion rule,
      CheckedRuleSystem.Derivation.apply rule premises⟩
  rootExact := heq_of_eq (snocLastSlotGetExact initial.nodes _)

def referenceFirstBetaAppend :
    AppendedDerivation referenceSecondSourceAppend.result
      referenceBetaDerivation :=
  appendReferenceStep referenceSecondSourceAppend.result referenceBetaRule
    referenceBetaPremises referenceFirstBetaReferences

def referenceFirstBetaPrefix := referenceFirstBetaAppend.result

def referenceFirstBetaExtension := referenceFirstBetaAppend.extension

def referenceFirstBetaSlot : Fin referenceFirstBetaPrefix.nodes.length :=
  referenceFirstBetaAppend.rootSlot

theorem referenceFirstBetaExact :
    HEq (referenceFirstBetaPrefix.nodes.get referenceFirstBetaSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaDerivation) :=
  referenceFirstBetaAppend.rootExact

def referenceSourceInFirstSlot :
    Fin referenceFirstBetaPrefix.nodes.length :=
  referenceFirstBetaExtension.embedSlot referenceSourceInBetaBaseSlot

def referenceTargetInFirstSlot :
    Fin referenceFirstBetaPrefix.nodes.length :=
  referenceFirstBetaExtension.embedSlot referenceTargetInBetaBaseSlot

def referenceContextInFirstSlot :
    Fin referenceFirstBetaPrefix.nodes.length :=
  referenceFirstBetaExtension.embedSlot referenceContextInBetaBaseSlot

def referenceFunctionFormationInFirstSlot :
    Fin referenceFirstBetaPrefix.nodes.length :=
  referenceFirstBetaExtension.embedSlot referenceFunctionFormationInBetaBaseSlot

def referenceSecondSourceInFirstSlot :
    Fin referenceFirstBetaPrefix.nodes.length :=
  referenceFirstBetaExtension.embedSlot referenceSecondSourceInBetaBaseSlot

theorem referenceSourceInFirstExact :
    HEq (referenceFirstBetaPrefix.nodes.get referenceSourceInFirstSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaSourceTyping) :=
  (referenceFirstBetaExtension.embedSlotExact referenceSourceInBetaBaseSlot).trans
    referenceSourceInBetaBaseExact

theorem referenceTargetInFirstExact :
    HEq (referenceFirstBetaPrefix.nodes.get referenceTargetInFirstSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaTargetTyping) :=
  (referenceFirstBetaExtension.embedSlotExact
    referenceTargetInBetaBaseSlot).trans referenceTargetInBetaBaseExact

theorem referenceContextInFirstExact :
    HEq (referenceFirstBetaPrefix.nodes.get referenceContextInFirstSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceEmptyContextFormation) :=
  (referenceFirstBetaExtension.embedSlotExact referenceContextInBetaBaseSlot).trans
    referenceContextInBetaBaseExact

theorem referenceFunctionFormationInFirstExact :
    HEq (referenceFirstBetaPrefix.nodes.get
      referenceFunctionFormationInFirstSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceFunctionFormation) :=
  (referenceFirstBetaExtension.embedSlotExact
    referenceFunctionFormationInBetaBaseSlot).trans
    referenceFunctionFormationInBetaBaseExact

theorem referenceSecondSourceInFirstExact :
    HEq (referenceFirstBetaPrefix.nodes.get referenceSecondSourceInFirstSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _
        referenceSecondBetaSourceTyping) :=
  (referenceFirstBetaExtension.embedSlotExact
    referenceSecondSourceInBetaBaseSlot).trans
    referenceSecondSourceInBetaBaseExact

def referenceSecondBetaRule : referenceTheory.toPresentation.Rule :=
  acceptedBetaRule referenceSecondBetaPayload rfl

def referenceSecondBetaPremises :
    referenceTheory.toPresentation.DerivationList
      (referenceTheory.toPresentation.ruleSystem.premises
        referenceSecondBetaRule) :=
  .cons referenceSecondBetaSourceTyping
    (.cons referenceSecondBetaTargetTyping
      (.cons referenceEmptyContextFormation
        (.cons referenceFunctionFormation .nil)))

def referenceSecondBetaChecked :
    referenceTheory.toPresentation.ruleSystem.CheckedDerivation :=
  ⟨referenceTheory.toPresentation.ruleSystem.conclusion referenceSecondBetaRule,
    CheckedRuleSystem.Derivation.apply referenceSecondBetaRule
      referenceSecondBetaPremises⟩

def referenceSecondBetaReferences :
    PremiseReferences referenceTheory.toPresentation
      referenceFirstBetaPrefix.nodes referenceSecondBetaPremises :=
  let source := referenceSecondSourceInFirstExact
  let target := referenceTargetInFirstExact
  let context := referenceContextInFirstExact
  let type := referenceFunctionFormationInFirstExact
  .cons referenceSecondSourceInFirstSlot
    (checkedJudgmentExactOfHEq source)
    (checkedDerivationExactOfHEq source)
    (.cons referenceTargetInFirstSlot
      (checkedJudgmentExactOfHEq target)
      (checkedDerivationExactOfHEq target)
      (.cons referenceContextInFirstSlot
        (checkedJudgmentExactOfHEq context)
        (checkedDerivationExactOfHEq context)
        (.cons referenceFunctionFormationInFirstSlot
          (checkedJudgmentExactOfHEq type)
          (checkedDerivationExactOfHEq type)
          .nil)))

def referenceSecondBetaAppend :
    AppendedDerivation referenceFirstBetaPrefix referenceSecondBetaDerivation :=
  appendReferenceStep referenceFirstBetaPrefix referenceSecondBetaRule
    referenceSecondBetaPremises referenceSecondBetaReferences

def referenceSecondBetaPrefix := referenceSecondBetaAppend.result

def referenceSecondBetaExtension := referenceSecondBetaAppend.extension

def referenceSecondBetaSlot : Fin referenceSecondBetaPrefix.nodes.length :=
  referenceSecondBetaAppend.rootSlot

theorem referenceSecondBetaExact :
    HEq (referenceSecondBetaPrefix.nodes.get referenceSecondBetaSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceSecondBetaDerivation) :=
  referenceSecondBetaAppend.rootExact

def referenceSourceInSecondSlot :
    Fin referenceSecondBetaPrefix.nodes.length :=
  referenceSecondBetaExtension.embedSlot referenceSourceInFirstSlot

def referenceTargetInSecondSlot :
    Fin referenceSecondBetaPrefix.nodes.length :=
  referenceSecondBetaExtension.embedSlot referenceTargetInFirstSlot

def referenceFirstBetaInSecondSlot :
    Fin referenceSecondBetaPrefix.nodes.length :=
  referenceSecondBetaExtension.embedSlot referenceFirstBetaSlot

def referenceSecondSourceInSecondSlot :
    Fin referenceSecondBetaPrefix.nodes.length :=
  referenceSecondBetaExtension.embedSlot referenceSecondSourceInFirstSlot

theorem referenceSourceInSecondExact :
    HEq (referenceSecondBetaPrefix.nodes.get referenceSourceInSecondSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaSourceTyping) :=
  (referenceSecondBetaExtension.embedSlotExact referenceSourceInFirstSlot).trans
    referenceSourceInFirstExact

theorem referenceTargetInSecondExact :
    HEq (referenceSecondBetaPrefix.nodes.get referenceTargetInSecondSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaTargetTyping) :=
  (referenceSecondBetaExtension.embedSlotExact referenceTargetInFirstSlot).trans
    referenceTargetInFirstExact

theorem referenceFirstBetaInSecondExact :
    HEq (referenceSecondBetaPrefix.nodes.get referenceFirstBetaInSecondSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaDerivation) :=
  (referenceSecondBetaExtension.embedSlotExact referenceFirstBetaSlot).trans
    referenceFirstBetaExact

theorem referenceSecondSourceInSecondExact :
    HEq (referenceSecondBetaPrefix.nodes.get referenceSecondSourceInSecondSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _
        referenceSecondBetaSourceTyping) :=
  (referenceSecondBetaExtension.embedSlotExact
    referenceSecondSourceInFirstSlot).trans referenceSecondSourceInFirstExact

def referenceSymmetryRule : referenceTheory.toPresentation.Rule :=
  acceptedNonBetaRule
    (.termSymmetry referenceEmptyContext
      (betaSourceTerm (referenceFunctionAt 0) referenceSecondOuterBody
        (referenceIdentityAt 0))
      (betaTargetTerm referenceSecondOuterBody (referenceIdentityAt 0))
      (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) rfl

def referenceSymmetryPremises :
    referenceTheory.toPresentation.DerivationList
      (referenceTheory.toPresentation.ruleSystem.premises
        referenceSymmetryRule) :=
  .cons referenceSecondBetaTargetTyping
    (.cons referenceSecondBetaSourceTyping
      (.cons referenceSecondBetaDerivation .nil))

def referenceSymmetryChecked :
    referenceTheory.toPresentation.ruleSystem.CheckedDerivation :=
  ⟨referenceTheory.toPresentation.ruleSystem.conclusion referenceSymmetryRule,
    CheckedRuleSystem.Derivation.apply referenceSymmetryRule
      referenceSymmetryPremises⟩

def referenceSymmetryReferences :
    PremiseReferences referenceTheory.toPresentation
      referenceSecondBetaPrefix.nodes referenceSymmetryPremises :=
  .cons referenceTargetInSecondSlot
    (checkedJudgmentExactOfHEq referenceTargetInSecondExact)
    (checkedDerivationExactOfHEq referenceTargetInSecondExact)
    (.cons referenceSecondSourceInSecondSlot
      (checkedJudgmentExactOfHEq referenceSecondSourceInSecondExact)
      (checkedDerivationExactOfHEq referenceSecondSourceInSecondExact)
      (.cons referenceSecondBetaSlot
        (checkedJudgmentExactOfHEq referenceSecondBetaExact)
        (checkedDerivationExactOfHEq referenceSecondBetaExact)
        .nil))

def referenceSymmetryAppend :
    AppendedDerivation referenceSecondBetaPrefix referenceSecondBetaSymmetry :=
  appendReferenceStep referenceSecondBetaPrefix referenceSymmetryRule
    referenceSymmetryPremises referenceSymmetryReferences

def referenceSymmetryPrefix := referenceSymmetryAppend.result

def referenceSymmetryExtension := referenceSymmetryAppend.extension

def referenceSymmetrySlot : Fin referenceSymmetryPrefix.nodes.length :=
  referenceSymmetryAppend.rootSlot

theorem referenceSymmetryExact :
    HEq (referenceSymmetryPrefix.nodes.get referenceSymmetrySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceSecondBetaSymmetry) :=
  referenceSymmetryAppend.rootExact

def referenceSourceInSymmetrySlot :
    Fin referenceSymmetryPrefix.nodes.length :=
  referenceSymmetryExtension.embedSlot referenceSourceInSecondSlot

def referenceSecondSourceInSymmetrySlot :
    Fin referenceSymmetryPrefix.nodes.length :=
  referenceSymmetryExtension.embedSlot referenceSecondSourceInSecondSlot

def referenceTargetInSymmetrySlot :
    Fin referenceSymmetryPrefix.nodes.length :=
  referenceSymmetryExtension.embedSlot referenceTargetInSecondSlot

def referenceFirstBetaInSymmetrySlot :
    Fin referenceSymmetryPrefix.nodes.length :=
  referenceSymmetryExtension.embedSlot referenceFirstBetaInSecondSlot

def referenceSecondBetaInSymmetrySlot :
    Fin referenceSymmetryPrefix.nodes.length :=
  referenceSymmetryExtension.embedSlot referenceSecondBetaSlot

theorem referenceSourceInSymmetryExact :
    HEq (referenceSymmetryPrefix.nodes.get referenceSourceInSymmetrySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaSourceTyping) :=
  (referenceSymmetryExtension.embedSlotExact referenceSourceInSecondSlot).trans
    referenceSourceInSecondExact

theorem referenceSecondSourceInSymmetryExact :
    HEq (referenceSymmetryPrefix.nodes.get referenceSecondSourceInSymmetrySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _
        referenceSecondBetaSourceTyping) :=
  (referenceSymmetryExtension.embedSlotExact
    referenceSecondSourceInSecondSlot).trans referenceSecondSourceInSecondExact

theorem referenceTargetInSymmetryExact :
    HEq (referenceSymmetryPrefix.nodes.get referenceTargetInSymmetrySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaTargetTyping) :=
  (referenceSymmetryExtension.embedSlotExact referenceTargetInSecondSlot).trans
    referenceTargetInSecondExact

theorem referenceFirstBetaInSymmetryExact :
    HEq (referenceSymmetryPrefix.nodes.get referenceFirstBetaInSymmetrySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaDerivation) :=
  (referenceSymmetryExtension.embedSlotExact
    referenceFirstBetaInSecondSlot).trans referenceFirstBetaInSecondExact

theorem referenceSecondBetaInSymmetryExact :
    HEq (referenceSymmetryPrefix.nodes.get referenceSecondBetaInSymmetrySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceSecondBetaDerivation) :=
  (referenceSymmetryExtension.embedSlotExact
    referenceSecondBetaSlot).trans referenceSecondBetaExact

def referenceTransitivityRule : referenceTheory.toPresentation.Rule :=
  acceptedNonBetaRule
    (.termTransitivity referenceEmptyContext
      (betaSourceTerm (referenceFunctionAt 0) referenceOuterBody
        (referenceIdentityAt 0))
      (betaTargetTerm referenceOuterBody (referenceIdentityAt 0))
      (betaSourceTerm (referenceFunctionAt 0) referenceSecondOuterBody
        (referenceIdentityAt 0))
      (betaTargetType (referenceFunctionAt 1) (referenceIdentityAt 0))) rfl

def referenceTransitivityPremises :
    referenceTheory.toPresentation.DerivationList
      (referenceTheory.toPresentation.ruleSystem.premises
        referenceTransitivityRule) :=
  .cons referenceBetaSourceTyping
    (.cons referenceSecondBetaSourceTyping
      (.cons referenceBetaDerivation
        (.cons referenceSecondBetaSymmetry .nil)))

def referenceTransitivityChecked :
    referenceTheory.toPresentation.ruleSystem.CheckedDerivation :=
  ⟨referenceTheory.toPresentation.ruleSystem.conclusion
      referenceTransitivityRule,
    CheckedRuleSystem.Derivation.apply referenceTransitivityRule
      referenceTransitivityPremises⟩

def referenceTransitivityReferences :
    PremiseReferences referenceTheory.toPresentation
      referenceSymmetryPrefix.nodes referenceTransitivityPremises :=
  .cons referenceSourceInSymmetrySlot
    (checkedJudgmentExactOfHEq referenceSourceInSymmetryExact)
    (checkedDerivationExactOfHEq referenceSourceInSymmetryExact)
    (.cons referenceSecondSourceInSymmetrySlot
      (checkedJudgmentExactOfHEq referenceSecondSourceInSymmetryExact)
      (checkedDerivationExactOfHEq referenceSecondSourceInSymmetryExact)
      (.cons referenceFirstBetaInSymmetrySlot
        (checkedJudgmentExactOfHEq referenceFirstBetaInSymmetryExact)
        (checkedDerivationExactOfHEq referenceFirstBetaInSymmetryExact)
        (.cons referenceSymmetrySlot
          (checkedJudgmentExactOfHEq referenceSymmetryExact)
          (checkedDerivationExactOfHEq referenceSymmetryExact)
          .nil)))

def referenceRootAppend :
    AppendedDerivation referenceSymmetryPrefix referenceTwoBetaDerivation :=
  appendReferenceStep referenceSymmetryPrefix referenceTransitivityRule
    referenceTransitivityPremises referenceTransitivityReferences

def referenceRootPrefix := referenceRootAppend.result

def referenceRootExtension := referenceRootAppend.extension

def referenceRootSlot : Fin referenceRootPrefix.nodes.length :=
  referenceRootAppend.rootSlot

theorem referenceRootExact :
    HEq (referenceRootPrefix.nodes.get referenceRootSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceTwoBetaDerivation) :=
  referenceRootAppend.rootExact

def referenceBetaHistory :
    DerivationHistory referenceTheory.toPresentation referenceTwoBetaDerivation where
  nodes := referenceRootPrefix.nodes
  history := referenceRootPrefix.history
  occurrenceTransport := referenceRootPrefix.occurrenceTransport
  nodeCheckedExact := referenceRootPrefix.nodeCheckedExact
  rootSlot := referenceRootSlot
  rootExact := referenceRootExact

def referenceLeftBetaSlot : referenceBetaHistory.DerivationNode :=
  referenceRootExtension.embedSlot referenceFirstBetaInSymmetrySlot

def referenceRightBetaSlot : referenceBetaHistory.DerivationNode :=
  referenceRootExtension.embedSlot referenceSecondBetaInSymmetrySlot

def referenceLeftSourceHistorySlot : referenceBetaHistory.DerivationNode :=
  referenceRootExtension.embedSlot referenceSourceInSymmetrySlot

def referenceRightSourceHistorySlot : referenceBetaHistory.DerivationNode :=
  referenceRootExtension.embedSlot referenceSecondSourceInSymmetrySlot

def referenceTargetHistorySlot : referenceBetaHistory.DerivationNode :=
  referenceRootExtension.embedSlot referenceTargetInSymmetrySlot

theorem referenceLeftSourceHistoryExact :
    HEq (referenceBetaHistory.nodes.get referenceLeftSourceHistorySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaSourceTyping) :=
  (referenceRootExtension.embedSlotExact referenceSourceInSymmetrySlot).trans
    referenceSourceInSymmetryExact

theorem referenceRightSourceHistoryExact :
    HEq (referenceBetaHistory.nodes.get referenceRightSourceHistorySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _
        referenceSecondBetaSourceTyping) :=
  (referenceRootExtension.embedSlotExact
    referenceSecondSourceInSymmetrySlot).trans referenceSecondSourceInSymmetryExact

theorem referenceTargetHistoryExact :
    HEq (referenceBetaHistory.nodes.get referenceTargetHistorySlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaTargetTyping) :=
  (referenceRootExtension.embedSlotExact referenceTargetInSymmetrySlot).trans
    referenceTargetInSymmetryExact

theorem referenceLeftBetaHistoryExact :
    HEq (referenceBetaHistory.nodes.get referenceLeftBetaSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceBetaDerivation) :=
  (referenceRootExtension.embedSlotExact
    referenceFirstBetaInSymmetrySlot).trans referenceFirstBetaInSymmetryExact

theorem referenceRightBetaHistoryExact :
    HEq (referenceBetaHistory.nodes.get referenceRightBetaSlot)
      (CheckedRuleSystem.CheckedDerivation.mk _ referenceSecondBetaDerivation) :=
  (referenceRootExtension.embedSlotExact
    referenceSecondBetaInSymmetrySlot).trans referenceSecondBetaInSymmetryExact

theorem referenceLeftBetaRuleExact :
    (referenceBetaHistory.nodeRule referenceLeftBetaSlot).1 =
      .beta referenceBetaPayload := by
  exact congrArg (fun rule => rule.1)
    (referenceBetaHistory.nodeRuleExactOfCheckedExact referenceLeftBetaSlot
      referenceBetaRule referenceBetaPremises referenceLeftBetaHistoryExact)

theorem referenceRightBetaRuleExact :
    (referenceBetaHistory.nodeRule referenceRightBetaSlot).1 =
      .beta referenceSecondBetaPayload := by
  exact congrArg (fun rule => rule.1)
    (referenceBetaHistory.nodeRuleExactOfCheckedExact referenceRightBetaSlot
      referenceSecondBetaRule referenceSecondBetaPremises
      referenceRightBetaHistoryExact)

def referenceLeftBetaOccurrence :
    History.Occurrence referenceBetaHistory.history :=
  referenceBetaHistory.nodeOccurrence referenceLeftBetaSlot

def referenceRightBetaOccurrence :
    History.Occurrence referenceBetaHistory.history :=
  referenceBetaHistory.nodeOccurrence referenceRightBetaSlot

theorem referenceLeftBetaFormationExact :
    referenceBetaHistory.nodeLocatedFormation referenceLeftBetaSlot =
      referenceLeftBetaOccurrence.locatedStep :=
  rfl

theorem referenceRightBetaFormationExact :
    referenceBetaHistory.nodeLocatedFormation referenceRightBetaSlot =
      referenceRightBetaOccurrence.locatedStep :=
  rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseAt
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionAt
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceIdentityAt
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEmptyContext
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEmptyContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceEmptyBaseFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseContext
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseInBaseContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceIdentityBodyTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceIdentityTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionContext
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseInFunctionContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionBaseContext
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionBaseContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseInFunctionBaseContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionInFunctionContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceOuterBody
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceOuterBodyTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceOuterFunctionFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceOuterFunctionTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondOuterBody
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondOuterIdentityBodyTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondOuterBodyTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondOuterFunctionTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaBodyContext
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaBodyContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseInBetaBodyContextFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaBody
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaArgument
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaBodyTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaFunctionFormation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaFunctionTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaPayload
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaSourceTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaTargetTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaDerivation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaPayload
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaSourceTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaTargetTyping
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaDerivation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaSymmetry
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTwoBetaDerivation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceHistoryInitial
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionFormationAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInTargetSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInTargetExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInBetaBaseSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInBetaBaseSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextInBetaBaseSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionFormationInBetaBaseSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInBetaBaseSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInBetaBaseExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInBetaBaseExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextInBetaBaseExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionFormationInBetaBaseExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInBetaBaseExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaRule
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaPremises
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaChecked
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaReferences
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.appendReferenceStep
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaPrefix
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaExtension
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInFirstSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInFirstSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextInFirstSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionFormationInFirstSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInFirstSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInFirstExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInFirstExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceContextInFirstExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFunctionFormationInFirstExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInFirstExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaRule
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaPremises
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaChecked
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaReferences
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaPrefix
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaExtension
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInSecondSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInSecondSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaInSecondSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInSecondSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInSecondExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInSecondExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaInSecondExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInSecondExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryRule
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryPremises
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryChecked
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryReferences
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryPrefix
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryExtension
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetrySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSymmetryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInSymmetrySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInSymmetrySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInSymmetrySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaInSymmetrySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaInSymmetrySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSourceInSymmetryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondSourceInSymmetryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetInSymmetryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFirstBetaInSymmetryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSecondBetaInSymmetryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTransitivityRule
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTransitivityPremises
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTransitivityChecked
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTransitivityReferences
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRootAppend
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRootPrefix
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRootExtension
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRootSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRootExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBetaHistory
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaOccurrence
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightBetaOccurrence
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightBetaSlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftSourceHistorySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightSourceHistorySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetHistorySlot
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftSourceHistoryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightSourceHistoryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTargetHistoryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaHistoryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightBetaHistoryExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaRuleExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightBetaRuleExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceLeftBetaFormationExact
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRightBetaFormationExact
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
