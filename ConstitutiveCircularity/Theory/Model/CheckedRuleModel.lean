import ConstitutiveCircularity.Foundation.ExactTypeTransport
import ConstitutiveCircularity.Theory.Core.TheoryMorphism

/-!
# Proof-relevant models of checked rule systems

A checked model assigns a type of positive satisfaction witnesses to every
judgment and consumes one witness for every ordered premise of an accepted
rule.  Soundness is calculated recursively from the received derivation.
-/

set_option autoImplicit false

universe uSatisfaction

/-- Ordered proof-relevant satisfaction witnesses for a list of judgments. -/
def CheckedSatisfactionList
    {Judgment : Type}
    (Satisfaction : Judgment → Type uSatisfaction) :
    List Judgment → Type uSatisfaction
  | [] => ULift.{uSatisfaction, 0} Unit
  | head :: tail =>
      Satisfaction head × CheckedSatisfactionList Satisfaction tail

/-- Transport a satisfaction witness along exact judgment equality. -/
def transportCheckedSatisfaction
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {left right : Judgment}
    (exact : left = right) : Satisfaction left → Satisfaction right :=
  exact ▸ id

namespace CheckedSatisfactionList

/-- Exact cons equality assembled from the exact head and tail equalities. -/
theorem consEquality
    {Judgment : Type}
    {leftHead rightHead : Judgment}
    {leftTail rightTail : List Judgment}
    (headExact : leftHead = rightHead)
    (tailExact : leftTail = rightTail) :
    leftHead :: leftTail = rightHead :: rightTail :=
  (congrArg (fun head => head :: leftTail) headExact).trans
    (congrArg (List.cons rightHead) tailExact)

/-- Transport an ordered satisfaction family along exact list equality. -/
def transport
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {left right : List Judgment}
    (exact : left = right) :
    CheckedSatisfactionList Satisfaction left →
      CheckedSatisfactionList Satisfaction right :=
  exact ▸ id

theorem transport_consEquality
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {leftHead rightHead : Judgment}
    {leftTail rightTail : List Judgment}
    (headExact : leftHead = rightHead)
    (tailExact : leftTail = rightTail)
    (witnesses : CheckedSatisfactionList Satisfaction
      (leftHead :: leftTail)) :
    transport (consEquality headExact tailExact) witnesses =
      (transportCheckedSatisfaction headExact witnesses.1,
        transport tailExact witnesses.2) := by
  cases headExact
  cases tailExact
  rfl

@[simp] theorem transport_reverse_forward
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {left right : List Judgment}
    (exact : left = right)
    (witnesses : CheckedSatisfactionList Satisfaction left) :
    transport exact.symm (transport exact witnesses) = witnesses := by
  cases exact
  rfl

@[simp] theorem transport_forward_reverse
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {left right : List Judgment}
    (exact : left = right)
    (witnesses : CheckedSatisfactionList Satisfaction right) :
    transport exact (transport exact.symm witnesses) = witnesses := by
  cases exact
  rfl

theorem transport_trans
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {first second third : List Judgment}
    (firstExact : first = second)
    (secondExact : second = third)
    (witnesses : CheckedSatisfactionList Satisfaction first) :
    transport secondExact (transport firstExact witnesses) =
      transport (firstExact.trans secondExact) witnesses := by
  cases firstExact
  cases secondExact
  rfl

/-- Reindex every retained witness along a judgment map without changing its
order. -/
def reindex
    {SourceJudgment TargetJudgment : Type}
    {Satisfaction : TargetJudgment → Type uSatisfaction}
    (mapJudgment : SourceJudgment → TargetJudgment) :
    {judgments : List SourceJudgment} →
    CheckedSatisfactionList
      (fun judgment => Satisfaction (mapJudgment judgment)) judgments →
    CheckedSatisfactionList Satisfaction (judgments.map mapJudgment)
  | [], _ => ⟨()⟩
  | _ :: _, witnesses =>
      (witnesses.1, reindex mapJudgment witnesses.2)

/-- Exact ordered reindexing induced by exact pointwise transports. -/
def exactReindex
    {SourceJudgment TargetJudgment : Type}
    {SourceSatisfaction : SourceJudgment → Type uSatisfaction}
    {TargetSatisfaction : TargetJudgment → Type uSatisfaction}
    (mapJudgment : SourceJudgment → TargetJudgment)
    (atJudgment : (judgment : SourceJudgment) →
      ExactTypeTransport (SourceSatisfaction judgment)
        (TargetSatisfaction (mapJudgment judgment))) :
    (judgments : List SourceJudgment) →
      ExactTypeTransport
        (CheckedSatisfactionList SourceSatisfaction judgments)
        (CheckedSatisfactionList TargetSatisfaction
          (judgments.map mapJudgment))
  | [] => ExactTypeTransport.reflexive _
  | head :: tail =>
      let headTransport := atJudgment head
      let tailTransport := exactReindex mapJudgment atJudgment tail
      { forward := fun witnesses =>
          (headTransport.forward witnesses.1,
            tailTransport.forward witnesses.2)
        backward := fun witnesses =>
          (headTransport.backward witnesses.1,
            tailTransport.backward witnesses.2)
        forwardBackward := by
          intro witnesses
          cases witnesses with
          | mk headWitness tailWitness =>
              change
                (headTransport.backward
                    (headTransport.forward headWitness),
                  tailTransport.backward
                    (tailTransport.forward tailWitness)) =
                  (headWitness, tailWitness)
              rw [headTransport.forwardBackward,
                tailTransport.forwardBackward]
        backwardForward := by
          intro witnesses
          cases witnesses with
          | mk headWitness tailWitness =>
              change
                (headTransport.forward
                    (headTransport.backward headWitness),
                  tailTransport.forward
                    (tailTransport.backward tailWitness)) =
                  (headWitness, tailWitness)
              rw [headTransport.backwardForward,
                tailTransport.backwardForward] }

/-- Exact pointwise transport of an ordered satisfaction family without
changing its judgment indices. -/
def exactPointwise
    {Judgment : Type}
    {SourceSatisfaction TargetSatisfaction : Judgment → Type uSatisfaction}
    (atJudgment : (judgment : Judgment) →
      ExactTypeTransport (SourceSatisfaction judgment)
        (TargetSatisfaction judgment)) :
    (judgments : List Judgment) →
      ExactTypeTransport
        (CheckedSatisfactionList SourceSatisfaction judgments)
        (CheckedSatisfactionList TargetSatisfaction judgments)
  | [] => ExactTypeTransport.reflexive _
  | head :: tail =>
      let headTransport := atJudgment head
      let tailTransport := exactPointwise atJudgment tail
      { forward := fun witnesses =>
          (headTransport.forward witnesses.1,
            tailTransport.forward witnesses.2)
        backward := fun witnesses =>
          (headTransport.backward witnesses.1,
            tailTransport.backward witnesses.2)
        forwardBackward := by
          intro witnesses
          cases witnesses with
          | mk headWitness tailWitness =>
              change
                (headTransport.backward
                    (headTransport.forward headWitness),
                  tailTransport.backward
                    (tailTransport.forward tailWitness)) =
                  (headWitness, tailWitness)
              rw [headTransport.forwardBackward,
                tailTransport.forwardBackward]
        backwardForward := by
          intro witnesses
          cases witnesses with
          | mk headWitness tailWitness =>
              change
                (headTransport.forward
                    (headTransport.backward headWitness),
                  tailTransport.forward
                    (tailTransport.backward tailWitness)) =
                  (headWitness, tailWitness)
              rw [headTransport.backwardForward,
                tailTransport.backwardForward] }

theorem exactPointwise_reflexive_forward
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction} :
    (judgments : List Judgment) →
    (witnesses : CheckedSatisfactionList Satisfaction judgments) →
      (exactPointwise
        (fun judgment => ExactTypeTransport.reflexive
          (Satisfaction judgment)) judgments).forward witnesses = witnesses
  | [], witnesses => by
      cases witnesses
      rfl
  | _ :: _, witnesses => by
      cases witnesses with
      | mk headWitness tailWitness =>
          change
            (headWitness,
              (exactPointwise
                (fun judgment => ExactTypeTransport.reflexive
                  (Satisfaction judgment)) _).forward tailWitness) =
              (headWitness, tailWitness)
          rw [exactPointwise_reflexive_forward]

theorem exactReindex_reflexive_forward
    {SourceJudgment TargetJudgment : Type}
    {Satisfaction : TargetJudgment → Type uSatisfaction}
    (mapJudgment : SourceJudgment → TargetJudgment) :
    (judgments : List SourceJudgment) →
    (witnesses : CheckedSatisfactionList
      (fun judgment => Satisfaction (mapJudgment judgment)) judgments) →
      (exactReindex mapJudgment
        (fun judgment => ExactTypeTransport.reflexive
          (Satisfaction (mapJudgment judgment))) judgments).forward witnesses =
        reindex mapJudgment witnesses
  | [], witnesses => by
      cases witnesses
      rfl
  | _ :: _, witnesses => by
      cases witnesses with
      | mk headWitness tailWitness =>
          change
            (headWitness,
              (exactReindex mapJudgment
                (fun judgment => ExactTypeTransport.reflexive
                  (Satisfaction (mapJudgment judgment))) _).forward
                tailWitness) =
              (headWitness, reindex mapJudgment tailWitness)
          rw [exactReindex_reflexive_forward]

theorem exactReindex_forward_transport
    {SourceJudgment TargetJudgment : Type}
    {SourceSatisfaction : SourceJudgment → Type uSatisfaction}
    {TargetSatisfaction : TargetJudgment → Type uSatisfaction}
    (mapJudgment : SourceJudgment → TargetJudgment)
    (atJudgment : (judgment : SourceJudgment) →
      ExactTypeTransport (SourceSatisfaction judgment)
        (TargetSatisfaction (mapJudgment judgment)))
    {left right : List SourceJudgment}
    (exact : left = right)
    (witnesses : CheckedSatisfactionList SourceSatisfaction left) :
    (exactReindex mapJudgment atJudgment right).forward
        (transport exact witnesses) =
      transport (congrArg (List.map mapJudgment) exact)
        ((exactReindex mapJudgment atJudgment left).forward witnesses) := by
  cases exact
  rfl

end CheckedSatisfactionList

/-- A proof-relevant model of one checked rule system. -/
structure CheckedRuleModel
    {Judgment : Type}
    (system : CheckedRuleSystem Judgment) :
    Type (uSatisfaction + 1) where
  Satisfaction : Judgment → Type uSatisfaction
  ruleSound :
    (rule : system.Rule) →
    CheckedSatisfactionList Satisfaction (system.premises rule) →
      Satisfaction (system.conclusion rule)

mutual
  /-- Satisfaction calculated from the exact received derivation. -/
  def checkedDerivationSatisfaction
      {Judgment : Type}
      {system : CheckedRuleSystem Judgment}
      (model : CheckedRuleModel.{uSatisfaction} system) :
      {judgment : Judgment} →
      system.Derivation judgment → model.Satisfaction judgment
    | _, .apply rule premises =>
        model.ruleSound rule
          (checkedDerivationListSatisfaction model premises)

  /-- Ordered premise satisfactions calculated from the received derivation
  list. -/
  def checkedDerivationListSatisfaction
      {Judgment : Type}
      {system : CheckedRuleSystem Judgment}
      (model : CheckedRuleModel.{uSatisfaction} system) :
      {judgments : List Judgment} →
      system.DerivationList judgments →
        CheckedSatisfactionList model.Satisfaction judgments
    | [], .nil => ⟨()⟩
    | _ :: _, .cons head tail =>
        (checkedDerivationSatisfaction model head,
          checkedDerivationListSatisfaction model tail)
end

theorem checkedDerivationSatisfaction_transport
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    (model : CheckedRuleModel.{uSatisfaction} system)
    {left right : Judgment}
    (exact : left = right)
    (derivation : system.Derivation left) :
    checkedDerivationSatisfaction model
        (TheoryMorphism.transportDerivation exact derivation) =
      transportCheckedSatisfaction exact
        (checkedDerivationSatisfaction model derivation) := by
  cases exact
  rfl

theorem checkedDerivationListSatisfaction_transport
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    (model : CheckedRuleModel.{uSatisfaction} system)
    {left right : List Judgment}
    (exact : left = right)
    (derivations : system.DerivationList left) :
    checkedDerivationListSatisfaction model
        (CheckedRuleSystem.DerivationList.transport
          (system := system) exact derivations) =
      CheckedSatisfactionList.transport exact
        (checkedDerivationListSatisfaction model derivations) := by
  cases exact
  rfl

/-- Exact transport of checked models along a received theory morphism. -/
structure ExactCheckedModelTransport
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    (sourceModel : CheckedRuleModel.{uSatisfaction} Source)
    (targetModel : CheckedRuleModel.{uSatisfaction} Target) where
  satisfactionAt : (judgment : SourceJudgment) →
    ExactTypeTransport (sourceModel.Satisfaction judgment)
      (targetModel.Satisfaction (morphism.mapJudgment judgment))
  ruleSoundAt :
    (rule : Source.Rule) →
    (premises : CheckedSatisfactionList sourceModel.Satisfaction
      (Source.premises rule)) →
      (satisfactionAt (Source.conclusion rule)).forward
          (sourceModel.ruleSound rule premises) =
        transportCheckedSatisfaction (morphism.conclusionExact rule).symm
          (targetModel.ruleSound (morphism.mapRule rule)
            (CheckedSatisfactionList.transport
              (morphism.premisesExact rule)
              ((CheckedSatisfactionList.exactReindex morphism.mapJudgment
                satisfactionAt (Source.premises rule)).forward premises)))

/-- Pointwise exact agreement of two models of the same checked system. -/
structure ExactCheckedModelAgreement
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    (left right : CheckedRuleModel.{uSatisfaction} system) where
  satisfactionAt : (judgment : Judgment) →
    ExactTypeTransport (left.Satisfaction judgment)
      (right.Satisfaction judgment)
  ruleSoundAt :
    (rule : system.Rule) →
    (premises : CheckedSatisfactionList left.Satisfaction
      (system.premises rule)) →
      (satisfactionAt (system.conclusion rule)).forward
          (left.ruleSound rule premises) =
        right.ruleSound rule
          ((CheckedSatisfactionList.exactPointwise satisfactionAt
            (system.premises rule)).forward premises)

mutual
  /-- Naturality of calculated satisfaction on one received derivation. -/
  theorem exactCheckedModelTransport_derivationSatisfaction
      {SourceJudgment TargetJudgment : Type}
      {Source : CheckedRuleSystem SourceJudgment}
      {Target : CheckedRuleSystem TargetJudgment}
      (morphism : TheoryMorphism Source Target)
      (sourceModel : CheckedRuleModel.{uSatisfaction} Source)
      (targetModel : CheckedRuleModel.{uSatisfaction} Target)
      (transport : ExactCheckedModelTransport morphism sourceModel targetModel)
      {judgment : SourceJudgment}
      (derivation : Source.Derivation judgment) :
      (transport.satisfactionAt judgment).forward
          (checkedDerivationSatisfaction sourceModel derivation) =
        checkedDerivationSatisfaction targetModel
          (morphism.mapDerivation derivation) := by
    cases derivation with
    | apply rule premises =>
        change
          (transport.satisfactionAt (Source.conclusion rule)).forward
              (sourceModel.ruleSound rule
                (checkedDerivationListSatisfaction sourceModel premises)) =
            checkedDerivationSatisfaction targetModel
              (morphism.mapDerivation
                (CheckedRuleSystem.Derivation.apply rule premises))
        unfold TheoryMorphism.mapDerivation
        rw [checkedDerivationSatisfaction_transport]
        change
          (transport.satisfactionAt (Source.conclusion rule)).forward
              (sourceModel.ruleSound rule
                (checkedDerivationListSatisfaction sourceModel premises)) =
            transportCheckedSatisfaction
              (morphism.conclusionExact rule).symm
              (targetModel.ruleSound (morphism.mapRule rule)
                (checkedDerivationListSatisfaction targetModel
                  (CheckedRuleSystem.DerivationList.transport
                    (system := Target) (morphism.premisesExact rule)
                    (morphism.mapDerivationList premises))))
        rw [checkedDerivationListSatisfaction_transport]
        rw [← exactCheckedModelTransport_derivationListSatisfaction
          morphism sourceModel targetModel transport premises]
        exact transport.ruleSoundAt rule
          (checkedDerivationListSatisfaction sourceModel premises)

  /-- Naturality of the ordered premise satisfactions calculated from a
  received derivation list. -/
  theorem exactCheckedModelTransport_derivationListSatisfaction
      {SourceJudgment TargetJudgment : Type}
      {Source : CheckedRuleSystem SourceJudgment}
      {Target : CheckedRuleSystem TargetJudgment}
      (morphism : TheoryMorphism Source Target)
      (sourceModel : CheckedRuleModel.{uSatisfaction} Source)
      (targetModel : CheckedRuleModel.{uSatisfaction} Target)
      (transport : ExactCheckedModelTransport morphism sourceModel targetModel)
      {judgments : List SourceJudgment}
      (derivations : Source.DerivationList judgments) :
      (CheckedSatisfactionList.exactReindex morphism.mapJudgment
          transport.satisfactionAt judgments).forward
          (checkedDerivationListSatisfaction sourceModel derivations) =
        checkedDerivationListSatisfaction targetModel
          (morphism.mapDerivationList derivations) := by
    cases derivations with
    | nil => rfl
    | cons head tail =>
        unfold checkedDerivationListSatisfaction
        unfold TheoryMorphism.mapDerivationList
        unfold CheckedSatisfactionList.exactReindex
        apply Prod.ext
        · exact exactCheckedModelTransport_derivationSatisfaction
            morphism sourceModel targetModel transport head
        · exact exactCheckedModelTransport_derivationListSatisfaction
            morphism sourceModel targetModel transport tail
end

mutual
  /-- Naturality of calculated satisfaction under exact agreement of models
  of the same checked system. -/
  theorem exactCheckedModelAgreement_derivationSatisfaction
      {Judgment : Type}
      {system : CheckedRuleSystem Judgment}
      (left right : CheckedRuleModel.{uSatisfaction} system)
      (agreement : ExactCheckedModelAgreement left right)
      {judgment : Judgment}
      (derivation : system.Derivation judgment) :
      (agreement.satisfactionAt judgment).forward
          (checkedDerivationSatisfaction left derivation) =
        checkedDerivationSatisfaction right derivation := by
    cases derivation with
    | apply rule premises =>
        change
          (agreement.satisfactionAt (system.conclusion rule)).forward
              (left.ruleSound rule
                (checkedDerivationListSatisfaction left premises)) =
            right.ruleSound rule
              (checkedDerivationListSatisfaction right premises)
        rw [← exactCheckedModelAgreement_derivationListSatisfaction
          left right agreement premises]
        exact agreement.ruleSoundAt rule
          (checkedDerivationListSatisfaction left premises)

  /-- Naturality of the ordered premise satisfactions under exact agreement
  of models of the same checked system. -/
  theorem exactCheckedModelAgreement_derivationListSatisfaction
      {Judgment : Type}
      {system : CheckedRuleSystem Judgment}
      (left right : CheckedRuleModel.{uSatisfaction} system)
      (agreement : ExactCheckedModelAgreement left right)
      {judgments : List Judgment}
      (derivations : system.DerivationList judgments) :
      (CheckedSatisfactionList.exactPointwise agreement.satisfactionAt
        judgments).forward
          (checkedDerivationListSatisfaction left derivations) =
        checkedDerivationListSatisfaction right derivations := by
    cases derivations with
    | nil => rfl
    | cons head tail =>
        unfold checkedDerivationListSatisfaction
          CheckedSatisfactionList.exactPointwise
        apply Prod.ext
        · exact exactCheckedModelAgreement_derivationSatisfaction
            left right agreement head
        · exact exactCheckedModelAgreement_derivationListSatisfaction
            left right agreement tail
end

@[simp] theorem transportCheckedSatisfaction_reverse_forward
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {left right : Judgment}
    (exact : left = right)
    (witness : Satisfaction left) :
    transportCheckedSatisfaction exact.symm
        (transportCheckedSatisfaction exact witness) = witness := by
  cases exact
  rfl

@[simp] theorem transportCheckedSatisfaction_forward_reverse
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {left right : Judgment}
    (exact : left = right)
    (witness : Satisfaction right) :
    transportCheckedSatisfaction exact
        (transportCheckedSatisfaction exact.symm witness) = witness := by
  cases exact
  rfl

theorem transportCheckedSatisfaction_trans
    {Judgment : Type}
    {Satisfaction : Judgment → Type uSatisfaction}
    {first second third : Judgment}
    (firstExact : first = second)
    (secondExact : second = third)
    (witness : Satisfaction first) :
    transportCheckedSatisfaction secondExact
        (transportCheckedSatisfaction firstExact witness) =
      transportCheckedSatisfaction (firstExact.trans secondExact) witness := by
  cases firstExact
  cases secondExact
  rfl

namespace CheckedRuleModel

/-- Contravariant reduct of a model along a theory morphism. -/
def reduct
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    (model : CheckedRuleModel.{uSatisfaction} Target) :
    CheckedRuleModel.{uSatisfaction} Source where
  Satisfaction := fun judgment => model.Satisfaction (morphism.mapJudgment judgment)
  ruleSound := fun rule witnesses =>
    let mapped := CheckedSatisfactionList.reindex
      morphism.mapJudgment witnesses
    let atTargetPremises := CheckedSatisfactionList.transport
      (morphism.premisesExact rule) mapped
    let result := model.ruleSound (morphism.mapRule rule) atTargetPremises
    transportCheckedSatisfaction
      (morphism.conclusionExact rule).symm result

/-- The generic reduct is connected to its target model by the canonical
pointwise exact transport. -/
def reductExactTransport
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    (model : CheckedRuleModel.{uSatisfaction} Target) :
    ExactCheckedModelTransport morphism (reduct morphism model) model where
  satisfactionAt := fun judgment => ExactTypeTransport.reflexive
    (model.Satisfaction (morphism.mapJudgment judgment))
  ruleSoundAt := by
    intro rule premises
    unfold reduct at premises ⊢
    rw [CheckedSatisfactionList.exactReindex_reflexive_forward]
    rfl

/-- The correction calculated by the generic reduct commutes pointwise with
the recursive map of the received derivation. -/
theorem reduct_derivationSatisfaction
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (morphism : TheoryMorphism Source Target)
    (model : CheckedRuleModel.{uSatisfaction} Target)
    {judgment : SourceJudgment}
    (derivation : Source.Derivation judgment) :
    checkedDerivationSatisfaction (reduct morphism model) derivation =
      checkedDerivationSatisfaction model
        (morphism.mapDerivation derivation) :=
  exactCheckedModelTransport_derivationSatisfaction morphism
    (reduct morphism model) model (reductExactTransport morphism model)
    derivation

end CheckedRuleModel

/- AXIOM_AUDIT_BEGIN -/
#print axioms CheckedSatisfactionList
#print axioms CheckedSatisfactionList.consEquality
#print axioms CheckedSatisfactionList.transport
#print axioms CheckedSatisfactionList.transport_consEquality
#print axioms CheckedSatisfactionList.transport_reverse_forward
#print axioms CheckedSatisfactionList.transport_forward_reverse
#print axioms CheckedSatisfactionList.transport_trans
#print axioms CheckedSatisfactionList.reindex
#print axioms CheckedSatisfactionList.exactReindex
#print axioms CheckedSatisfactionList.exactPointwise
#print axioms CheckedSatisfactionList.exactPointwise_reflexive_forward
#print axioms CheckedSatisfactionList.exactReindex_reflexive_forward
#print axioms CheckedSatisfactionList.exactReindex_forward_transport
#print axioms CheckedRuleModel
#print axioms checkedDerivationSatisfaction
#print axioms checkedDerivationListSatisfaction
#print axioms checkedDerivationSatisfaction_transport
#print axioms checkedDerivationListSatisfaction_transport
#print axioms ExactCheckedModelTransport
#print axioms ExactCheckedModelAgreement
#print axioms exactCheckedModelTransport_derivationSatisfaction
#print axioms exactCheckedModelTransport_derivationListSatisfaction
#print axioms exactCheckedModelAgreement_derivationSatisfaction
#print axioms exactCheckedModelAgreement_derivationListSatisfaction
#print axioms transportCheckedSatisfaction
#print axioms transportCheckedSatisfaction_reverse_forward
#print axioms transportCheckedSatisfaction_forward_reverse
#print axioms transportCheckedSatisfaction_trans
#print axioms CheckedRuleModel.reduct
#print axioms CheckedRuleModel.reductExactTransport
#print axioms CheckedRuleModel.reduct_derivationSatisfaction
/- AXIOM_AUDIT_END -/
