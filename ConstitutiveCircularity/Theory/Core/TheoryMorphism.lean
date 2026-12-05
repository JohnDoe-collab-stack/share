import ConstitutiveCircularity.Theory.Core.DerivationCode

/-!
# Morphisms of checked rule systems

A morphism maps judgments and accepted rules, with exact pointwise laws for
premises and conclusions.  Derivation transport is calculated recursively from
those fields.
-/

structure TheoryMorphism
    {SourceJudgment TargetJudgment : Type}
    (Source : CheckedRuleSystem SourceJudgment)
    (Target : CheckedRuleSystem TargetJudgment) where
  mapJudgment : SourceJudgment → TargetJudgment
  mapRule : Source.Rule → Target.Rule
  premisesExact :
    (rule : Source.Rule) →
      List.map mapJudgment (Source.premises rule) =
        Target.premises (mapRule rule)
  conclusionExact :
    (rule : Source.Rule) →
      mapJudgment (Source.conclusion rule) = Target.conclusion (mapRule rule)

namespace TheoryMorphism

variable {SourceJudgment MiddleJudgment TargetJudgment : Type}
variable {Source : CheckedRuleSystem SourceJudgment}
variable {Middle : CheckedRuleSystem MiddleJudgment}
variable {Target : CheckedRuleSystem TargetJudgment}

def transportDerivation {judgment otherJudgment : TargetJudgment}
    (exact : judgment = otherJudgment) :
    Target.Derivation judgment → Target.Derivation otherJudgment :=
  exact ▸ id

mutual
  def mapDerivationList (morphism : TheoryMorphism Source Target) :
      {judgments : List SourceJudgment} →
      Source.DerivationList judgments →
        Target.DerivationList (judgments.map morphism.mapJudgment)
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (mapDerivation morphism head) (mapDerivationList morphism tail)

  def mapDerivation (morphism : TheoryMorphism Source Target) :
      {judgment : SourceJudgment} → Source.Derivation judgment →
        Target.Derivation (morphism.mapJudgment judgment)
    | _, .apply rule premises =>
        transportDerivation (morphism.conclusionExact rule).symm
          (.apply (morphism.mapRule rule)
            (CheckedRuleSystem.DerivationList.transport
              (system := Target) (morphism.premisesExact rule)
              (mapDerivationList morphism premises)))
end

def mapCheckedDerivation (morphism : TheoryMorphism Source Target)
    (checked : Source.CheckedDerivation) : Target.CheckedDerivation :=
  ⟨morphism.mapJudgment checked.judgment,
    morphism.mapDerivation checked.derivation⟩

theorem mapIdentityList {Carrier : Type} (values : List Carrier) :
    values.map (fun value => value) = values := by
  induction values with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg (List.cons head) inductionHypothesis

theorem mapCompositionList
    {First Second Third : Type}
    (first : First → Second)
    (second : Second → Third)
    (values : List First) :
    List.map (fun value => second (first value)) values =
      List.map second (List.map first values) := by
  induction values with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      exact congrArg (List.cons (second (first head))) inductionHypothesis

abbrev identityMorphism (system : CheckedRuleSystem SourceJudgment) :
    TheoryMorphism system system where
  mapJudgment := fun judgment => judgment
  mapRule := fun rule => rule
  premisesExact rule := mapIdentityList (system.premises rule)
  conclusionExact _ := rfl

abbrev composeMorphism
    (first : TheoryMorphism Source Middle)
    (second : TheoryMorphism Middle Target) :
    TheoryMorphism Source Target where
  mapJudgment := fun judgment => second.mapJudgment (first.mapJudgment judgment)
  mapRule := fun rule => second.mapRule (first.mapRule rule)
  premisesExact rule := by
    rw [← second.premisesExact (first.mapRule rule)]
    rw [← first.premisesExact rule]
    change
      List.map (second.mapJudgment ∘ first.mapJudgment)
          (Source.premises rule) =
        List.map second.mapJudgment
          (List.map first.mapJudgment (Source.premises rule))
    exact mapCompositionList first.mapJudgment second.mapJudgment
      (Source.premises rule)
  conclusionExact rule := by
    rw [← second.conclusionExact (first.mapRule rule)]
    rw [← first.conclusionExact rule]

theorem identityMorphism_mapJudgment
    (system : CheckedRuleSystem SourceJudgment)
    (judgment : SourceJudgment) :
    (identityMorphism system).mapJudgment judgment = judgment := rfl

theorem identityMorphism_mapRule
    (system : CheckedRuleSystem SourceJudgment)
    (rule : system.Rule) :
    (identityMorphism system).mapRule rule = rule := rfl

theorem composeMorphism_mapJudgment
    (first : TheoryMorphism Source Middle)
    (second : TheoryMorphism Middle Target)
    (judgment : SourceJudgment) :
    (composeMorphism first second).mapJudgment judgment =
      second.mapJudgment (first.mapJudgment judgment) := rfl

theorem composeMorphism_mapRule
    (first : TheoryMorphism Source Middle)
    (second : TheoryMorphism Middle Target)
    (rule : Source.Rule) :
    (composeMorphism first second).mapRule rule =
      second.mapRule (first.mapRule rule) := rfl

theorem mapDerivationList_transport
    (morphism : TheoryMorphism Source Target)
    {left right : List SourceJudgment}
    (exact : left = right)
    (derivations : Source.DerivationList left) :
    morphism.mapDerivationList
        (CheckedRuleSystem.DerivationList.transport
          (system := Source) exact derivations) =
      CheckedRuleSystem.DerivationList.transport (system := Target)
        (congrArg (List.map morphism.mapJudgment) exact)
        (morphism.mapDerivationList derivations) := by
  cases exact
  rfl

theorem mapDerivation_transport
    (morphism : TheoryMorphism Source Target)
    {left right : SourceJudgment}
    (exact : left = right)
    (derivation : Source.Derivation left) :
    morphism.mapDerivation (transportDerivation exact derivation) =
      transportDerivation (congrArg morphism.mapJudgment exact)
        (morphism.mapDerivation derivation) := by
  cases exact
  rfl

theorem transportDerivationList_trans
    {first second third : List TargetJudgment}
    (firstExact : first = second)
    (secondExact : second = third)
    (derivations : Target.DerivationList first) :
    CheckedRuleSystem.DerivationList.transport (system := Target) secondExact
        (CheckedRuleSystem.DerivationList.transport
          (system := Target) firstExact derivations) =
      CheckedRuleSystem.DerivationList.transport
        (system := Target) (firstExact.trans secondExact) derivations := by
  cases firstExact
  cases secondExact
  rfl

theorem transportDerivation_trans
    {first second third : TargetJudgment}
    (firstExact : first = second)
    (secondExact : second = third)
    (derivation : Target.Derivation first) :
    transportDerivation secondExact
        (transportDerivation firstExact derivation) =
      transportDerivation (firstExact.trans secondExact) derivation := by
  cases firstExact
  cases secondExact
  rfl

theorem transportDerivationList_proof_irrel
    {left right : List TargetJudgment}
    (firstExact secondExact : left = right)
    (derivations : Target.DerivationList left) :
    CheckedRuleSystem.DerivationList.transport
        (system := Target) firstExact derivations =
      CheckedRuleSystem.DerivationList.transport
        (system := Target) secondExact derivations := by
  have sameProof : firstExact = secondExact := Subsingleton.elim _ _
  cases sameProof
  rfl

theorem transportDerivation_proof_irrel
    {left right : TargetJudgment}
    (firstExact secondExact : left = right)
    (derivation : Target.Derivation left) :
    transportDerivation firstExact derivation =
      transportDerivation secondExact derivation := by
  have sameProof : firstExact = secondExact := Subsingleton.elim _ _
  cases sameProof
  rfl

theorem listConsExact
    {Carrier : Type}
    {leftHead rightHead : Carrier}
    {leftTail rightTail : List Carrier}
    (headExact : leftHead = rightHead)
    (tailExact : leftTail = rightTail) :
    leftHead :: leftTail = rightHead :: rightTail := by
  cases headExact
  cases tailExact
  rfl

theorem transportDerivationList_cons
    {leftHead rightHead : TargetJudgment}
    {leftTail rightTail : List TargetJudgment}
    (headExact : leftHead = rightHead)
    (tailExact : leftTail = rightTail)
    (head : Target.Derivation leftHead)
    (tail : Target.DerivationList leftTail) :
    CheckedRuleSystem.DerivationList.transport (system := Target)
        (listConsExact headExact tailExact)
        (.cons head tail) =
      .cons
        (transportDerivation headExact head)
        (CheckedRuleSystem.DerivationList.transport
          (system := Target) tailExact tail) := by
  cases headExact
  cases tailExact
  rfl

theorem mapList_pointwise
    {SourceCarrier TargetCarrier : Type}
    {left right : SourceCarrier → TargetCarrier}
    (exact : (value : SourceCarrier) → left value = right value)
    (values : List SourceCarrier) :
    List.map left values = List.map right values := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      exact listConsExact (exact head) ih

theorem derivationList_cons_heq
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    {leftHeadJudgment rightHeadJudgment : Judgment}
    {leftTailJudgments rightTailJudgments : List Judgment}
    {leftHead : system.Derivation leftHeadJudgment}
    {rightHead : system.Derivation rightHeadJudgment}
    {leftTail : system.DerivationList leftTailJudgments}
    {rightTail : system.DerivationList rightTailJudgments}
    (headJudgmentExact : leftHeadJudgment = rightHeadJudgment)
    (tailJudgmentsExact : leftTailJudgments = rightTailJudgments)
    (headExact : HEq leftHead rightHead)
    (tailExact : HEq leftTail rightTail) :
    HEq (CheckedRuleSystem.DerivationList.cons leftHead leftTail)
      (CheckedRuleSystem.DerivationList.cons rightHead rightTail) := by
  cases headJudgmentExact
  cases tailJudgmentsExact
  cases headExact
  cases tailExact
  rfl

theorem transported_apply_heq
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    {leftJudgment rightJudgment : Judgment}
    {leftRule rightRule : system.Rule}
    {leftPremiseJudgments rightPremiseJudgments : List Judgment}
    (leftPremises : system.DerivationList leftPremiseJudgments)
    (rightPremises : system.DerivationList rightPremiseJudgments)
    (leftPremisesExact :
      leftPremiseJudgments = system.premises leftRule)
    (rightPremisesExact :
      rightPremiseJudgments = system.premises rightRule)
    (leftConclusionExact :
      leftJudgment = system.conclusion leftRule)
    (rightConclusionExact :
      rightJudgment = system.conclusion rightRule)
    (judgmentExact : leftJudgment = rightJudgment)
    (ruleExact : leftRule = rightRule)
    (premiseJudgmentsExact :
      leftPremiseJudgments = rightPremiseJudgments)
    (premisesExact : HEq leftPremises rightPremises) :
    HEq
      (transportDerivation leftConclusionExact.symm
        (.apply leftRule
          (CheckedRuleSystem.DerivationList.transport
            (system := system) leftPremisesExact leftPremises)))
      (transportDerivation rightConclusionExact.symm
        (.apply rightRule
          (CheckedRuleSystem.DerivationList.transport
            (system := system) rightPremisesExact rightPremises))) := by
  cases judgmentExact
  cases ruleExact
  cases premiseJudgmentsExact
  cases premisesExact
  rfl

theorem mapDerivation_heq_of_pointwise
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (left right : TheoryMorphism Source Target)
    (judgmentExact : (judgment : SourceJudgment) →
      left.mapJudgment judgment = right.mapJudgment judgment)
    (ruleExact : (rule : Source.Rule) →
      left.mapRule rule = right.mapRule rule)
    {judgment : SourceJudgment}
    (derivation : Source.Derivation judgment) :
    HEq (left.mapDerivation derivation) (right.mapDerivation derivation) := by
  refine CheckedRuleSystem.Derivation.rec
    (motive_1 := fun judgments derivations =>
      HEq (left.mapDerivationList derivations)
        (right.mapDerivationList derivations))
    (motive_2 := fun _ oneDerivation =>
      HEq (left.mapDerivation oneDerivation)
        (right.mapDerivation oneDerivation))
    ?_ ?_ ?_ derivation
  · rfl
  · intro headJudgment tailJudgments head tail headExact tailExact
    simp only [mapDerivationList]
    exact derivationList_cons_heq
      (judgmentExact headJudgment)
      (mapList_pointwise judgmentExact tailJudgments)
      headExact tailExact
  · intro rule premises premisesExact
    simp only [mapDerivation]
    exact transported_apply_heq
      (left.mapDerivationList premises)
      (right.mapDerivationList premises)
      (left.premisesExact rule) (right.premisesExact rule)
      (left.conclusionExact rule) (right.conclusionExact rule)
      (judgmentExact (Source.conclusion rule)) (ruleExact rule)
      (mapList_pointwise judgmentExact (Source.premises rule)) premisesExact

theorem checkedDerivation_eq_of_components
    {Judgment : Type}
    {system : CheckedRuleSystem Judgment}
    {leftJudgment rightJudgment : Judgment}
    {leftDerivation : system.Derivation leftJudgment}
    {rightDerivation : system.Derivation rightJudgment}
    (judgmentExact : leftJudgment = rightJudgment)
    (derivationExact : HEq leftDerivation rightDerivation) :
    (CheckedRuleSystem.CheckedDerivation.mk leftJudgment leftDerivation) =
      (CheckedRuleSystem.CheckedDerivation.mk
        rightJudgment rightDerivation) := by
  cases judgmentExact
  cases derivationExact
  rfl

theorem mapCheckedDerivation_eq_of_pointwise
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (left right : TheoryMorphism Source Target)
    (judgmentExact : (judgment : SourceJudgment) →
      left.mapJudgment judgment = right.mapJudgment judgment)
    (ruleExact : (rule : Source.Rule) →
      left.mapRule rule = right.mapRule rule)
    (checked : Source.CheckedDerivation) :
    left.mapCheckedDerivation checked = right.mapCheckedDerivation checked := by
  rcases checked with ⟨judgment, derivation⟩
  exact checkedDerivation_eq_of_components (judgmentExact judgment)
    (mapDerivation_heq_of_pointwise left right
      judgmentExact ruleExact derivation)

theorem mapDerivation_identity
    {judgment : SourceJudgment}
    (derivation : Source.Derivation judgment) :
    (identityMorphism Source).mapDerivation derivation = derivation := by
  refine CheckedRuleSystem.Derivation.rec
    (motive_1 := fun judgments derivations =>
      CheckedRuleSystem.DerivationList.transport (system := Source)
          (mapIdentityList judgments)
          ((identityMorphism Source).mapDerivationList derivations) =
        derivations)
    (motive_2 := fun _ oneDerivation =>
      (identityMorphism Source).mapDerivation oneDerivation = oneDerivation)
    ?_ ?_ ?_ derivation
  · rfl
  · intro headJudgment tailJudgments head tail headExact tailExact
    simp only [mapDerivationList]
    rw [transportDerivationList_proof_irrel
      (mapIdentityList (headJudgment :: tailJudgments))
      (listConsExact rfl (mapIdentityList tailJudgments))]
    rw [transportDerivationList_cons
      (headExact := rfl)
      (tailExact := mapIdentityList tailJudgments)]
    rw [headExact, tailExact]
    rw [transportDerivation_proof_irrel _ rfl]
    change CheckedRuleSystem.DerivationList.cons head tail =
      CheckedRuleSystem.DerivationList.cons head tail
    rfl
  · intro rule premises premisesExact
    change CheckedRuleSystem.Derivation.apply rule
        (CheckedRuleSystem.DerivationList.transport (system := Source)
          (mapIdentityList _)
          ((identityMorphism Source).mapDerivationList premises)) =
      CheckedRuleSystem.Derivation.apply rule premises
    exact congrArg (CheckedRuleSystem.Derivation.apply rule) premisesExact

theorem mapDerivation_compose
    (first : TheoryMorphism Source Middle)
    (second : TheoryMorphism Middle Target)
    {judgment : SourceJudgment}
    (derivation : Source.Derivation judgment) :
    (composeMorphism first second).mapDerivation derivation =
      second.mapDerivation (first.mapDerivation derivation) := by
  refine CheckedRuleSystem.Derivation.rec
    (motive_1 := fun judgments derivations =>
      CheckedRuleSystem.DerivationList.transport (system := Target)
          (mapCompositionList first.mapJudgment second.mapJudgment judgments)
          ((composeMorphism first second).mapDerivationList derivations) =
        second.mapDerivationList (first.mapDerivationList derivations))
    (motive_2 := fun _ oneDerivation =>
      (composeMorphism first second).mapDerivation oneDerivation =
        second.mapDerivation (first.mapDerivation oneDerivation))
    ?_ ?_ ?_ derivation
  · rfl
  · intro headJudgment tailJudgments head tail headExact tailExact
    simp only [mapDerivationList]
    rw [transportDerivationList_proof_irrel
      (mapCompositionList first.mapJudgment second.mapJudgment
        (headJudgment :: tailJudgments))
      (listConsExact rfl
        (mapCompositionList first.mapJudgment second.mapJudgment
          tailJudgments))]
    rw [transportDerivationList_cons
      (headExact := rfl)
      (tailExact := mapCompositionList first.mapJudgment second.mapJudgment
        tailJudgments)]
    rw [headExact, tailExact]
    rw [transportDerivation_proof_irrel _ rfl]
    rfl
  · intro rule premises premisesExact
    simp only [mapDerivation]
    rw [mapDerivation_transport]
    simp only [mapDerivation]
    rw [mapDerivationList_transport]
    rw [← premisesExact]
    rw [transportDerivationList_trans]
    rw [transportDerivationList_trans]
    rw [transportDerivationList_proof_irrel]
    rw [transportDerivation_trans]
    exact (composeMorphism first second).premisesExact rule

theorem mapCheckedDerivation_identity
    {Judgment : Type} {system : CheckedRuleSystem Judgment}
    (checked : system.CheckedDerivation) :
    (identityMorphism system).mapCheckedDerivation checked = checked := by
  cases checked with
  | mk judgment derivation =>
      exact congrArg (CheckedRuleSystem.CheckedDerivation.mk judgment)
        (mapDerivation_identity derivation)

theorem mapCheckedDerivation_compose
    {SourceJudgment MiddleJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Middle : CheckedRuleSystem MiddleJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    (first : TheoryMorphism Source Middle)
    (second : TheoryMorphism Middle Target)
    (checked : Source.CheckedDerivation) :
    (composeMorphism first second).mapCheckedDerivation checked =
      second.mapCheckedDerivation (first.mapCheckedDerivation checked) := by
  cases checked with
  | mk judgment derivation =>
      exact congrArg
        (CheckedRuleSystem.CheckedDerivation.mk
          (second.mapJudgment (first.mapJudgment judgment)))
        (mapDerivation_compose first second derivation)

end TheoryMorphism

/- AXIOM_AUDIT_BEGIN -/
#print axioms TheoryMorphism
#print axioms TheoryMorphism.transportDerivation
#print axioms TheoryMorphism.mapDerivationList
#print axioms TheoryMorphism.mapDerivation
#print axioms TheoryMorphism.mapCheckedDerivation
#print axioms TheoryMorphism.mapIdentityList
#print axioms TheoryMorphism.mapCompositionList
#print axioms TheoryMorphism.identityMorphism
#print axioms TheoryMorphism.composeMorphism
#print axioms TheoryMorphism.identityMorphism_mapJudgment
#print axioms TheoryMorphism.identityMorphism_mapRule
#print axioms TheoryMorphism.composeMorphism_mapJudgment
#print axioms TheoryMorphism.composeMorphism_mapRule
#print axioms TheoryMorphism.mapDerivationList_transport
#print axioms TheoryMorphism.mapDerivation_transport
#print axioms TheoryMorphism.transportDerivationList_trans
#print axioms TheoryMorphism.transportDerivation_trans
#print axioms TheoryMorphism.transportDerivationList_proof_irrel
#print axioms TheoryMorphism.transportDerivation_proof_irrel
#print axioms TheoryMorphism.listConsExact
#print axioms TheoryMorphism.transportDerivationList_cons
#print axioms TheoryMorphism.mapList_pointwise
#print axioms TheoryMorphism.derivationList_cons_heq
#print axioms TheoryMorphism.transported_apply_heq
#print axioms TheoryMorphism.mapDerivation_heq_of_pointwise
#print axioms TheoryMorphism.checkedDerivation_eq_of_components
#print axioms TheoryMorphism.mapCheckedDerivation_eq_of_pointwise
#print axioms TheoryMorphism.mapDerivation_identity
#print axioms TheoryMorphism.mapDerivation_compose
#print axioms TheoryMorphism.mapCheckedDerivation_identity
#print axioms TheoryMorphism.mapCheckedDerivation_compose
/- AXIOM_AUDIT_END -/
