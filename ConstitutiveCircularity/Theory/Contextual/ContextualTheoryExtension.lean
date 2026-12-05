import ConstitutiveCircularity.Theory.Contextual.ContextualTheoryMorphism
import ConstitutiveCircularity.Theory.Contextual.RawContextualTranslation
import ConstitutiveCircularity.Theory.Class.FinitaryContextualTheory

/-!
# Contextual theory extensions

An abstract contextual extension is one positive morphism step between two
presentations.  It carries no independent signature map: abstract contextual
carriers do not expose enough syntax to make such a map authoritative.

`RawContextualTheoryExtension` is the separate signature-indexed authority for
the closed raw class `K₀`.  Its laws force every contextual action, judgment
action and raw-rule action to agree with the translation calculated from its
single signature morphism.  Thus a symbolic extension cannot disagree with
the morphism that is actually executed.
-/

structure ContextualTheoryExtension
    (source target : ContextualPresentation) where
  morphism : ContextualTheoryMorphism source target

namespace ContextualTheoryExtension

def identity (presentation : ContextualPresentation) :
    ContextualTheoryExtension presentation presentation where
  morphism := ContextualTheoryMorphism.identity presentation

def compose
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryExtension first middle)
    (right : ContextualTheoryExtension middle last) :
    ContextualTheoryExtension first last where
  morphism := ContextualTheoryMorphism.compose left.morphism right.morphism

theorem identity_morphism
    (presentation : ContextualPresentation) :
    (identity presentation).morphism =
      ContextualTheoryMorphism.identity presentation := rfl

theorem compose_morphism
    {first middle last : ContextualPresentation}
    (left : ContextualTheoryExtension first middle)
    (right : ContextualTheoryExtension middle last) :
    (compose left right).morphism =
      ContextualTheoryMorphism.compose left.morphism right.morphism := rfl

end ContextualTheoryExtension

def mapRawFormationConsequence
    {source target : ContextualSignature}
    (signatureMorphism : SignatureMorphism source target)
    (ruleRegimeExtension :
      RuleRegimeExtension source.ruleRegime target.ruleRegime)
    {judgment : RawJudgment source} :
    RawFormationConsequence source judgment →
      RawFormationConsequence target
        (signatureMorphism.mapRawJudgment judgment) :=
  match judgment with
  | .typing _ => fun consequence =>
      ⟨(signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence.1,
        (signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence.2⟩

  | .nonTyping (.wellFormedContext ⟨_, .empty⟩) => fun _ => ()
  | .nonTyping (.wellFormedContext ⟨_, .extend _ _⟩) => fun consequence =>
      (signatureMorphism.rawRuleTranslation
        ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence
  | .nonTyping (.wellFormedType _ _) => fun consequence =>
      (signatureMorphism.rawRuleTranslation
        ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence
  | .nonTyping (.equalType _ _ _) => fun consequence =>
      ⟨(signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence.1,
        (signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence.2⟩
  | .nonTyping (.equalTerm _ _ _ _) => fun consequence =>
      ⟨(signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence.1,
        (signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation consequence.2⟩

def transportRawFormationConsequence
    {signature : ContextualSignature}
    {left right : RawJudgment signature}
    (exact : left = right) :
    RawFormationConsequence signature left →
      RawFormationConsequence signature right :=
  exact ▸ id

theorem transportRawFormationConsequence_heq
    {signature : ContextualSignature}
    {left right : RawJudgment signature}
    (exact : left = right)
    (consequence : RawFormationConsequence signature left) :
    HEq consequence (transportRawFormationConsequence exact consequence) := by
  cases exact
  rfl

theorem rawFormationConsequenceOfDerivation_transport
    {signature : ContextualSignature}
    {left right : RawJudgment signature}
    (exact : left = right)
    (derivation : (rawRuleSystem signature).Derivation left) :
    rawFormationConsequenceOfDerivation
        (TheoryMorphism.transportDerivation exact derivation) =
      transportRawFormationConsequence exact
        (rawFormationConsequenceOfDerivation derivation) := by
  cases exact
  rfl

theorem rawDerivationList_transport_heq
    {signature : ContextualSignature}
    {left right : List (RawJudgment signature)}
    (exact : left = right)
    (derivations : (rawRuleSystem signature).DerivationList left) :
    HEq derivations
      (CheckedRuleSystem.DerivationList.transport
        (system := rawRuleSystem signature) exact derivations) := by
  cases exact
  rfl

theorem firstRawDerivation_map
    {source target : ContextualSignature}
    (morphism : TheoryMorphism
      (rawRuleSystem source) (rawRuleSystem target))
    {head : RawJudgment source}
    {tail : List (RawJudgment source)}
    (derivations :
      (rawRuleSystem source).DerivationList (head :: tail)) :
    firstRawDerivation (morphism.mapDerivationList derivations) =
      morphism.mapDerivation (firstRawDerivation derivations) := by
  cases derivations
  rfl

theorem secondRawDerivation_map
    {source target : ContextualSignature}
    (morphism : TheoryMorphism
      (rawRuleSystem source) (rawRuleSystem target))
    {first second : RawJudgment source}
    {tail : List (RawJudgment source)}
    (derivations :
      (rawRuleSystem source).DerivationList (first :: second :: tail)) :
    secondRawDerivation (morphism.mapDerivationList derivations) =
      morphism.mapDerivation (secondRawDerivation derivations) := by
  cases derivations with
  | cons _ remaining =>
      cases remaining
      rfl

theorem firstRawDerivation_transport_heq
    {signature : ContextualSignature}
    {leftHead rightHead : RawJudgment signature}
    {leftTail rightTail : List (RawJudgment signature)}
    (exact : leftHead :: leftTail = rightHead :: rightTail)
    (derivations :
      (rawRuleSystem signature).DerivationList
        (leftHead :: leftTail)) :
    HEq (firstRawDerivation derivations)
      (firstRawDerivation
        (CheckedRuleSystem.DerivationList.transport
          (system := rawRuleSystem signature) exact derivations)) := by
  cases exact
  rfl

theorem secondRawDerivation_transport_heq
    {signature : ContextualSignature}
    {leftFirst leftSecond rightFirst rightSecond : RawJudgment signature}
    {leftTail rightTail : List (RawJudgment signature)}
    (exact :
      leftFirst :: leftSecond :: leftTail =
        rightFirst :: rightSecond :: rightTail)
    (derivations :
      (rawRuleSystem signature).DerivationList
        (leftFirst :: leftSecond :: leftTail)) :
    HEq (secondRawDerivation derivations)
      (secondRawDerivation
        (CheckedRuleSystem.DerivationList.transport
          (system := rawRuleSystem signature) exact derivations)) := by
  cases exact
  rfl

theorem mapFirstRawDerivation_transport_heq
    {source target : ContextualSignature}
    (morphism : TheoryMorphism
      (rawRuleSystem source) (rawRuleSystem target))
    {sourceHead : RawJudgment source}
    {sourceTail : List (RawJudgment source)}
    {targetHead : RawJudgment target}
    {targetTail : List (RawJudgment target)}
    (exact :
      morphism.mapJudgment sourceHead ::
          List.map morphism.mapJudgment sourceTail =
        targetHead :: targetTail)
    (derivations :
      (rawRuleSystem source).DerivationList
        (sourceHead :: sourceTail)) :
    HEq (morphism.mapDerivation (firstRawDerivation derivations))
      (firstRawDerivation
        (CheckedRuleSystem.DerivationList.transport
          (system := rawRuleSystem target) exact
          (morphism.mapDerivationList derivations))) :=
  (heq_of_eq (firstRawDerivation_map morphism derivations).symm).trans
    (firstRawDerivation_transport_heq exact
      (morphism.mapDerivationList derivations))

theorem mapSecondRawDerivation_transport_heq
    {source target : ContextualSignature}
    (morphism : TheoryMorphism
      (rawRuleSystem source) (rawRuleSystem target))
    {sourceFirst sourceSecond : RawJudgment source}
    {sourceTail : List (RawJudgment source)}
    {targetFirst targetSecond : RawJudgment target}
    {targetTail : List (RawJudgment target)}
    (exact :
      morphism.mapJudgment sourceFirst ::
          morphism.mapJudgment sourceSecond ::
          List.map morphism.mapJudgment sourceTail =
        targetFirst :: targetSecond :: targetTail)
    (derivations :
      (rawRuleSystem source).DerivationList
        (sourceFirst :: sourceSecond :: sourceTail)) :
    HEq (morphism.mapDerivation (secondRawDerivation derivations))
      (secondRawDerivation
        (CheckedRuleSystem.DerivationList.transport
          (system := rawRuleSystem target) exact
          (morphism.mapDerivationList derivations))) :=
  (heq_of_eq (secondRawDerivation_map morphism derivations).symm).trans
    (secondRawDerivation_transport_heq exact
      (morphism.mapDerivationList derivations))

theorem rawPair_heq
    {leftFirst : LeftFirst}
    {rightFirst : RightFirst}
    {leftSecond : LeftSecond}
    {rightSecond : RightSecond}
    (firstExact : HEq leftFirst rightFirst)
    (secondExact : HEq leftSecond rightSecond) :
    HEq (leftFirst, leftSecond) (rightFirst, rightSecond) := by
  cases firstExact
  cases secondExact
  rfl

universe u v

theorem rawPair_fst_heq
    {Left : Type u}
    {Right : Type v}
    {left right : Left × Right}
    (exact : HEq left right) : HEq left.1 right.1 := by
  cases exact
  rfl

theorem rawPair_snd_heq
    {Left : Type u}
    {Right : Type v}
    {left right : Left × Right}
    (exact : HEq left right) : HEq left.2 right.2 := by
  cases exact
  rfl

theorem mapRawFormationConsequenceOfDerivationHEq
    {source target : ContextualSignature}
    (signatureMorphism : SignatureMorphism source target)
    (ruleRegimeExtension :
      RuleRegimeExtension source.ruleRegime target.ruleRegime)
    {judgment : RawJudgment source}
    (derivation : (rawRuleSystem source).Derivation judgment) :
    HEq
      (mapRawFormationConsequence signatureMorphism ruleRegimeExtension
        (rawFormationConsequenceOfDerivation derivation))
      (rawFormationConsequenceOfDerivation
        ((signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation derivation)) := by
  cases derivation with
  | apply rule premises =>
      let theoryMorphism :=
        (signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism
      simp only [TheoryMorphism.mapDerivation]
      rw [rawFormationConsequenceOfDerivation_transport]
      rcases rule with ⟨code, accepted⟩
      cases code with
      | beta payload =>
          let sourceRule : (rawRuleSystem source).Rule :=
            ⟨.beta payload, accepted⟩
          let premisesExact := theoryMorphism.premisesExact sourceRule
          let mappedPremises := theoryMorphism.mapDerivationList premises
          let transportedPremises :=
            CheckedRuleSystem.DerivationList.transport
              (system := rawRuleSystem target) premisesExact mappedPremises
          have firstExact :=
            mapFirstRawDerivation_transport_heq theoryMorphism
              premisesExact premises
          have secondExact :=
            mapSecondRawDerivation_transport_heq theoryMorphism
              premisesExact premises
          have pairExact := rawPair_heq firstExact secondExact
          have transportedConsequenceExact :=
            transportRawFormationConsequence_heq
              (theoryMorphism.conclusionExact sourceRule).symm
              (rawFormationConsequenceOfRule
                (theoryMorphism.mapRule sourceRule) transportedPremises)
          exact pairExact.trans transportedConsequenceExact
      | nonBeta payload =>
          let sourceRule : (rawRuleSystem source).Rule :=
            ⟨.nonBeta payload, accepted⟩
          let premisesExact := theoryMorphism.premisesExact sourceRule
          let mappedPremises := theoryMorphism.mapDerivationList premises
          let transportedPremises :=
            CheckedRuleSystem.DerivationList.transport
              (system := rawRuleSystem target) premisesExact mappedPremises
          have transportedConsequenceExact :=
            transportRawFormationConsequence_heq
              (theoryMorphism.conclusionExact sourceRule).symm
              (rawFormationConsequenceOfRule
                (theoryMorphism.mapRule sourceRule) transportedPremises)
          cases payload with
          | emptyContextFormation =>
              exact (heq_of_eq (rfl : () = ())).trans
                transportedConsequenceExact
          | extendContextFormation context type =>
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact secondExact.trans transportedConsequenceExact
          | baseTypeFormation context symbol =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact firstExact.trans transportedConsequenceExact
          | familyTypeFormation context symbol arguments =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact firstExact.trans transportedConsequenceExact
          | piTypeFormation context domain codomain =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact firstExact.trans transportedConsequenceExact
          | variableTyping context index =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | abstractionTyping context domain body codomain =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | applicationTyping context function argument domain codomain =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | substitutionTyping sourceContext targetContext substitution term type =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | piCongruence context domain left right =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | abstractionCongruence context domain left right codomain =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | applicationCongruence context left right argument domain codomain =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | typeReflexivity context type =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact firstExact).trans
                transportedConsequenceExact
          | termReflexivity context term type =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact firstExact).trans
                transportedConsequenceExact
          | typeSymmetry context left right =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | termSymmetry context left right type =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | typeTransitivity context left middle right =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | termTransitivity context left middle right type =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact
          | conversion context term sourceType targetType =>
              have firstExact :=
                mapFirstRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              have secondExact :=
                mapSecondRawDerivation_transport_heq theoryMorphism
                  premisesExact premises
              exact (rawPair_heq firstExact secondExact).trans
                transportedConsequenceExact

theorem mapRawFormationConsequenceOfDerivation
    {source target : ContextualSignature}
    (signatureMorphism : SignatureMorphism source target)
    (ruleRegimeExtension :
      RuleRegimeExtension source.ruleRegime target.ruleRegime)
    {judgment : RawJudgment source}
    (derivation : (rawRuleSystem source).Derivation judgment) :
    mapRawFormationConsequence signatureMorphism ruleRegimeExtension
        (rawFormationConsequenceOfDerivation derivation) =
      rawFormationConsequenceOfDerivation
        ((signatureMorphism.rawRuleTranslation
          ruleRegimeExtension).toTheoryMorphism.mapDerivation derivation) :=
  eq_of_heq
    (mapRawFormationConsequenceOfDerivationHEq
      signatureMorphism ruleRegimeExtension derivation)

def rawContextualMorphismLaws
    (source target : FinitaryContextualTheory)
    (signatureMorphism :
      SignatureMorphism source.signature target.signature)
    (ruleRegimeExtension :
      RuleRegimeExtension
        source.signature.ruleRegime target.signature.ruleRegime) :
    ContextualMorphismLaws source.toPresentation target.toPresentation
      signatureMorphism.mapRawContextCode
      signatureMorphism.mapRawType
      signatureMorphism.mapRawTerm
      signatureMorphism.mapRawRenamingCode
      signatureMorphism.mapRawSubstitutionCode
      (signatureMorphism.rawRuleTranslation
        ruleRegimeExtension).toTheoryMorphism.mapJudgment
      (signatureMorphism.rawRuleTranslation
        ruleRegimeExtension).toTheoryMorphism.mapDerivation where
  emptyContextExact := rfl
  extendContextExact := fun _ _ => rfl
  renamingAsSubstitutionExact := fun renamingCode =>
    eq_of_heq
      (signatureMorphism.mapRawSubstitutionCode_toSubstitution renamingCode)
  emptySubstitutionExact := fun _ => .rfl
  identitySubstitutionExact := fun context =>
    eq_of_heq (signatureMorphism.mapRawSubstitutionCode_identity context)
  composeSubstitutionExact := fun first second =>
    eq_of_heq
      (signatureMorphism.mapRawSubstitutionCode_compose first second)
  extendSubstitutionExact := fun _ _ _ => .rfl
  renameTypeExact := fun code type =>
    heq_of_eq (signatureMorphism.mapRawType_renamingCode code type)
  renameTermExact := fun code term =>
    heq_of_eq (signatureMorphism.mapRawTerm_renamingCode code term)
  substituteTypeExact := fun substitution type =>
    heq_of_eq
      (signatureMorphism.mapRawType_substitutionCode substitution type)
  substituteTermExact := fun substitution term =>
    heq_of_eq
      (signatureMorphism.mapRawTerm_substitutionCode substitution term)
  substitutionViewNatural := fun _ view => by
    cases view with
    | empty =>
        exact ContextualSubstitutionView.empty _
    | extend initial type term =>
        exact ContextualSubstitutionView.extend _ _ _
  substitutionTypingNatural := fun substitution => by
    dsimp only [FinitaryContextualTheory.toPresentation,
      FinitaryContextualTheory.substitutionTyping,
      FinitaryContextualTheory.ruleSystem,
      rawContextualSubstitutionTyping,
      SignatureMorphism.RawRuleTranslation.toTheoryMorphism]
    exact
      ((congrArg (List.map signatureMorphism.mapRawJudgment)
        (substitutionTypingPremisesOfRawView substitution)).trans
        (signatureMorphism.mapSubstitutionTypingPremises _ substitution)).trans
      (substitutionTypingPremisesOfRawView
        (signatureMorphism.mapRawSubstitutionCode substitution)).symm
  judgmentViewNatural := fun _ view => by
    cases view with
    | wellFormedContext _ => exact ContextualJudgmentView.wellFormedContext _
    | wellFormedType _ _ => exact ContextualJudgmentView.wellFormedType _ _
    | hasType _ _ _ => exact ContextualJudgmentView.hasType _ _ _
    | equalType _ _ _ => exact ContextualJudgmentView.equalType _ _ _
    | equalTerm _ _ _ _ => exact ContextualJudgmentView.equalTerm _ _ _ _
  wellFormedContextExact := fun _ => rfl
  wellFormedTypeExact := fun _ _ => rfl
  typingPreserved := fun _ _ _ => rfl
  typeEqualityPreserved := fun _ _ _ => rfl
  termEqualityPreserved := fun _ _ _ _ => rfl
  wellFormedContextOfTypeNatural := fun derivation => by
    exact eq_of_heq
      (mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation)
  wellFormedContextOfTypingNatural := fun derivation => by
    have consequenceExact :=
      mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation
    exact eq_of_heq (rawPair_fst_heq consequenceExact)
  wellFormedTypeOfTypingNatural := fun derivation => by
    have consequenceExact :=
      mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation
    exact eq_of_heq (rawPair_snd_heq consequenceExact)
  leftTypeFormationOfEqualityNatural := fun derivation => by
    have consequenceExact :=
      mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation
    exact eq_of_heq (rawPair_fst_heq consequenceExact)
  rightTypeFormationOfEqualityNatural := fun derivation => by
    have consequenceExact :=
      mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation
    exact eq_of_heq (rawPair_snd_heq consequenceExact)
  leftTypingOfTermEqualityNatural := fun derivation => by
    have consequenceExact :=
      mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation
    exact eq_of_heq (rawPair_fst_heq consequenceExact)
  rightTypingOfTermEqualityNatural := fun derivation => by
    have consequenceExact :=
      mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation
    exact eq_of_heq (rawPair_snd_heq consequenceExact)
  extensionTypeFormationOfContextNatural := fun derivation => by
    exact eq_of_heq
      (mapRawFormationConsequenceOfDerivationHEq
        signatureMorphism ruleRegimeExtension derivation)

structure RawContextualTheoryExtension
    (source target : FinitaryContextualTheory) where
  signatureMorphism : SignatureMorphism source.signature target.signature
  baseTypeInjective : Function.Injective signatureMorphism.mapBaseType
  typeFamilyInjective : Function.Injective signatureMorphism.mapTypeFamily
  ruleRegimeExtension :
    RuleRegimeExtension
      source.signature.ruleRegime target.signature.ruleRegime

namespace RawContextualTheoryExtension

def identity (theory : FinitaryContextualTheory) :
    RawContextualTheoryExtension theory theory where
  signatureMorphism := SignatureMorphism.identity theory.signature
  baseTypeInjective := fun _ _ exact => exact
  typeFamilyInjective := fun _ _ exact => exact
  ruleRegimeExtension := RuleRegimeExtension.identity theory.signature.ruleRegime

def compose
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last) :
    RawContextualTheoryExtension first last where
  signatureMorphism :=
    SignatureMorphism.compose left.signatureMorphism right.signatureMorphism
  baseTypeInjective := fun _ _ exact =>
    left.baseTypeInjective (right.baseTypeInjective exact)
  typeFamilyInjective := fun _ _ exact =>
    left.typeFamilyInjective (right.typeFamilyInjective exact)
  ruleRegimeExtension :=
    RuleRegimeExtension.compose left.ruleRegimeExtension
      right.ruleRegimeExtension

def morphism
    {source target : FinitaryContextualTheory}
    (extension : RawContextualTheoryExtension source target) :
    ContextualTheoryMorphism source.toPresentation target.toPresentation where
  mapContext := extension.signatureMorphism.mapRawContextCode
  mapType := extension.signatureMorphism.mapRawType
  mapTerm := extension.signatureMorphism.mapRawTerm
  mapRenaming := extension.signatureMorphism.mapRawRenamingCode
  mapSubstitution := extension.signatureMorphism.mapRawSubstitutionCode
  mapRawRuleCode := extension.signatureMorphism.mapRawRuleCode
  toTheoryMorphism :=
    (extension.signatureMorphism.rawRuleTranslation
      extension.ruleRegimeExtension).toTheoryMorphism
  acceptedRuleCodeExact := fun rule =>
    (extension.signatureMorphism.mapAcceptedRule_codeExact
      extension.ruleRegimeExtension rule).symm
  contextualLaws := rawContextualMorphismLaws source target
    extension.signatureMorphism extension.ruleRegimeExtension

theorem mapRawType_injective
    {source target : FinitaryContextualTheory}
    (extension : RawContextualTheoryExtension source target)
    {scope : Nat} :
    Function.Injective
      (fun type : RawType source.signature scope =>
        extension.signatureMorphism.mapRawType type) :=
  SignatureMorphism.mapRawType_injective extension.signatureMorphism
    extension.baseTypeInjective extension.typeFamilyInjective

theorem mapRawTerm_injective
    {source target : FinitaryContextualTheory}
    (extension : RawContextualTheoryExtension source target)
    {scope : Nat} :
    Function.Injective
      (fun term : RawTerm source.signature scope =>
        extension.signatureMorphism.mapRawTerm term) :=
  SignatureMorphism.mapRawTerm_injective extension.signatureMorphism
    extension.baseTypeInjective extension.typeFamilyInjective

theorem mapRawTermVector_injective
    {source target : FinitaryContextualTheory}
    (extension : RawContextualTheoryExtension source target)
    {scope length : Nat} :
    Function.Injective
      (fun arguments : RawTermVector source.signature scope length =>
        extension.signatureMorphism.mapRawTermVector arguments) :=
  SignatureMorphism.mapRawTermVector_injective extension.signatureMorphism
    extension.baseTypeInjective extension.typeFamilyInjective

theorem identity_mapRawType
    (theory : FinitaryContextualTheory)
    {scope : Nat} (type : RawType theory.signature scope) :
    (identity theory).signatureMorphism.mapRawType type = type :=
  SignatureMorphism.identity_mapRawType type

theorem compose_mapRawType
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    {scope : Nat} (type : RawType first.signature scope) :
    (compose left right).signatureMorphism.mapRawType type =
      right.signatureMorphism.mapRawType
        (left.signatureMorphism.mapRawType type) :=
  SignatureMorphism.compose_mapRawType left.signatureMorphism
    right.signatureMorphism type

theorem identity_mapRawTerm
    (theory : FinitaryContextualTheory)
    {scope : Nat} (term : RawTerm theory.signature scope) :
    (identity theory).signatureMorphism.mapRawTerm term = term :=
  SignatureMorphism.identity_mapRawTerm term

theorem compose_mapRawTerm
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    {scope : Nat} (term : RawTerm first.signature scope) :
    (compose left right).signatureMorphism.mapRawTerm term =
      right.signatureMorphism.mapRawTerm
        (left.signatureMorphism.mapRawTerm term) :=
  SignatureMorphism.compose_mapRawTerm left.signatureMorphism
    right.signatureMorphism term

theorem identity_mapRawJudgment
    (theory : FinitaryContextualTheory)
    (judgment : RawJudgment theory.signature) :
    (identity theory).signatureMorphism.mapRawJudgment judgment = judgment :=
  SignatureMorphism.identity_mapRawJudgment judgment

theorem compose_mapRawJudgment
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (judgment : RawJudgment first.signature) :
    (compose left right).signatureMorphism.mapRawJudgment judgment =
      right.signatureMorphism.mapRawJudgment
        (left.signatureMorphism.mapRawJudgment judgment) :=
  SignatureMorphism.compose_mapRawJudgment left.signatureMorphism
    right.signatureMorphism judgment

theorem identity_morphism_mapContext
    (theory : FinitaryContextualTheory)
    (context : RawContextCode theory.signature) :
    (identity theory).morphism.mapContext context = context :=
  SignatureMorphism.identity_mapRawContextCode context

theorem compose_morphism_mapContext
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (context : RawContextCode first.signature) :
    (compose left right).morphism.mapContext context =
      right.morphism.mapContext (left.morphism.mapContext context) :=
  SignatureMorphism.compose_mapRawContextCode left.signatureMorphism
    right.signatureMorphism context

theorem identity_morphism_mapType
    (theory : FinitaryContextualTheory)
    (context : RawContextCode theory.signature)
    (type : RawTypeCode theory.signature context) :
    HEq ((identity theory).morphism.mapType (context := context) type) type :=
  heq_of_eq (SignatureMorphism.identity_mapRawType type)

theorem compose_morphism_mapType
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (context : RawContextCode first.signature)
    (type : RawTypeCode first.signature context) :
    HEq ((compose left right).morphism.mapType (context := context) type)
      (right.morphism.mapType
        (left.morphism.mapType (context := context) type)) :=
  heq_of_eq (SignatureMorphism.compose_mapRawType left.signatureMorphism
    right.signatureMorphism type)

theorem identity_morphism_mapTerm
    (theory : FinitaryContextualTheory)
    (context : RawContextCode theory.signature)
    (term : RawTermCode theory.signature context) :
    HEq ((identity theory).morphism.mapTerm (context := context) term) term :=
  heq_of_eq (SignatureMorphism.identity_mapRawTerm term)

theorem compose_morphism_mapTerm
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (context : RawContextCode first.signature)
    (term : RawTermCode first.signature context) :
    HEq ((compose left right).morphism.mapTerm (context := context) term)
      (right.morphism.mapTerm
        (left.morphism.mapTerm (context := context) term)) :=
  heq_of_eq (SignatureMorphism.compose_mapRawTerm left.signatureMorphism
    right.signatureMorphism term)

theorem identity_morphism_mapRenaming
    (theory : FinitaryContextualTheory)
    {source target : RawContextCode theory.signature}
    (code : RawRenamingCode theory.signature source target) :
    HEq ((identity theory).morphism.mapRenaming code) code :=
  SignatureMorphism.identity_mapRawRenamingCode code

theorem compose_morphism_mapRenaming
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    {source target : RawContextCode first.signature}
    (code : RawRenamingCode first.signature source target) :
    HEq ((compose left right).morphism.mapRenaming code)
      (right.morphism.mapRenaming (left.morphism.mapRenaming code)) :=
  SignatureMorphism.compose_mapRawRenamingCode left.signatureMorphism
    right.signatureMorphism code

theorem identity_morphism_mapSubstitution
    (theory : FinitaryContextualTheory)
    {source target : RawContextCode theory.signature}
    (substitution : RawSubstitutionCode theory.signature source target) :
    HEq ((identity theory).morphism.mapSubstitution substitution)
      substitution :=
  SignatureMorphism.identity_mapRawSubstitutionCode substitution

theorem compose_morphism_mapSubstitution
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    {source target : RawContextCode first.signature}
    (substitution : RawSubstitutionCode first.signature source target) :
    HEq ((compose left right).morphism.mapSubstitution substitution)
      (right.morphism.mapSubstitution
        (left.morphism.mapSubstitution substitution)) :=
  SignatureMorphism.compose_mapRawSubstitutionCode left.signatureMorphism
    right.signatureMorphism substitution

theorem identity_morphism_mapRawRuleCode
    (theory : FinitaryContextualTheory)
    (code : RawRuleCode theory.signature) :
    (identity theory).morphism.mapRawRuleCode code = code :=
  SignatureMorphism.identity_mapRawRuleCode code

theorem compose_morphism_mapRawRuleCode
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (code : RawRuleCode first.signature) :
    (compose left right).morphism.mapRawRuleCode code =
      right.morphism.mapRawRuleCode (left.morphism.mapRawRuleCode code) :=
  SignatureMorphism.compose_mapRawRuleCode left.signatureMorphism
    right.signatureMorphism code

theorem identity_morphism_mapJudgment
    (theory : FinitaryContextualTheory)
    (judgment : RawJudgment theory.signature) :
    (identity theory).morphism.toTheoryMorphism.mapJudgment judgment =
      judgment :=
  SignatureMorphism.identity_rawRuleTranslation_mapJudgment judgment

theorem compose_morphism_mapJudgment
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (judgment : RawJudgment first.signature) :
    (compose left right).morphism.toTheoryMorphism.mapJudgment judgment =
      right.morphism.toTheoryMorphism.mapJudgment
        (left.morphism.toTheoryMorphism.mapJudgment judgment) :=
  SignatureMorphism.compose_rawRuleTranslation_mapJudgment
    left.signatureMorphism right.signatureMorphism
    left.ruleRegimeExtension right.ruleRegimeExtension judgment

theorem identity_morphism_mapRule
    (theory : FinitaryContextualTheory)
    (rule : (rawRuleSystem theory.signature).Rule) :
    (identity theory).morphism.toTheoryMorphism.mapRule rule = rule :=
  SignatureMorphism.identity_rawRuleTranslation_mapRule rule

theorem compose_morphism_mapRule
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (rule : (rawRuleSystem first.signature).Rule) :
    (compose left right).morphism.toTheoryMorphism.mapRule rule =
      right.morphism.toTheoryMorphism.mapRule
        (left.morphism.toTheoryMorphism.mapRule rule) :=
  SignatureMorphism.compose_rawRuleTranslation_mapRule
    left.signatureMorphism right.signatureMorphism
    left.ruleRegimeExtension right.ruleRegimeExtension rule

theorem identity_morphism_mapDerivation
    (theory : FinitaryContextualTheory)
    {judgment : RawJudgment theory.signature}
    (derivation : (rawRuleSystem theory.signature).Derivation judgment) :
    HEq
      ((identity theory).morphism.toTheoryMorphism.mapDerivation derivation)
      derivation :=
  SignatureMorphism.identity_rawRuleTranslation_mapDerivation derivation

theorem compose_morphism_mapDerivation
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    {judgment : RawJudgment first.signature}
    (derivation : (rawRuleSystem first.signature).Derivation judgment) :
    HEq
      ((compose left right).morphism.toTheoryMorphism.mapDerivation derivation)
      (right.morphism.toTheoryMorphism.mapDerivation
        (left.morphism.toTheoryMorphism.mapDerivation derivation)) :=
  SignatureMorphism.compose_rawRuleTranslation_mapDerivation
    left.signatureMorphism right.signatureMorphism
    left.ruleRegimeExtension right.ruleRegimeExtension derivation

theorem identity_morphism_mapCheckedDerivation
    (theory : FinitaryContextualTheory)
    (checked : (rawRuleSystem theory.signature).CheckedDerivation) :
    (identity theory).morphism.toTheoryMorphism.mapCheckedDerivation checked =
      checked :=
  SignatureMorphism.identity_rawRuleTranslation_mapCheckedDerivation checked

theorem compose_morphism_mapCheckedDerivation
    {first middle last : FinitaryContextualTheory}
    (left : RawContextualTheoryExtension first middle)
    (right : RawContextualTheoryExtension middle last)
    (checked : (rawRuleSystem first.signature).CheckedDerivation) :
    (compose left right).morphism.toTheoryMorphism.mapCheckedDerivation checked =
      right.morphism.toTheoryMorphism.mapCheckedDerivation
        (left.morphism.toTheoryMorphism.mapCheckedDerivation checked) :=
  SignatureMorphism.compose_rawRuleTranslation_mapCheckedDerivation
    left.signatureMorphism right.signatureMorphism
    left.ruleRegimeExtension right.ruleRegimeExtension checked

def toContextualExtension
    {source target : FinitaryContextualTheory}
    (extension : RawContextualTheoryExtension source target) :
    ContextualTheoryExtension source.toPresentation target.toPresentation where
  morphism := extension.morphism

theorem toContextualExtension_morphism
    {source target : FinitaryContextualTheory}
    (extension : RawContextualTheoryExtension source target) :
    extension.toContextualExtension.morphism = extension.morphism := rfl

end RawContextualTheoryExtension

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualTheoryExtension
#print axioms ContextualTheoryExtension.identity
#print axioms ContextualTheoryExtension.compose
#print axioms ContextualTheoryExtension.identity_morphism
#print axioms ContextualTheoryExtension.compose_morphism
#print axioms mapRawFormationConsequence
#print axioms transportRawFormationConsequence
#print axioms transportRawFormationConsequence_heq
#print axioms rawFormationConsequenceOfDerivation_transport
#print axioms rawDerivationList_transport_heq
#print axioms firstRawDerivation_map
#print axioms secondRawDerivation_map
#print axioms firstRawDerivation_transport_heq
#print axioms secondRawDerivation_transport_heq
#print axioms mapFirstRawDerivation_transport_heq
#print axioms mapSecondRawDerivation_transport_heq
#print axioms rawPair_heq
#print axioms rawPair_fst_heq
#print axioms rawPair_snd_heq
#print axioms mapRawFormationConsequenceOfDerivationHEq
#print axioms mapRawFormationConsequenceOfDerivation
#print axioms rawContextualMorphismLaws
#print axioms RawContextualTheoryExtension
#print axioms RawContextualTheoryExtension.identity
#print axioms RawContextualTheoryExtension.compose
#print axioms RawContextualTheoryExtension.morphism
#print axioms RawContextualTheoryExtension.mapRawType_injective
#print axioms RawContextualTheoryExtension.mapRawTerm_injective
#print axioms RawContextualTheoryExtension.mapRawTermVector_injective
#print axioms RawContextualTheoryExtension.identity_mapRawType
#print axioms RawContextualTheoryExtension.compose_mapRawType
#print axioms RawContextualTheoryExtension.identity_mapRawTerm
#print axioms RawContextualTheoryExtension.compose_mapRawTerm
#print axioms RawContextualTheoryExtension.identity_mapRawJudgment
#print axioms RawContextualTheoryExtension.compose_mapRawJudgment
#print axioms RawContextualTheoryExtension.identity_morphism_mapContext
#print axioms RawContextualTheoryExtension.compose_morphism_mapContext
#print axioms RawContextualTheoryExtension.identity_morphism_mapType
#print axioms RawContextualTheoryExtension.compose_morphism_mapType
#print axioms RawContextualTheoryExtension.identity_morphism_mapTerm
#print axioms RawContextualTheoryExtension.compose_morphism_mapTerm
#print axioms RawContextualTheoryExtension.identity_morphism_mapRenaming
#print axioms RawContextualTheoryExtension.compose_morphism_mapRenaming
#print axioms RawContextualTheoryExtension.identity_morphism_mapSubstitution
#print axioms RawContextualTheoryExtension.compose_morphism_mapSubstitution
#print axioms RawContextualTheoryExtension.identity_morphism_mapRawRuleCode
#print axioms RawContextualTheoryExtension.compose_morphism_mapRawRuleCode
#print axioms RawContextualTheoryExtension.identity_morphism_mapJudgment
#print axioms RawContextualTheoryExtension.compose_morphism_mapJudgment
#print axioms RawContextualTheoryExtension.identity_morphism_mapRule
#print axioms RawContextualTheoryExtension.compose_morphism_mapRule
#print axioms RawContextualTheoryExtension.identity_morphism_mapDerivation
#print axioms RawContextualTheoryExtension.compose_morphism_mapDerivation
#print axioms RawContextualTheoryExtension.identity_morphism_mapCheckedDerivation
#print axioms RawContextualTheoryExtension.compose_morphism_mapCheckedDerivation
#print axioms RawContextualTheoryExtension.toContextualExtension
#print axioms RawContextualTheoryExtension.toContextualExtension_morphism
/- AXIOM_AUDIT_END -/
