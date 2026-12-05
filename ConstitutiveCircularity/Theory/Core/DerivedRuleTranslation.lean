import ConstitutiveCircularity.Theory.Core.Derivation

/-!
# Derived translations of checked rules

A derived rule is represented by a target derivation whose only open leaves
are position-preserving references to the ordered source premises.  Closing
the derivation substitutes the recursively translated premise derivations.
This representation makes identity and composition constructive while
retaining evidence that every source premise occurs in the realization.
-/

set_option autoImplicit false

/-- A proof-relevant position in an ordered list of judgments. -/
inductive OrderedPremiseReference {Judgment : Type} :
    List Judgment → Judgment → Type
  | head {judgment : Judgment} {tail : List Judgment} :
      OrderedPremiseReference (judgment :: tail) judgment
  | tail {head judgment : Judgment} {tail : List Judgment} :
      OrderedPremiseReference tail judgment →
        OrderedPremiseReference (head :: tail) judgment

/-- A source-premise position viewed at its translated target judgment. -/
inductive MappedPremiseReference
    {SourceJudgment TargetJudgment : Type}
    (mapJudgment : SourceJudgment → TargetJudgment) :
    List SourceJudgment → TargetJudgment → Type
  | head {judgment : SourceJudgment} {tail : List SourceJudgment} :
      MappedPremiseReference mapJudgment (judgment :: tail)
        (mapJudgment judgment)
  | tail {head : SourceJudgment} {tail : List SourceJudgment}
      {judgment : TargetJudgment} :
      MappedPremiseReference mapJudgment tail judgment →
        MappedPremiseReference mapJudgment (head :: tail) judgment

namespace MappedPremiseReference

/-- Preserve the exact source position while applying one judgment map. -/
def ofSource
    {SourceJudgment TargetJudgment : Type}
    (mapJudgment : SourceJudgment → TargetJudgment) :
    {judgments : List SourceJudgment} → {judgment : SourceJudgment} →
      OrderedPremiseReference judgments judgment →
        MappedPremiseReference mapJudgment judgments (mapJudgment judgment)
  | _ :: _, _, .head => .head
  | _ :: _, _, .tail reference => .tail (ofSource mapJudgment reference)

/-- Preserve the source position through a second judgment map. -/
def compose
    {SourceJudgment MiddleJudgment TargetJudgment : Type}
    (first : SourceJudgment → MiddleJudgment)
    (second : MiddleJudgment → TargetJudgment) :
    {judgments : List SourceJudgment} → {judgment : MiddleJudgment} →
      MappedPremiseReference first judgments judgment →
        MappedPremiseReference (fun value => second (first value)) judgments
          (second judgment)
  | _ :: _, _, .head => .head
  | _ :: _, _, .tail reference => .tail (compose first second reference)

theorem compose_ofSource
    {SourceJudgment MiddleJudgment TargetJudgment : Type}
    (first : SourceJudgment → MiddleJudgment)
    (second : MiddleJudgment → TargetJudgment)
    {judgments : List SourceJudgment} {judgment : SourceJudgment}
    (reference : OrderedPremiseReference judgments judgment) :
    compose first second (ofSource first reference) =
      ofSource (fun value => second (first value)) reference := by
  induction reference with
  | head => rfl
  | tail reference inductionHypothesis =>
      exact congrArg MappedPremiseReference.tail inductionHypothesis

end MappedPremiseReference

namespace CheckedRuleSystem

variable {Judgment : Type} (system : CheckedRuleSystem Judgment)

mutual
  /-- A derivation with explicitly typed open leaves. -/
  inductive RelativeDerivation (Leaf : Judgment → Type) : Judgment → Type
    | leaf {judgment : Judgment} :
        Leaf judgment → RelativeDerivation Leaf judgment
    | apply (rule : system.Rule) :
        RelativeDerivationList Leaf (system.premises rule) →
          RelativeDerivation Leaf (system.conclusion rule)

  /-- Ordered relative derivations for an ordered judgment list. -/
  inductive RelativeDerivationList (Leaf : Judgment → Type) :
      List Judgment → Type
    | nil : RelativeDerivationList Leaf []
    | cons {head : Judgment} {tail : List Judgment} :
        RelativeDerivation Leaf head → RelativeDerivationList Leaf tail →
          RelativeDerivationList Leaf (head :: tail)
end

namespace RelativeDerivationOperations

mutual
  /-- Substitute every open leaf by a relative derivation. -/
  def bind
      {Leaf Replacement : Judgment → Type}
      (replace : {judgment : Judgment} →
        Leaf judgment → system.RelativeDerivation Replacement judgment) :
      {judgment : Judgment} →
        system.RelativeDerivation Leaf judgment →
          system.RelativeDerivation Replacement judgment
    | _, .leaf leaf => replace leaf
    | _, .apply rule premises =>
        .apply rule (bindList replace premises)

  /-- Substitute every open leaf in an ordered relative derivation list. -/
  def bindList
      {Leaf Replacement : Judgment → Type}
      (replace : {judgment : Judgment} →
        Leaf judgment → system.RelativeDerivation Replacement judgment) :
      {judgments : List Judgment} →
        system.RelativeDerivationList Leaf judgments →
          system.RelativeDerivationList Replacement judgments
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (bind replace head) (bindList replace tail)
end

mutual
  /-- Close a relative derivation by consuming one derivation per open leaf. -/
  def close
      {Leaf : Judgment → Type}
      (fill : {judgment : Judgment} → Leaf judgment → system.Derivation judgment) :
      {judgment : Judgment} →
        system.RelativeDerivation Leaf judgment → system.Derivation judgment
    | _, .leaf leaf => fill leaf
    | _, .apply rule premises =>
        .apply rule (closeList fill premises)

  /-- Close an ordered relative derivation list. -/
  def closeList
      {Leaf : Judgment → Type}
      (fill : {judgment : Judgment} → Leaf judgment → system.Derivation judgment) :
      {judgments : List Judgment} →
        system.RelativeDerivationList Leaf judgments →
          system.DerivationList judgments
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (close fill head) (closeList fill tail)
end

end RelativeDerivationOperations

mutual
  /-- Evidence that one exact leaf occurs in a relative derivation. -/
  inductive RelativeDerivationContains
      (system : CheckedRuleSystem Judgment)
      {Leaf : Judgment → Type} {needleJudgment : Judgment}
      (needle : Leaf needleJudgment) :
      {judgment : Judgment} → system.RelativeDerivation Leaf judgment → Type
    | leaf : RelativeDerivationContains system needle (.leaf needle)
    | apply {rule : system.Rule}
        {premises : system.RelativeDerivationList Leaf (system.premises rule)} :
        RelativeDerivationListContains system needle premises →
          RelativeDerivationContains system needle (.apply rule premises)

  /-- Evidence that one exact leaf occurs in an ordered relative list. -/
  inductive RelativeDerivationListContains
      (system : CheckedRuleSystem Judgment)
      {Leaf : Judgment → Type} {needleJudgment : Judgment}
      (needle : Leaf needleJudgment) :
      {judgments : List Judgment} →
        system.RelativeDerivationList Leaf judgments → Type
    | head {headJudgment : Judgment} {tailJudgments : List Judgment}
        {head : system.RelativeDerivation Leaf headJudgment}
        {tail : system.RelativeDerivationList Leaf tailJudgments} :
        RelativeDerivationContains system needle head →
          RelativeDerivationListContains system needle (.cons head tail)
    | tail {headJudgment : Judgment} {tailJudgments : List Judgment}
        {head : system.RelativeDerivation Leaf headJudgment}
        {tail : system.RelativeDerivationList Leaf tailJudgments} :
        RelativeDerivationListContains system needle tail →
          RelativeDerivationListContains system needle (.cons head tail)
end

/-- Transport one occurrence along equality of its exact leaf label. -/
def RelativeDerivationContains.transportNeedle
    {Leaf : Judgment → Type} {needleJudgment : Judgment}
    {left right : Leaf needleJudgment}
    {judgment : Judgment} {derivation : system.RelativeDerivation Leaf judgment}
    (exact : left = right) :
    RelativeDerivationContains system left derivation →
      RelativeDerivationContains system right derivation := by
  cases exact
  exact fun occurrence => occurrence

namespace RelativeDerivationOperations

mutual
  /-- Leaf occurrence is preserved by substitution when the replacement
  contains the requested new leaf. -/
  def containsOfBind
      {Leaf Replacement : Judgment → Type}
      (replace : {judgment : Judgment} →
        Leaf judgment → system.RelativeDerivation Replacement judgment)
      {usedJudgment needleJudgment : Judgment}
      {used : Leaf usedJudgment} {needle : Replacement needleJudgment}
      {judgment : Judgment} {derivation : system.RelativeDerivation Leaf judgment}
      (usedOccurs : RelativeDerivationContains system used derivation)
      (needleOccurs : RelativeDerivationContains system needle (replace used)) :
      RelativeDerivationContains system needle
        (bind system replace derivation) :=
    match usedOccurs with
    | .leaf => needleOccurs
    | .apply premiseOccurs =>
        .apply (containsListOfBind replace premiseOccurs
          needleOccurs)

  /-- Ordered-list counterpart of `containsOfBind`. -/
  def containsListOfBind
      {Leaf Replacement : Judgment → Type}
      (replace : {judgment : Judgment} →
        Leaf judgment → system.RelativeDerivation Replacement judgment)
      {usedJudgment needleJudgment : Judgment}
      {used : Leaf usedJudgment} {needle : Replacement needleJudgment}
      {judgments : List Judgment}
      {derivations : system.RelativeDerivationList Leaf judgments}
      (usedOccurs : RelativeDerivationListContains system used derivations)
      (needleOccurs : RelativeDerivationContains system needle (replace used)) :
      RelativeDerivationListContains system needle
        (bindList system replace derivations) :=
    match usedOccurs with
    | .head occurs =>
        .head (containsOfBind replace occurs
          needleOccurs)
    | .tail occurs =>
        .tail (containsListOfBind replace occurs
          needleOccurs)
end

end RelativeDerivationOperations

namespace RelativeDerivationList

/-- Read the exact relative derivation designated by a mapped source slot. -/
def getMapped
    {SourceJudgment : Type}
    {mapJudgment : SourceJudgment → Judgment}
    {Leaf : Judgment → Type} {sourceJudgments : List SourceJudgment}
    (derivations : system.RelativeDerivationList Leaf
      (sourceJudgments.map mapJudgment)) :
    {judgment : Judgment} →
      MappedPremiseReference mapJudgment sourceJudgments judgment →
        system.RelativeDerivation Leaf judgment
  | _, .head => match derivations with | .cons head _ => head
  | _, .tail reference =>
      match derivations with
      | .cons _ tail => getMapped tail reference

/-- Read the exact closed derivation designated by a mapped source slot. -/
def DerivationList.getMapped
    {SourceJudgment : Type}
    {mapJudgment : SourceJudgment → Judgment}
    {sourceJudgments : List SourceJudgment}
    (derivations : system.DerivationList (sourceJudgments.map mapJudgment)) :
    {judgment : Judgment} →
      MappedPremiseReference mapJudgment sourceJudgments judgment →
        system.Derivation judgment
  | _, .head => match derivations with | .cons head _ => head
  | _, .tail reference =>
      match derivations with
      | .cons _ tail => DerivationList.getMapped tail reference

/-- A located occurrence retains the original source-premise position. -/
structure LocatedMappedPremise
    {SourceJudgment : Type}
    {mapJudgment : SourceJudgment → Judgment}
    {Leaf : Judgment → Type} {sourceJudgments : List SourceJudgment}
    (derivations : system.RelativeDerivationList Leaf
      (sourceJudgments.map mapJudgment))
    {needleJudgment : Judgment} (needle : Leaf needleJudgment) : Type where
  sourceJudgment : SourceJudgment
  sourceReference :
    OrderedPremiseReference sourceJudgments sourceJudgment
  contains : RelativeDerivationContains system needle
    (getMapped system derivations
      (MappedPremiseReference.ofSource mapJudgment sourceReference))

/-- Locate an occurring leaf in the translated premise carrying it. -/
def locateMapped
    {SourceJudgment : Type}
    {mapJudgment : SourceJudgment → Judgment}
    {Leaf : Judgment → Type}
    {needleJudgment : Judgment} {needle : Leaf needleJudgment} :
    {sourceJudgments : List SourceJudgment} →
      (derivations : system.RelativeDerivationList Leaf
        (sourceJudgments.map mapJudgment)) →
      RelativeDerivationListContains system needle derivations →
        LocatedMappedPremise system derivations needle
  | _ :: _, .cons _ _, .head occurs =>
      { sourceJudgment := _
        sourceReference := .head
        contains := occurs }
  | _ :: _, .cons _ tail, .tail occurs =>
      let located := locateMapped tail occurs
      { sourceJudgment := located.sourceJudgment
        sourceReference := .tail located.sourceReference
        contains := located.contains }

end RelativeDerivationList

end CheckedRuleSystem

/-- One derived rule realization, with positive coverage of every ordered
source premise. -/
structure DerivedRuleRealization
    {SourceJudgment TargetJudgment : Type}
    (Source : CheckedRuleSystem SourceJudgment)
    (Target : CheckedRuleSystem TargetJudgment)
    (mapJudgment : SourceJudgment → TargetJudgment)
    (rule : Source.Rule) : Type where
  derivation : Target.RelativeDerivation
    (MappedPremiseReference mapJudgment (Source.premises rule))
    (mapJudgment (Source.conclusion rule))
  usesEveryPremise :
    {judgment : SourceJudgment} →
      (reference : OrderedPremiseReference (Source.premises rule) judgment) →
        CheckedRuleSystem.RelativeDerivationContains Target
          (MappedPremiseReference.ofSource mapJudgment reference) derivation

/-- A rule translation by target derivations with exactly the ordered source
premises as open leaves. -/
structure DerivedRuleTranslation
    {SourceJudgment TargetJudgment : Type}
    (Source : CheckedRuleSystem SourceJudgment)
    (Target : CheckedRuleSystem TargetJudgment) : Type where
  mapJudgment : SourceJudgment → TargetJudgment
  realizeRule : (rule : Source.Rule) →
    DerivedRuleRealization Source Target mapJudgment rule

namespace DerivedRuleTranslation

variable {SourceJudgment MiddleJudgment TargetJudgment : Type}
variable {Source : CheckedRuleSystem SourceJudgment}
variable {Middle : CheckedRuleSystem MiddleJudgment}
variable {Target : CheckedRuleSystem TargetJudgment}

mutual
  /-- Recursively translate a derivation list, preserving its order. -/
  def mapDerivationList (translation : DerivedRuleTranslation Source Target) :
      {judgments : List SourceJudgment} → Source.DerivationList judgments →
        Target.DerivationList (judgments.map translation.mapJudgment)
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (mapDerivation translation head)
          (mapDerivationList translation tail)

  /-- Recursively translate one derivation by closing the received derived
  rule with the recursively translated premise derivations. -/
  def mapDerivation (translation : DerivedRuleTranslation Source Target) :
      {judgment : SourceJudgment} → Source.Derivation judgment →
        Target.Derivation (translation.mapJudgment judgment)
    | _, .apply rule premises =>
        let mappedPremises := mapDerivationList translation premises
        let realization := translation.realizeRule rule
        CheckedRuleSystem.RelativeDerivationOperations.close Target
          (fun reference =>
            CheckedRuleSystem.RelativeDerivationList.DerivationList.getMapped
              Target mappedPremises reference)
          realization.derivation
end

mutual
  /-- Translate a relative derivation while preserving its open leaves. -/
  def mapRelative
      (translation : DerivedRuleTranslation Middle Target)
      {Leaf : MiddleJudgment → Type}
      {MappedLeaf : TargetJudgment → Type}
      (mapLeaf : {judgment : MiddleJudgment} →
        Leaf judgment → MappedLeaf (translation.mapJudgment judgment)) :
      {judgment : MiddleJudgment} →
        Middle.RelativeDerivation Leaf judgment →
          Target.RelativeDerivation MappedLeaf
            (translation.mapJudgment judgment)
    | _, .leaf leaf => .leaf (mapLeaf leaf)
    | _, .apply rule premises =>
        let mappedPremises := mapRelativeList translation mapLeaf premises
        let realization := translation.realizeRule rule
        CheckedRuleSystem.RelativeDerivationOperations.bind Target
          (fun reference =>
            CheckedRuleSystem.RelativeDerivationList.getMapped Target
              mappedPremises reference)
          realization.derivation

  /-- Translate an ordered relative derivation list. -/
  def mapRelativeList
      (translation : DerivedRuleTranslation Middle Target)
      {Leaf : MiddleJudgment → Type}
      {MappedLeaf : TargetJudgment → Type}
      (mapLeaf : {judgment : MiddleJudgment} →
        Leaf judgment → MappedLeaf (translation.mapJudgment judgment)) :
      {judgments : List MiddleJudgment} →
        Middle.RelativeDerivationList Leaf judgments →
          Target.RelativeDerivationList MappedLeaf
            (judgments.map translation.mapJudgment)
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (mapRelative translation mapLeaf head)
          (mapRelativeList translation mapLeaf tail)
end

mutual
  /-- Translation preserves every concrete open-leaf occurrence. -/
  def mapRelativeContains
      (translation : DerivedRuleTranslation Middle Target)
      {Leaf : MiddleJudgment → Type}
      {MappedLeaf : TargetJudgment → Type}
      (mapLeaf : {judgment : MiddleJudgment} →
        Leaf judgment → MappedLeaf (translation.mapJudgment judgment))
      {needleJudgment : MiddleJudgment} {needle : Leaf needleJudgment}
      {judgment : MiddleJudgment}
      {derivation : Middle.RelativeDerivation Leaf judgment}
      (occurs : CheckedRuleSystem.RelativeDerivationContains Middle needle derivation) :
      CheckedRuleSystem.RelativeDerivationContains Target (mapLeaf needle)
        (mapRelative translation mapLeaf derivation) :=
    match occurs with
    | .leaf => .leaf
    | .apply premiseOccurs =>
        let mappedPremises := mapRelativeList translation mapLeaf _
        let mappedOccurs :=
          mapRelativeListContains translation mapLeaf premiseOccurs
        let located :=
          CheckedRuleSystem.RelativeDerivationList.locateMapped Target
            mappedPremises mappedOccurs
        let realization := translation.realizeRule _
        CheckedRuleSystem.RelativeDerivationOperations.containsOfBind Target
          (fun reference =>
            CheckedRuleSystem.RelativeDerivationList.getMapped Target
              mappedPremises reference)
          (realization.usesEveryPremise located.sourceReference)
          located.contains

  /-- Ordered-list counterpart of `mapRelativeContains`. -/
  def mapRelativeListContains
      (translation : DerivedRuleTranslation Middle Target)
      {Leaf : MiddleJudgment → Type}
      {MappedLeaf : TargetJudgment → Type}
      (mapLeaf : {judgment : MiddleJudgment} →
        Leaf judgment → MappedLeaf (translation.mapJudgment judgment))
      {needleJudgment : MiddleJudgment} {needle : Leaf needleJudgment}
      {judgments : List MiddleJudgment}
      {derivations : Middle.RelativeDerivationList Leaf judgments}
      (occurs : CheckedRuleSystem.RelativeDerivationListContains Middle needle derivations) :
      CheckedRuleSystem.RelativeDerivationListContains Target (mapLeaf needle)
        (mapRelativeList translation mapLeaf derivations) :=
    match occurs with
    | .head headOccurs =>
        .head (mapRelativeContains translation mapLeaf headOccurs)
    | .tail tailOccurs =>
        .tail (mapRelativeListContains translation mapLeaf tailOccurs)
end

/-- Identity leaves keep every premise at its exact source position. -/
def identityPremiseLeavesFrom
    (system : CheckedRuleSystem SourceJudgment)
    {whole : List SourceJudgment}
    (remaining : List SourceJudgment)
    (embed : {judgment : SourceJudgment} →
      OrderedPremiseReference remaining judgment →
        MappedPremiseReference (fun value => value) whole judgment) :
    system.RelativeDerivationList
      (MappedPremiseReference (fun value => value) whole) remaining :=
  match remaining with
  | [] => .nil
  | _ :: tail =>
      .cons (.leaf (embed .head))
        (identityPremiseLeavesFrom system tail
          (fun reference => embed (.tail reference)))

/-- Every embedded identity premise occurs in `identityPremiseLeavesFrom`. -/
def identityPremiseLeavesFromContains
    (system : CheckedRuleSystem SourceJudgment)
    {whole : List SourceJudgment}
    (remaining : List SourceJudgment)
    (embed : {judgment : SourceJudgment} →
      OrderedPremiseReference remaining judgment →
        MappedPremiseReference (fun value => value) whole judgment)
    {judgment : SourceJudgment}
    (reference : OrderedPremiseReference remaining judgment) :
    CheckedRuleSystem.RelativeDerivationListContains system (embed reference)
      (identityPremiseLeavesFrom system remaining embed) := by
  cases remaining with
  | nil => exact nomatch reference
  | cons head tail =>
      cases reference with
      | head => exact .head .leaf
      | tail prior =>
          exact .tail (identityPremiseLeavesFromContains system tail
            (fun prior => embed (.tail prior)) prior)

/-- The identity derived translation. -/
def identity (system : CheckedRuleSystem SourceJudgment) :
    DerivedRuleTranslation system system where
  mapJudgment := fun judgment => judgment
  realizeRule rule :=
    { derivation :=
        .apply rule
          (identityPremiseLeavesFrom system (system.premises rule)
            (MappedPremiseReference.ofSource (fun value => value)))
      usesEveryPremise := fun reference =>
        .apply
          (identityPremiseLeavesFromContains system (system.premises rule)
            (MappedPremiseReference.ofSource (fun value => value)) reference) }

/-- Compose derived translations by translating and substituting the first
open realization through the second. -/
def compose
    (first : DerivedRuleTranslation Source Middle)
    (second : DerivedRuleTranslation Middle Target) :
    DerivedRuleTranslation Source Target where
  mapJudgment := fun judgment => second.mapJudgment (first.mapJudgment judgment)
  realizeRule rule :=
    let firstRealization := first.realizeRule rule
    let mapLeaf := fun {judgment} reference =>
      MappedPremiseReference.compose first.mapJudgment second.mapJudgment
        (judgment := judgment) reference
    { derivation := mapRelative second mapLeaf firstRealization.derivation
      usesEveryPremise := fun reference => by
        have occurs := mapRelativeContains second mapLeaf
          (firstRealization.usesEveryPremise reference)
        exact CheckedRuleSystem.RelativeDerivationContains.transportNeedle
          (system := Target)
          (MappedPremiseReference.compose_ofSource
            first.mapJudgment second.mapJudgment reference)
          occurs }

theorem identity_mapJudgment
    (system : CheckedRuleSystem SourceJudgment)
    (judgment : SourceJudgment) :
    (identity system).mapJudgment judgment = judgment := rfl

theorem compose_mapJudgment
    (first : DerivedRuleTranslation Source Middle)
    (second : DerivedRuleTranslation Middle Target)
    (judgment : SourceJudgment) :
    (compose first second).mapJudgment judgment =
      second.mapJudgment (first.mapJudgment judgment) := rfl

end DerivedRuleTranslation

/- AXIOM_AUDIT_BEGIN -/
#print axioms OrderedPremiseReference
#print axioms MappedPremiseReference
#print axioms MappedPremiseReference.ofSource
#print axioms MappedPremiseReference.compose
#print axioms MappedPremiseReference.compose_ofSource
#print axioms CheckedRuleSystem.RelativeDerivation
#print axioms CheckedRuleSystem.RelativeDerivationList
#print axioms CheckedRuleSystem.RelativeDerivationOperations.bind
#print axioms CheckedRuleSystem.RelativeDerivationOperations.bindList
#print axioms CheckedRuleSystem.RelativeDerivationOperations.close
#print axioms CheckedRuleSystem.RelativeDerivationOperations.closeList
#print axioms CheckedRuleSystem.RelativeDerivationContains
#print axioms CheckedRuleSystem.RelativeDerivationListContains
#print axioms CheckedRuleSystem.RelativeDerivationContains.transportNeedle
#print axioms CheckedRuleSystem.RelativeDerivationOperations.containsOfBind
#print axioms CheckedRuleSystem.RelativeDerivationOperations.containsListOfBind
#print axioms CheckedRuleSystem.RelativeDerivationList.getMapped
#print axioms CheckedRuleSystem.RelativeDerivationList.DerivationList.getMapped
#print axioms CheckedRuleSystem.RelativeDerivationList.LocatedMappedPremise
#print axioms CheckedRuleSystem.RelativeDerivationList.locateMapped
#print axioms DerivedRuleRealization
#print axioms DerivedRuleTranslation
#print axioms DerivedRuleTranslation.mapDerivationList
#print axioms DerivedRuleTranslation.mapDerivation
#print axioms DerivedRuleTranslation.mapRelative
#print axioms DerivedRuleTranslation.mapRelativeList
#print axioms DerivedRuleTranslation.mapRelativeContains
#print axioms DerivedRuleTranslation.mapRelativeListContains
#print axioms DerivedRuleTranslation.identityPremiseLeavesFrom
#print axioms DerivedRuleTranslation.identityPremiseLeavesFromContains
#print axioms DerivedRuleTranslation.identity
#print axioms DerivedRuleTranslation.compose
#print axioms DerivedRuleTranslation.identity_mapJudgment
#print axioms DerivedRuleTranslation.compose_mapJudgment
/- AXIOM_AUDIT_END -/
