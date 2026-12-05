import ConstitutiveCircularity.Perimeter.Presentation

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/-! ## Returned readings and intrinsic free construction -/

inductive FreeTail : Type
  | first
  | next : FreeTail → FreeTail

inductive PerimeterCursor (P : CircularPresentation) : Type _
  | within
      {node : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      (remaining : PerimeterSpine P.Compatible node) : PerimeterCursor P
  | beyond : FreeTail → PerimeterCursor P

def advanceCursor {P : CircularPresentation} :
    PerimeterCursor P → PerimeterCursor P
  | .within (.advance _ tail) => .within tail
  | .within (.boundary _) => .beyond .first
  | .beyond tail => .beyond (.next tail)

inductive CursorAdvance (P : CircularPresentation) :
    PerimeterCursor P → PerimeterCursor P → Type _
  | withinAdvance
      {node nextNode : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      (nextCompatible : P.Compatible node.implicit nextNode.explicit)
      (tail : PerimeterSpine P.Compatible nextNode) :
      CursorAdvance P
        (.within (.advance nextCompatible tail))
        (.within tail)
  | leaveBoundary
      (node : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance) :
      CursorAdvance P (.within (.boundary node)) (.beyond .first)
  | beyondAdvance
      (tail : FreeTail) :
      CursorAdvance P (.beyond tail) (.beyond (.next tail))

inductive PositiveCursorAdvance (P : CircularPresentation) :
    PerimeterCursor P → PerimeterCursor P → Type _
  | one : CursorAdvance P a b → PositiveCursorAdvance P a b
  | followedBy :
      PositiveCursorAdvance P a b →
      CursorAdvance P b c →
      PositiveCursorAdvance P a c

def cursorAdvanceGraph
    {P : CircularPresentation}
    (cursor : PerimeterCursor P) :
    CursorAdvance P cursor (advanceCursor cursor) :=
  match cursor with
  | .within (.boundary node) => .leaveBoundary node
  | .within (.advance compatible tail) =>
      .withinAdvance compatible tail
  | .beyond tail => .beyondAdvance tail

inductive StructuralDepth : Type
  | root
  | next : StructuralDepth → StructuralDepth

inductive ProperStructuralDepth : StructuralDepth → StructuralDepth → Type
  | direct (depth : StructuralDepth) :
      ProperStructuralDepth depth (.next depth)
  | later : ProperStructuralDepth shallower deeper →
      ProperStructuralDepth shallower (.next deeper)

inductive PositiveUnaryExtension : Type
  | one
  | more : PositiveUnaryExtension → PositiveUnaryExtension

def PositiveUnaryExtension.applyDepth :
    PositiveUnaryExtension → StructuralDepth → StructuralDepth
  | .one, depth => .next depth
  | .more extension, depth => .next (extension.applyDepth depth)

def PositiveUnaryExtension.applyDepth_next
    (extension : PositiveUnaryExtension)
    (depth : StructuralDepth) :
    extension.applyDepth (.next depth) =
      .next (extension.applyDepth depth) := by
  induction extension with
  | one => rfl
  | more extension inductionHypothesis =>
      exact congrArg StructuralDepth.next inductionHypothesis

def PositiveUnaryExtension.applyDepth_ne_self :
    (depth : StructuralDepth) → (extension : PositiveUnaryExtension) →
      extension.applyDepth depth = depth → False
  | .root, .one, equality => nomatch equality
  | .root, .more _extension, equality => nomatch equality
  | .next depth, extension, equality =>
      PositiveUnaryExtension.applyDepth_ne_self depth extension
        (StructuralDepth.next.inj
          ((extension.applyDepth_next depth).symm.trans equality))

namespace ProperStructuralDepth

def toPositiveExtension
    {shallower deeper : StructuralDepth} :
    ProperStructuralDepth shallower deeper →
      Σ extension : PositiveUnaryExtension,
        PLift (deeper = extension.applyDepth shallower)
  | .direct _ => ⟨.one, ⟨rfl⟩⟩
  | .later proper =>
      let result := proper.toPositiveExtension
      ⟨.more result.1,
        ⟨congrArg StructuralDepth.next result.2.down⟩⟩

def trans : ProperStructuralDepth a b → ProperStructuralDepth b c →
    ProperStructuralDepth a c
  | left, .direct _ => .later left
  | left, .later right => .later (trans left right)

theorem irreflexive
    (depth : StructuralDepth) : ProperStructuralDepth depth depth → False :=
  fun proper =>
    let result := proper.toPositiveExtension
    result.1.applyDepth_ne_self depth result.2.down.symm

end ProperStructuralDepth

def spineDepth
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} :
    PerimeterSpine P.Compatible node → StructuralDepth
  | .boundary _ => .root
  | .advance _ tail => .next (spineDepth tail)

inductive ProperSpineSuffix
    {P : CircularPresentation} :
    {sourceNode : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} →
    PerimeterSpine P.Compatible sourceNode →
    {targetNode : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} →
    PerimeterSpine P.Compatible targetNode → Type _
  | direct
      {node nextNode : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      {compatible : P.Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine P.Compatible nextNode} :
      ProperSpineSuffix (.advance compatible tail) tail
  | later
      {node nextNode targetNode : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      {compatible : P.Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine P.Compatible nextNode}
      {target : PerimeterSpine P.Compatible targetNode} :
      ProperSpineSuffix tail target →
      ProperSpineSuffix (.advance compatible tail) target

namespace ProperSpineSuffix

def toStructuralDepth
    {P : CircularPresentation}
    {sourceNode targetNode : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {source : PerimeterSpine P.Compatible sourceNode}
    {target : PerimeterSpine P.Compatible targetNode} :
    ProperSpineSuffix source target →
      ProperStructuralDepth (spineDepth target) (spineDepth source)
  | .direct => .direct _
  | .later suffix => .later suffix.toStructuralDepth

def trans
    {P : CircularPresentation}
    {aNode bNode cNode : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {a : PerimeterSpine P.Compatible aNode}
    {b : PerimeterSpine P.Compatible bNode}
    {c : PerimeterSpine P.Compatible cNode} :
    ProperSpineSuffix a b → ProperSpineSuffix b c →
      ProperSpineSuffix a c
  | .direct, right => .later right
  | .later left, right => .later (trans left right)

theorem irreflexive
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (spine : PerimeterSpine P.Compatible node) :
    ProperSpineSuffix spine spine → False :=
  fun suffix => ProperStructuralDepth.irreflexive _ suffix.toStructuralDepth

end ProperSpineSuffix

inductive ProperFreeTail : FreeTail → FreeTail → Type
  | direct (tail : FreeTail) : ProperFreeTail tail (.next tail)
  | later : ProperFreeTail source target →
      ProperFreeTail source (.next target)

namespace ProperFreeTail

def applyTail :
    PositiveUnaryExtension → FreeTail → FreeTail
  | .one, tail => .next tail
  | .more extension, tail => .next (applyTail extension tail)

def applyTail_next
    (extension : PositiveUnaryExtension)
    (tail : FreeTail) :
    applyTail extension (.next tail) = .next (applyTail extension tail) := by
  induction extension with
  | one => rfl
  | more extension inductionHypothesis =>
      exact congrArg FreeTail.next inductionHypothesis

def applyTail_ne_self :
    (tail : FreeTail) → (extension : PositiveUnaryExtension) →
      applyTail extension tail = tail → False
  | .first, .one, equality => nomatch equality
  | .first, .more _extension, equality => nomatch equality
  | .next tail, extension, equality =>
      applyTail_ne_self tail extension
        (FreeTail.next.inj
          ((applyTail_next extension tail).symm.trans equality))

def toPositiveExtension
    {source target : FreeTail} : ProperFreeTail source target →
    Σ extension : PositiveUnaryExtension,
      PLift (target = applyTail extension source)
  | .direct _ => ⟨.one, ⟨rfl⟩⟩
  | .later proper =>
      let result := proper.toPositiveExtension
      ⟨.more result.1, ⟨congrArg FreeTail.next result.2.down⟩⟩

def trans : ProperFreeTail a b → ProperFreeTail b c → ProperFreeTail a c
  | left, .direct _ => .later left
  | left, .later right => .later (trans left right)

theorem irreflexive (tail : FreeTail) : ProperFreeTail tail tail → False :=
  fun proper =>
    let result := proper.toPositiveExtension
    applyTail_ne_self tail result.1 result.2.down.symm

end ProperFreeTail

inductive CursorFuture (P : CircularPresentation) :
    PerimeterCursor P → PerimeterCursor P → Type _
  | withinSuffix
      {sourceNode targetNode : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      {source : PerimeterSpine P.Compatible sourceNode}
      {target : PerimeterSpine P.Compatible targetNode} :
      ProperSpineSuffix source target →
      CursorFuture P (.within source) (.within target)
  | withinBeyond
      {sourceNode : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      {source : PerimeterSpine P.Compatible sourceNode}
      (tail : FreeTail) : CursorFuture P (.within source) (.beyond tail)
  | beyondTail
      {source target : FreeTail} :
      ProperFreeTail source target →
      CursorFuture P (.beyond source) (.beyond target)

namespace CursorFuture

inductive Measure : Type
  | within : StructuralDepth → Measure
  | beyond : FreeTail → Measure

def measure
    {P : CircularPresentation} : PerimeterCursor P → Measure
  | .within spine => .within (spineDepth spine)
  | .beyond tail => .beyond tail

inductive ProperMeasure : Measure → Measure → Type
  | within
      {source target : StructuralDepth} :
      ProperStructuralDepth target source →
        ProperMeasure (.within source) (.within target)
  | cross
      (source : StructuralDepth) (target : FreeTail) :
      ProperMeasure (.within source) (.beyond target)
  | beyond
      {source target : FreeTail} :
      ProperFreeTail source target →
        ProperMeasure (.beyond source) (.beyond target)

namespace ProperMeasure

theorem irreflexive (point : Measure) : ProperMeasure point point → False := by
  cases point with
  | within depth =>
      intro later
      cases later with
      | within deeper => exact ProperStructuralDepth.irreflexive depth deeper
  | beyond tail =>
      intro later
      cases later with
      | beyond deeper => exact ProperFreeTail.irreflexive tail deeper

end ProperMeasure

def toProperMeasure
    {P : CircularPresentation}
    {source target : PerimeterCursor P} :
    CursorFuture P source target → ProperMeasure (measure source) (measure target)
  | .withinSuffix suffix => .within suffix.toStructuralDepth
  | .withinBeyond tail => .cross _ tail
  | .beyondTail later => .beyond later

def trans
    {P : CircularPresentation}
    {a b c : PerimeterCursor P} :
    CursorFuture P a b → CursorFuture P b c → CursorFuture P a c
  | .withinSuffix left, .withinSuffix right =>
      .withinSuffix (ProperSpineSuffix.trans left right)
  | .withinSuffix _, .withinBeyond tail => .withinBeyond tail
  | .withinBeyond _, @CursorFuture.beyondTail _ _ target right =>
      .withinBeyond target
  | .beyondTail left, .beyondTail right =>
      .beyondTail (ProperFreeTail.trans left right)

theorem irreflexive
    {P : CircularPresentation}
    (cursor : PerimeterCursor P) : CursorFuture P cursor cursor → False :=
  fun future => ProperMeasure.irreflexive (measure cursor) future.toProperMeasure

end CursorFuture

def CursorAdvance.toFuture
    {P : CircularPresentation}
    {source target : PerimeterCursor P} :
    CursorAdvance P source target → CursorFuture P source target
  | .withinAdvance _ _ => .withinSuffix .direct
  | .leaveBoundary _ => .withinBeyond .first
  | .beyondAdvance tail => .beyondTail (.direct tail)

def PositiveCursorAdvance.toFuture
    {P : CircularPresentation}
    {source target : PerimeterCursor P} :
    PositiveCursorAdvance P source target → CursorFuture P source target
  | .one step => step.toFuture
  | .followedBy previous step => previous.toFuture.trans step.toFuture

theorem positiveCursorAdvance_irreflexive
    {P : CircularPresentation}
    {cursor : PerimeterCursor P} :
    PositiveCursorAdvance P cursor cursor → False :=
  fun positive => CursorFuture.irreflexive cursor positive.toFuture


end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.FreeTail
#print axioms StrongPerimetralTurning.PerimeterCursor
#print axioms StrongPerimetralTurning.advanceCursor
#print axioms StrongPerimetralTurning.CursorAdvance
#print axioms StrongPerimetralTurning.PositiveCursorAdvance
#print axioms StrongPerimetralTurning.cursorAdvanceGraph
#print axioms StrongPerimetralTurning.StructuralDepth
#print axioms StrongPerimetralTurning.ProperStructuralDepth
#print axioms StrongPerimetralTurning.PositiveUnaryExtension
#print axioms StrongPerimetralTurning.PositiveUnaryExtension.applyDepth
#print axioms StrongPerimetralTurning.PositiveUnaryExtension.applyDepth_next
#print axioms StrongPerimetralTurning.PositiveUnaryExtension.applyDepth_ne_self
#print axioms StrongPerimetralTurning.ProperStructuralDepth.toPositiveExtension
#print axioms StrongPerimetralTurning.ProperStructuralDepth.trans
#print axioms StrongPerimetralTurning.ProperStructuralDepth.irreflexive
#print axioms StrongPerimetralTurning.spineDepth
#print axioms StrongPerimetralTurning.ProperSpineSuffix
#print axioms StrongPerimetralTurning.ProperSpineSuffix.toStructuralDepth
#print axioms StrongPerimetralTurning.ProperSpineSuffix.trans
#print axioms StrongPerimetralTurning.ProperSpineSuffix.irreflexive
#print axioms StrongPerimetralTurning.ProperFreeTail
#print axioms StrongPerimetralTurning.ProperFreeTail.applyTail
#print axioms StrongPerimetralTurning.ProperFreeTail.applyTail_next
#print axioms StrongPerimetralTurning.ProperFreeTail.applyTail_ne_self
#print axioms StrongPerimetralTurning.ProperFreeTail.toPositiveExtension
#print axioms StrongPerimetralTurning.ProperFreeTail.trans
#print axioms StrongPerimetralTurning.ProperFreeTail.irreflexive
#print axioms StrongPerimetralTurning.CursorFuture
#print axioms StrongPerimetralTurning.CursorFuture.Measure
#print axioms StrongPerimetralTurning.CursorFuture.measure
#print axioms StrongPerimetralTurning.CursorFuture.ProperMeasure
#print axioms StrongPerimetralTurning.CursorFuture.ProperMeasure.irreflexive
#print axioms StrongPerimetralTurning.CursorFuture.toProperMeasure
#print axioms StrongPerimetralTurning.CursorFuture.trans
#print axioms StrongPerimetralTurning.CursorFuture.irreflexive
#print axioms StrongPerimetralTurning.CursorAdvance.toFuture
#print axioms StrongPerimetralTurning.PositiveCursorAdvance.toFuture
#print axioms StrongPerimetralTurning.positiveCursorAdvance_irreflexive
/- AXIOM_AUDIT_END -/
