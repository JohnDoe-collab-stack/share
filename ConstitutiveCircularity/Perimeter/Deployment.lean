import ConstitutiveCircularity.Segmented.Regime
import ConstitutiveCircularity.Perimeter.GeneratedHistory

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

def positiveAtRemaining
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data) : PositiveConstitution P :=
  ⟨.within remaining, data, difference⟩

def deployRemaining
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} :
    (remaining : PerimeterSpine P.Compatible node) →
    (data : FreeConstitution P (.within remaining)) →
    (difference : BoundaryDifference P data) →
    Σ target : PositiveConstitution P,
      GeneratedHistory (positiveAtRemaining P remaining data difference) target
  | @PerimeterSpine.boundary _ _ _ _ _ node, data, difference =>
      ⟨positiveAtRemaining P (.boundary node) data difference, .root⟩
  | @PerimeterSpine.advance _ _ _ _ _ node _nextNode compatible tail,
      data, difference =>
      let source :=
        positiveAtRemaining P (.advance compatible tail) data difference
      let next := canonicalTarget source
      let rest := deployRemaining P tail next.2.1 next.2.2
      ⟨rest.1,
        History.append
          (.extend .root (generatedStepOfFreeK source))
          rest.2⟩

def perimeterDeployment (P : CircularPresentation) : RootedGeneratedHistory P :=
  let deployed := deployRemaining P P.perimeter
    FreeConstitution.root BoundaryDifference.initial
  ⟨deployed.1, deployed.2⟩

def perimeterEndpoint (P : CircularPresentation) : PositiveConstitution P :=
  (perimeterDeployment P).endpoint

def perimeterHistory (P : CircularPresentation) :
    GeneratedHistory (initialPositive P) (perimeterEndpoint P) :=
  (perimeterDeployment P).history

theorem deployRemaining_finalCursor
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data) :
    (deployRemaining P remaining data difference).1.1 =
      .within (.boundary remaining.finalNode) := by
  induction remaining with
  | boundary node => rfl
  | @advance node nextNode compatible tail ih =>
      change
        (deployRemaining P tail
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.1
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.2).1.1 =
          .within (.boundary tail.finalNode)
      exact ih _ _

theorem perimeterEndpoint_cursor_boundary
    (P : CircularPresentation) :
    (perimeterEndpoint P).1 =
      .within (.boundary P.perimeter.finalNode) :=
  deployRemaining_finalCursor P P.perimeter
    FreeConstitution.root BoundaryDifference.initial

def generate_after_perimeter
    (P : CircularPresentation) :
    Σ target : PositiveConstitution P,
      GeneratedStep (perimeterEndpoint P) target :=
  generate (perimeterEndpoint P)

theorem generate_after_perimeter_is_beyond
    (P : CircularPresentation) :
    (generate_after_perimeter P).1.1 = .beyond .first := by
  change advanceCursor (perimeterEndpoint P).1 = .beyond .first
  rw [perimeterEndpoint_cursor_boundary]
  rfl

def oneStepAfterPerimeter (P : CircularPresentation) :
    RootedGeneratedHistory P :=
  appendGenerated (perimeterDeployment P) (generate_after_perimeter P)

def oneStepAfterPerimeterStrict
    (P : CircularPresentation) :
    StrictConstitutivePrefix
      (perimeterDeployment P) (oneStepAfterPerimeter P) :=
  { continuation :=
      { predecessor := perimeterEndpoint P
        priorHistory := .root
        lastStep := (generate_after_perimeter P).2 }
    historyExact := rfl }

theorem oneStepAfterPerimeter_ne
    (P : CircularPresentation) :
    oneStepAfterPerimeter P ≠ perimeterDeployment P :=
  fun equality => strictPrefix_ne (oneStepAfterPerimeterStrict P) equality

/- The canonical perimeter and its freely generated successor instantiate the
   circle-independent boundary generator. -/
def perimetralBoundaryGenerator
    (P : CircularPresentation) :
    AbstractSegmentedTurning.BoundaryGenerator
      (RootedGeneratedHistory P) (@StrictConstitutivePrefix P) :=
  { boundary := perimeterDeployment P
    continuation := oneStepAfterPerimeter P
    generates := oneStepAfterPerimeterStrict P
    extensionIrreflexive := fun _history strict =>
      strictPrefix_ne strict rfl }

inductive GeneratedOnlyPath
    {P : CircularPresentation} :
    {source target : PositiveConstitution P} →
    GeneratedHistory source target → Prop
  | root : GeneratedOnlyPath (.root : GeneratedHistory source source)
  | extend
      {source middle : PositiveConstitution P}
      {history : GeneratedHistory source middle}
      (generated : GeneratedOnlyPath history) :
      GeneratedOnlyPath
        (.extend history (generatedStepOfFreeK middle))

def prependGeneratedOnly
    {P : CircularPresentation}
    {source target : PositiveConstitution P}
    {continuation : GeneratedHistory (canonicalTarget source) target}
    (generated : GeneratedOnlyPath continuation) :
    GeneratedOnlyPath
      (History.append
        (.extend .root (generatedStepOfFreeK source)) continuation) :=
  match generated with
  | .root => .extend .root
  | .extend previous => .extend (prependGeneratedOnly previous)

def deployRemaining_generatedOnly
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data) :
    GeneratedOnlyPath (deployRemaining P remaining data difference).2 := by
  induction remaining with
  | boundary node => exact .root
  | @advance node nextNode compatible tail ih =>
      exact prependGeneratedOnly (ih _ _)

def GeneratedOnlyByFreeConstruction
    {P : CircularPresentation}
    (history : RootedGeneratedHistory P) : Prop :=
  GeneratedOnlyPath history.history

def perimeterDeployment_generatedOnly
    (P : CircularPresentation) :
    GeneratedOnlyByFreeConstruction (perimeterDeployment P) :=
  deployRemaining_generatedOnly P P.perimeter
    FreeConstitution.root BoundaryDifference.initial

inductive FreePartialPath
    (P : CircularPresentation) :
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} →
    (remaining : PerimeterSpine P.Compatible node) →
    (data : FreeConstitution P (.within remaining)) →
    (difference : BoundaryDifference P data) →
    GeneratedHistory (initialPositive P)
      (positiveAtRemaining P remaining data difference) → Prop
  | root :
      FreePartialPath P P.perimeter
        FreeConstitution.root
        BoundaryDifference.initial
        (.root : GeneratedHistory (initialPositive P) (initialPositive P))
  | advance
      {node nextNode : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      {compatible : P.Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine P.Compatible nextNode}
      {data : FreeConstitution P (.within (.advance compatible tail))}
      {difference : BoundaryDifference P data}
      {history : GeneratedHistory (initialPositive P)
        (positiveAtRemaining P (.advance compatible tail) data difference)}
      (previous : FreePartialPath P (.advance compatible tail)
        data difference history) :
      FreePartialPath P tail
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail) data difference)).2.1
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail) data difference)).2.2
        (.extend history
          (generatedStepOfFreeK
            (positiveAtRemaining P (.advance compatible tail) data difference)))

namespace FreePartialPath

def rootedAt
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    {data : FreeConstitution P (.within remaining)}
    {difference : BoundaryDifference P data}
    (history : GeneratedHistory (initialPositive P)
      (positiveAtRemaining P remaining data difference)) :
    RootedGeneratedHistory P :=
  ⟨positiveAtRemaining P remaining data difference, history⟩

def completedRooted
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (history : GeneratedHistory (initialPositive P)
      (positiveAtRemaining P remaining data difference)) :
    RootedGeneratedHistory P :=
  let deployed := deployRemaining P remaining data difference
  ⟨deployed.1, History.append history deployed.2⟩

theorem completion
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    {data : FreeConstitution P (.within remaining)}
    {difference : BoundaryDifference P data}
    {history : GeneratedHistory (initialPositive P)
      (positiveAtRemaining P remaining data difference)}
    (partialPath : FreePartialPath P remaining data difference history) :
    completedRooted remaining data difference history =
      perimeterDeployment P := by
  induction partialPath with
  | root =>
      exact rootedHistoryEq
        (first := completedRooted P.perimeter
          FreeConstitution.root BoundaryDifference.initial History.root)
        (second := perimeterDeployment P)
        rfl
        (heq_of_eq
          (History.root_append
            (deployRemaining P P.perimeter
              FreeConstitution.root BoundaryDifference.initial).2))
  | @advance node nextNode compatible tail data difference history previous ih =>
      let source :=
        positiveAtRemaining P (.advance compatible tail) data difference
      let one : GeneratedHistory source (canonicalTarget source) :=
        .extend .root (generatedStepOfFreeK source)
      let rest := deployRemaining P tail
        (canonicalTarget source).2.1 (canonicalTarget source).2.2
      have historyExact :
          History.append history (History.append one rest.2) =
            History.append (History.append history one) rest.2 :=
        (History.append_associative history one rest.2).symm
      have currentEqualsNext :
          completedRooted (.advance compatible tail) data difference history =
            completedRooted tail
              (canonicalTarget source).2.1
              (canonicalTarget source).2.2
              (.extend history (generatedStepOfFreeK source)) :=
        rootedHistoryEq rfl (heq_of_eq historyExact)
      exact currentEqualsNext.symm.trans ih

def finish
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} :
    (remaining : PerimeterSpine P.Compatible node) →
    (data : FreeConstitution P (.within remaining)) →
    (difference : BoundaryDifference P data) →
    (history : GeneratedHistory (initialPositive P)
      (positiveAtRemaining P remaining data difference)) →
    FreePartialPath P remaining data difference history →
    Σ finalData : FreeConstitution P
        (.within (.boundary remaining.finalNode)),
      Σ finalDifference : BoundaryDifference P finalData,
        Σ finalHistory : GeneratedHistory (initialPositive P)
          (positiveAtRemaining P (.boundary remaining.finalNode)
            finalData finalDifference),
          PLift (FreePartialPath P (.boundary remaining.finalNode)
            finalData finalDifference finalHistory)
  | @PerimeterSpine.boundary _ _ _ _ _ boundaryNode,
      data, difference, history, partialPath =>
      ⟨data, difference, history, ⟨partialPath⟩⟩
  | @PerimeterSpine.advance _ _ _ _ _ sourceNode _nextNode compatible tail,
      data, difference, history, partialPath =>
      finish tail
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail)
            data difference)).2.1
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail)
            data difference)).2.2
        (.extend history
          (generatedStepOfFreeK
            (positiveAtRemaining P (.advance compatible tail)
              data difference)))
        (.advance partialPath)

end FreePartialPath

inductive FreePartialRealization
    (P : CircularPresentation) : RootedGeneratedHistory P → Type _
  | ofPath
      {node : LocalNode
        P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
      {remaining : PerimeterSpine P.Compatible node}
      {data : FreeConstitution P (.within remaining)}
      {difference : BoundaryDifference P data}
      {history : GeneratedHistory (initialPositive P)
        (positiveAtRemaining P remaining data difference)} :
      FreePartialPath P remaining data difference history →
      FreePartialRealization P
        ⟨positiveAtRemaining P remaining data difference, history⟩

def prefixFromCompletedRooted
    {P : CircularPresentation}
    (current : RootedGeneratedHistory P)
    {target : PositiveConstitution P}
    (continuation : GeneratedHistory current.endpoint target)
    (completion : appendRooted current continuation = perimeterDeployment P) :
    ConstitutivePrefix current (perimeterDeployment P) :=
  Eq.rec
    (motive := fun completed _ => ConstitutivePrefix current completed)
    (⟨continuation, rfl⟩ :
      ConstitutivePrefix current (appendRooted current continuation))
    completion

def partial_is_prefix_of_perimeter
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P} :
    FreePartialRealization P history →
      ConstitutivePrefix history (perimeterDeployment P)
  | .ofPath partialPath => by
      exact prefixFromCompletedRooted _
        (deployRemaining P _ _ _).2 partialPath.completion

def transportFreePartialRealization
    {P : CircularPresentation}
    {first second : RootedGeneratedHistory P}
    (equality : first = second) :
    FreePartialRealization P first → FreePartialRealization P second :=
  Eq.rec
    (motive := fun target _ =>
      FreePartialRealization P first → FreePartialRealization P target)
    (fun realization => realization)
    equality

def perimeterPartialPath (P : CircularPresentation) :
    FreePartialRealization P (perimeterDeployment P) := by
  let rootPath := FreePartialPath.root (P := P)
  let finished := FreePartialPath.finish P.perimeter
    FreeConstitution.root BoundaryDifference.initial History.root rootPath
  let finishedRooted : RootedGeneratedHistory P :=
    ⟨positiveAtRemaining P (.boundary P.perimeter.finalNode)
        finished.1 finished.2.1,
      finished.2.2.1⟩
  have exactPerimeter : finishedRooted = perimeterDeployment P := by
    simpa only [finishedRooted, FreePartialPath.completedRooted,
      deployRemaining, History.append] using
      finished.2.2.2.down.completion
  exact transportFreePartialRealization exactPerimeter
    (.ofPath finished.2.2.2.down)

def perimeterIsFreePartial (P : CircularPresentation) :
    FreePartialRealization P (perimeterDeployment P) :=
  perimeterPartialPath P

def deployPositionToOccurrence
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} :
    (remaining : PerimeterSpine P.Compatible node) →
    (data : FreeConstitution P (.within remaining)) →
    (difference : BoundaryDifference P data) →
    NonClosingPosition remaining →
      History.Occurrence (deployRemaining P remaining data difference).2
  | @PerimeterSpine.advance _ _ _ _ _ sourceNode _nextNode compatible tail,
      data, difference, .here =>
      History.embedLeftOccurrence
        (.last : History.Occurrence
          (.extend .root (generatedStepOfFreeK
            (positiveAtRemaining P (.advance compatible tail) data difference))))
        (deployRemaining P tail
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.1
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.2).2
  | @PerimeterSpine.advance _ _ _ _ _ sourceNode _nextNode compatible tail,
      data, difference, .later position =>
      History.embedRightOccurrence
        (.extend .root (generatedStepOfFreeK
          (positiveAtRemaining P (.advance compatible tail) data difference)))
        (deployPositionToOccurrence P tail
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.1
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail) data difference)).2.2
          position)

def decodeDeploymentOccurrence
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} :
    (remaining : PerimeterSpine P.Compatible node) →
    (data : FreeConstitution P (.within remaining)) →
    (difference : BoundaryDifference P data) →
    (occurrence : History.Occurrence
      (deployRemaining P remaining data difference).2) →
      Σ position : NonClosingPosition remaining,
        PLift (deployPositionToOccurrence P remaining data difference position =
          occurrence)
  | @PerimeterSpine.boundary _ _ _ _ _ boundaryNode,
      _data, _difference, occurrence => nomatch occurrence
  | @PerimeterSpine.advance _ _ _ _ _ sourceNode _nextNode compatible tail,
      data, difference, occurrence =>
      match classifyDeploymentOccurrence
          (deployRemaining P tail
            (canonicalTarget
              (positiveAtRemaining P (.advance compatible tail)
                data difference)).2.1
            (canonicalTarget
              (positiveAtRemaining P (.advance compatible tail)
                data difference)).2.2).2
          occurrence with
      | .inl hereExact =>
          ⟨NonClosingPosition.here, ⟨hereExact.down.symm⟩⟩
      | .inr ⟨later, laterExact⟩ =>
          let decoded := decodeDeploymentOccurrence P tail
              (canonicalTarget
                (positiveAtRemaining P (.advance compatible tail)
                  data difference)).2.1
              (canonicalTarget
                (positiveAtRemaining P (.advance compatible tail)
                  data difference)).2.2
              later
          ⟨NonClosingPosition.later decoded.1,
            ⟨(congrArg
              (History.embedRightOccurrence
                (.extend .root (generatedStepOfFreeK
                  (positiveAtRemaining P (.advance compatible tail)
                    data difference))))
              decoded.2.down).trans laterExact.down.symm⟩⟩

def deployOccurrenceToPosition
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (occurrence : History.Occurrence
      (deployRemaining P remaining data difference).2) :
    NonClosingPosition remaining :=
  (decodeDeploymentOccurrence P remaining data difference occurrence).1

theorem deployOccurrence_position_roundTrip
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (occurrence : History.Occurrence
      (deployRemaining P remaining data difference).2) :
    deployPositionToOccurrence P remaining data difference
      (deployOccurrenceToPosition P remaining data difference occurrence) =
        occurrence :=
  (decodeDeploymentOccurrence P remaining data difference occurrence).2.down

theorem deployPositionToOccurrence_injective
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data) :
    Function.Injective
      (deployPositionToOccurrence P remaining data difference) := by
  induction remaining with
  | boundary node =>
      intro first
      exact nomatch first
  | @advance node nextNode compatible tail inductionHypothesis =>
      intro first second equality
      cases first with
      | here =>
          cases second with
          | here => rfl
          | later second =>
              exact False.elim (History.leftRightDisjoint
                (.last : History.Occurrence
                  (.extend .root (generatedStepOfFreeK
                    (positiveAtRemaining P (.advance compatible tail)
                      data difference))))
                (deployPositionToOccurrence P tail _ _ second) equality)
      | later first =>
          cases second with
          | here =>
              exact False.elim (History.leftRightDisjoint
                (.last : History.Occurrence
                  (.extend .root (generatedStepOfFreeK
                    (positiveAtRemaining P (.advance compatible tail)
                      data difference))))
                (deployPositionToOccurrence P tail _ _ first) equality.symm)
          | later second =>
              apply congrArg NonClosingPosition.later
              apply inductionHypothesis _ _
              exact History.embedRightOccurrence_injective _ equality

theorem deployPosition_occurrence_roundTrip
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (position : NonClosingPosition remaining) :
    deployOccurrenceToPosition P remaining data difference
      (deployPositionToOccurrence P remaining data difference position) =
        position := by
  induction position with
  | @here node nextNode compatible tail =>
      apply deployPositionToOccurrence_injective P
        (.advance compatible tail) data difference
      exact deployOccurrence_position_roundTrip P _ _ _
        (deployPositionToOccurrence P (.advance compatible tail)
          data difference .here)
  | @later node nextNode compatible tail position inductionHypothesis =>
      apply deployPositionToOccurrence_injective P
        (.advance compatible tail) data difference
      exact deployOccurrence_position_roundTrip P _ _ _
        (deployPositionToOccurrence P (.advance compatible tail)
          data difference (.later position))

def requirementToOccurrence
    (P : CircularPresentation) :
    NonClosingPosition P.perimeter →
      History.Occurrence (perimeterHistory P) :=
  deployPositionToOccurrence P P.perimeter
    FreeConstitution.root BoundaryDifference.initial

def occurrenceToRequirement
    (P : CircularPresentation) :
    History.Occurrence (perimeterHistory P) →
      NonClosingPosition P.perimeter :=
  deployOccurrenceToPosition P P.perimeter
    FreeConstitution.root BoundaryDifference.initial

theorem occurrenceToRequirement_toOccurrence
    (P : CircularPresentation)
    (occurrence : History.Occurrence (perimeterHistory P)) :
    requirementToOccurrence P (occurrenceToRequirement P occurrence) =
      occurrence :=
  deployOccurrence_position_roundTrip P P.perimeter
    FreeConstitution.root BoundaryDifference.initial occurrence

theorem requirementToOccurrence_toRequirement
    (P : CircularPresentation)
    (position : NonClosingPosition P.perimeter) :
    occurrenceToRequirement P (requirementToOccurrence P position) =
      position :=
  deployPosition_occurrence_roundTrip P P.perimeter
    FreeConstitution.root BoundaryDifference.initial position

theorem requirementToOccurrence_injective
    (P : CircularPresentation) :
    Function.Injective (requirementToOccurrence P) := by
  intro first second equality
  exact (requirementToOccurrence_toRequirement P first).symm.trans
    ((congrArg (occurrenceToRequirement P) equality).trans
      (requirementToOccurrence_toRequirement P second))

def positionSourceStateAux
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance} :
    (remaining : PerimeterSpine P.Compatible node) →
    (data : FreeConstitution P (.within remaining)) →
    (difference : BoundaryDifference P data) →
    NonClosingPosition remaining → PositiveConstitution P
  | @PerimeterSpine.advance _ _ _ _ _ sourceNode _nextNode compatible tail,
      data, difference, .here =>
      positiveAtRemaining P (.advance compatible tail) data difference
  | @PerimeterSpine.advance _ _ _ _ _ sourceNode _nextNode compatible tail,
      data, difference, .later position =>
      positionSourceStateAux P tail
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail) data difference)).2.1
        (canonicalTarget
          (positiveAtRemaining P (.advance compatible tail) data difference)).2.2
        position

def positionSourceState
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (position : NonClosingPosition remaining) : PositiveConstitution P :=
  positionSourceStateAux P remaining data difference position

def positionTargetState
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (position : NonClosingPosition remaining) : PositiveConstitution P :=
  canonicalTarget (positionSourceState P data difference position)

private def positionSourceCursorReachAux
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    (remaining : PerimeterSpine P.Compatible node)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (position : NonClosingPosition remaining) :
    CursorReach P (.within remaining)
      (positionSourceState P data difference position).1 :=
  match remaining, position with
  | .advance _compatible _tail, .here => .root
  | .advance compatible tail, .later position =>
      let source :=
        positiveAtRemaining P (.advance compatible tail) data difference
      let target := canonicalTarget source
      have firstReach :
          CursorReach P (.within (.advance compatible tail)) target.1 :=
        .extend .root
          (generatedStepCursorAdvance (generatedStepOfFreeK source))
      CursorReach.trans firstReach
        (positionSourceCursorReachAux P tail target.2.1 target.2.2 position)

def positionSourceCursorReach
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (position : NonClosingPosition remaining) :
    CursorReach P (.within remaining)
      (positionSourceState P data difference position).1 :=
  positionSourceCursorReachAux P remaining data difference position

def positionLocatedStep
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (position : NonClosingPosition remaining) :
    History.LocatedStep (@GeneratedStep P) :=
  ⟨positionSourceState P data difference position,
    positionTargetState P data difference position,
    generatedStepOfFreeK (positionSourceState P data difference position)⟩

namespace NonClosingPrecedes

private theorem sourceCursorFutureAt
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    {first second : NonClosingPosition remaining}
    (precedes : NonClosingPrecedes remaining first second)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data) :
    Nonempty (CursorFuture P
      (positionSourceState P data difference first).1
      (positionSourceState P data difference second).1) := by
  induction precedes with
  | @here_later node nextNode nextCompatible tail position =>
      let source :=
        positiveAtRemaining P (.advance nextCompatible tail) data difference
      let target := canonicalTarget source
      have firstFuture : CursorFuture P source.1 target.1 :=
        (generatedStepCursorAdvance (generatedStepOfFreeK source)).toFuture
      exact ⟨firstFuture.transReach
        (positionSourceCursorReach P target.2.1 target.2.2 position)⟩
  | @later_later node nextNode nextCompatible tail first second precedes inductionHypothesis =>
      let source :=
        positiveAtRemaining P (.advance nextCompatible tail) data difference
      let target := canonicalTarget source
      exact inductionHypothesis target.2.1 target.2.2

end NonClosingPrecedes

namespace NonClosingNext

/- Canonically adjacent non-closing positions meet at exactly the same
   positive constitution: the target of the first required step is the source
   of the second.  This is structural adjacency, not a numerical rank fact. -/
theorem target_eq_source
    {P : CircularPresentation}
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    {first second : NonClosingPosition remaining}
    (next : NonClosingNext remaining first second)
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data) :
    (positionLocatedStep P data difference first).target =
      (positionLocatedStep P data difference second).source := by
  induction next with
  | @here_next node nextNode thirdNode firstCompatible secondCompatible tail =>
      rfl
  | @later_next node nextNode nextCompatible tail first second next inductionHypothesis =>
      let source :=
        positiveAtRemaining P (.advance nextCompatible tail) data difference
      exact inductionHypothesis
        (canonicalTarget source).2.1
        (canonicalTarget source).2.2

end NonClosingNext


theorem deployPosition_locatedStep
    (P : CircularPresentation)
    {node : LocalNode
      P.Explicit P.Implicit P.Compatible P.Difference P.Provenance}
    {remaining : PerimeterSpine P.Compatible node}
    (data : FreeConstitution P (.within remaining))
    (difference : BoundaryDifference P data)
    (position : NonClosingPosition remaining) :
    (deployPositionToOccurrence P remaining data difference position).locatedStep =
      positionLocatedStep P data difference position := by
  induction position with
  | @here sourceNode nextNode compatible tail =>
      exact History.locatedStep_embedLeft
        (.last : History.Occurrence
          (.extend .root (generatedStepOfFreeK
            (positiveAtRemaining P (.advance compatible tail)
              data difference))))
        (deployRemaining P tail
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail)
              data difference)).2.1
          (canonicalTarget
            (positiveAtRemaining P (.advance compatible tail)
              data difference)).2.2).2
  | @later sourceNode nextNode compatible tail position inductionHypothesis =>
      exact (History.locatedStep_embedRight
        (.extend .root (generatedStepOfFreeK
          (positiveAtRemaining P (.advance compatible tail)
            data difference)))
        (deployPositionToOccurrence P tail _ _ position)).trans
          (inductionHypothesis _ _)

def perimeterPositionSource
    (P : CircularPresentation)
    (position : NonClosingPosition P.perimeter) : PositiveConstitution P :=
  positionSourceState P FreeConstitution.root
    BoundaryDifference.initial position

def perimeterPositionTarget
    (P : CircularPresentation)
    (position : NonClosingPosition P.perimeter) : PositiveConstitution P :=
  positionTargetState P FreeConstitution.root
    BoundaryDifference.initial position

namespace NonClosingPrecedes

theorem sourceCursorFuture
    {P : CircularPresentation}
    {first second : NonClosingPosition P.perimeter}
    (precedes : NonClosingPrecedes P.perimeter first second) :
    Nonempty (CursorFuture P
      (perimeterPositionSource P first).1
      (perimeterPositionSource P second).1) :=
  sourceCursorFutureAt precedes
    FreeConstitution.root BoundaryDifference.initial

end NonClosingPrecedes

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.positiveAtRemaining
#print axioms StrongPerimetralTurning.deployRemaining
#print axioms StrongPerimetralTurning.perimeterDeployment
#print axioms StrongPerimetralTurning.perimeterEndpoint
#print axioms StrongPerimetralTurning.perimeterHistory
#print axioms StrongPerimetralTurning.deployRemaining_finalCursor
#print axioms StrongPerimetralTurning.perimeterEndpoint_cursor_boundary
#print axioms StrongPerimetralTurning.generate_after_perimeter
#print axioms StrongPerimetralTurning.generate_after_perimeter_is_beyond
#print axioms StrongPerimetralTurning.oneStepAfterPerimeter
#print axioms StrongPerimetralTurning.oneStepAfterPerimeterStrict
#print axioms StrongPerimetralTurning.oneStepAfterPerimeter_ne
#print axioms StrongPerimetralTurning.perimetralBoundaryGenerator
#print axioms StrongPerimetralTurning.GeneratedOnlyPath
#print axioms StrongPerimetralTurning.prependGeneratedOnly
#print axioms StrongPerimetralTurning.deployRemaining_generatedOnly
#print axioms StrongPerimetralTurning.GeneratedOnlyByFreeConstruction
#print axioms StrongPerimetralTurning.perimeterDeployment_generatedOnly
#print axioms StrongPerimetralTurning.FreePartialPath
#print axioms StrongPerimetralTurning.FreePartialPath.rootedAt
#print axioms StrongPerimetralTurning.FreePartialPath.completedRooted
#print axioms StrongPerimetralTurning.FreePartialPath.completion
#print axioms StrongPerimetralTurning.FreePartialPath.finish
#print axioms StrongPerimetralTurning.FreePartialRealization
#print axioms StrongPerimetralTurning.prefixFromCompletedRooted
#print axioms StrongPerimetralTurning.partial_is_prefix_of_perimeter
#print axioms StrongPerimetralTurning.transportFreePartialRealization
#print axioms StrongPerimetralTurning.perimeterPartialPath
#print axioms StrongPerimetralTurning.perimeterIsFreePartial
#print axioms StrongPerimetralTurning.deployPositionToOccurrence
#print axioms StrongPerimetralTurning.decodeDeploymentOccurrence
#print axioms StrongPerimetralTurning.deployOccurrenceToPosition
#print axioms StrongPerimetralTurning.deployOccurrence_position_roundTrip
#print axioms StrongPerimetralTurning.deployPositionToOccurrence_injective
#print axioms StrongPerimetralTurning.deployPosition_occurrence_roundTrip
#print axioms StrongPerimetralTurning.requirementToOccurrence
#print axioms StrongPerimetralTurning.occurrenceToRequirement
#print axioms StrongPerimetralTurning.occurrenceToRequirement_toOccurrence
#print axioms StrongPerimetralTurning.requirementToOccurrence_toRequirement
#print axioms StrongPerimetralTurning.requirementToOccurrence_injective
#print axioms StrongPerimetralTurning.positionSourceStateAux
#print axioms StrongPerimetralTurning.positionSourceState
#print axioms StrongPerimetralTurning.positionTargetState
#print axioms StrongPerimetralTurning.positionSourceCursorReach
#print axioms StrongPerimetralTurning.positionLocatedStep
#print axioms StrongPerimetralTurning.NonClosingNext.target_eq_source
#print axioms StrongPerimetralTurning.deployPosition_locatedStep
#print axioms StrongPerimetralTurning.perimeterPositionSource
#print axioms StrongPerimetralTurning.perimeterPositionTarget
#print axioms StrongPerimetralTurning.NonClosingPrecedes.sourceCursorFuture
/- AXIOM_AUDIT_END -/
