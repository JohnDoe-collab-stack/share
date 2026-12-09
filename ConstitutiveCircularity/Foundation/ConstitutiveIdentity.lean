import ConstitutiveCircularity.Foundation.History

/- The passage and realization families intentionally keep independent
   universes. -/
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe
  uState uPassage uSourcePassage uTargetPassage
  uDetermination uRealization uStep

/-! ## Directed constitutive identity -/

/--
A proof-relevant directed identity system.  Its passages are produced data;
no symmetry, quotient, or universal equality eliminator is received.
-/
structure ConstitutiveIdentitySystem
    (State : Type uState)
    (Passage : State → State → Type uPassage) where
  identity : (state : State) → Passage state state
  compose : {left middle right : State} →
    Passage left middle → Passage middle right → Passage left right
  identity_compose : {left right : State} →
    (passage : Passage left right) →
    compose (identity left) passage = passage
  compose_identity : {left right : State} →
    (passage : Passage left right) →
    compose passage (identity right) = passage
  compose_associative :
    {firstState secondState thirdState fourthState : State} →
    (first : Passage firstState secondState) →
    (second : Passage secondState thirdState) →
    (third : Passage thirdState fourthState) →
    compose (compose first second) third =
      compose first (compose second third)

/--
An action of produced passages on one explicitly indexed family of
determinations.  Restricting the action to `At` prevents it from becoming an
unrestricted eliminator for equality.
-/
structure ConstitutiveIdentityAction
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    (system : ConstitutiveIdentitySystem State Passage)
    (Determination : Type uDetermination)
    (At : State → Determination → Type uRealization) where
  carry : {source target : State} →
    Passage source target →
    {determination : Determination} →
    At source determination → At target determination
  carry_identity : (state : State) →
    {determination : Determination} →
    (realized : At state determination) →
    carry (system.identity state) realized = realized
  carry_compose : {source middle target : State} →
    (first : Passage source middle) →
    (second : Passage middle target) →
    {determination : Determination} →
    (realized : At source determination) →
    carry (system.compose first second) realized =
      carry second (carry first realized)

/-! ## Positively realized constitutive persistence -/

/--
The proof-relevant realization that one produced passage carries the source
realization of a determination to the supplied target realization.  The same
`determination` indexes both layers; no equality of `source` and `target` is
received or produced.
-/
structure ConstitutivePersistence
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    {system : ConstitutiveIdentitySystem State Passage}
    {Determination : Type uDetermination}
    {At : State → Determination → Type uRealization}
    (action : ConstitutiveIdentityAction system Determination At)
    {source target : State}
    {determination : Determination}
    (sourceRealization : At source determination)
    (targetRealization : At target determination) where
  passage : Passage source target
  targetExact :
    action.carry passage sourceRealization = targetRealization

namespace ConstitutivePersistence

/-- The target realization is positively computed by the supplied passage. -/
def ofCarry
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    {system : ConstitutiveIdentitySystem State Passage}
    {Determination : Type uDetermination}
    {At : State → Determination → Type uRealization}
    (action : ConstitutiveIdentityAction system Determination At)
    {source target : State}
    {determination : Determination}
    (passage : Passage source target)
    (sourceRealization : At source determination) :
    ConstitutivePersistence action sourceRealization
      (action.carry passage sourceRealization) :=
  { passage := passage
    targetExact := rfl }

/-- Persistence along the constituted identity passage. -/
def identity
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    {system : ConstitutiveIdentitySystem State Passage}
    {Determination : Type uDetermination}
    {At : State → Determination → Type uRealization}
    (action : ConstitutiveIdentityAction system Determination At)
    (state : State)
    {determination : Determination}
    (realized : At state determination) :
    ConstitutivePersistence action realized realized :=
  { passage := system.identity state
    targetExact := action.carry_identity state realized }

/--
Compose two realized persistences by feeding the first produced realization
to the second passage.  No intermediate realization is selected afresh.
-/
def compose
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    {system : ConstitutiveIdentitySystem State Passage}
    {Determination : Type uDetermination}
    {At : State → Determination → Type uRealization}
    {action : ConstitutiveIdentityAction system Determination At}
    {source middle target : State}
    {determination : Determination}
    {sourceRealization : At source determination}
    {middleRealization : At middle determination}
    {targetRealization : At target determination}
    (first :
      ConstitutivePersistence action sourceRealization middleRealization)
    (second :
      ConstitutivePersistence action middleRealization targetRealization) :
    ConstitutivePersistence action sourceRealization targetRealization :=
  { passage := system.compose first.passage second.passage
    targetExact := by
      calc
        action.carry
              (system.compose first.passage second.passage)
              sourceRealization =
            action.carry second.passage
              (action.carry first.passage sourceRealization) :=
          action.carry_compose
            first.passage second.passage sourceRealization
        _ = action.carry second.passage middleRealization := by
          rw [first.targetExact]
        _ = targetRealization := second.targetExact }

/-- Forget the productive passage and retain only the two realizations. -/
def realizations
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    {system : ConstitutiveIdentitySystem State Passage}
    {Determination : Type uDetermination}
    {At : State → Determination → Type uRealization}
    {action : ConstitutiveIdentityAction system Determination At}
    {source target : State}
    {determination : Determination}
    {sourceRealization : At source determination}
    {targetRealization : At target determination}
    (_persistence :
      ConstitutivePersistence action sourceRealization targetRealization) :
    At source determination × At target determination :=
  ⟨sourceRealization, targetRealization⟩

/-- Consume a realized persistence at a boundary rejecting its exact action. -/
def rejectOfMismatch
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    {system : ConstitutiveIdentitySystem State Passage}
    {Determination : Type uDetermination}
    {At : State → Determination → Type uRealization}
    {action : ConstitutiveIdentityAction system Determination At}
    {source target : State}
    {determination : Determination}
    {sourceRealization : At source determination}
    {targetRealization : At target determination}
    (mismatch :
      (passage : Passage source target) →
      action.carry passage sourceRealization = targetRealization → Empty)
    (persistence :
      ConstitutivePersistence action sourceRealization targetRealization) :
    Empty :=
  mismatch persistence.passage persistence.targetExact

/-- Consume the passage stored by a persistence at a passage-free boundary. -/
def rejectOfNoPassage
    {State : Type uState}
    {Passage : State → State → Type uPassage}
    {system : ConstitutiveIdentitySystem State Passage}
    {Determination : Type uDetermination}
    {At : State → Determination → Type uRealization}
    {action : ConstitutiveIdentityAction system Determination At}
    {source target : State}
    {determination : Determination}
    {sourceRealization : At source determination}
    {targetRealization : At target determination}
    (noPassage : Passage source target → Empty)
    (persistence :
      ConstitutivePersistence action sourceRealization targetRealization) :
    Empty :=
  noPassage persistence.passage

end ConstitutivePersistence

/-- A passage interpretation that fixes the already constituted states. -/
structure ConstitutiveIdentityMorphism
    {State : Type uState}
    {SourcePassage : State → State → Type uSourcePassage}
    {TargetPassage : State → State → Type uTargetPassage}
    (source : ConstitutiveIdentitySystem State SourcePassage)
    (target : ConstitutiveIdentitySystem State TargetPassage) where
  map : {left right : State} →
    SourcePassage left right → TargetPassage left right
  map_identity : (state : State) →
    map (source.identity state) = target.identity state
  map_compose : {left middle right : State} →
    (first : SourcePassage left middle) →
    (second : SourcePassage middle right) →
    map (source.compose first second) =
      target.compose (map first) (map second)

namespace History

/-- Histories form the directed identity system freely generated by `Step`. -/
def constitutiveIdentitySystem
    {State : Type uState}
    (Step : State → State → Type uStep) :
    ConstitutiveIdentitySystem State (History Step) :=
  { identity := fun _ => .root
    compose := History.append
    identity_compose := History.root_append
    compose_identity := History.append_root
    compose_associative := History.append_associative }

/-- The history containing exactly one supplied generator. -/
def single
    {State : Type uState}
    {Step : State → State → Type uStep}
    {left right : State}
    (step : Step left right) : History Step left right :=
  .extend .root step

/-- Recursively consume a history in a target identity system. -/
def fold
    {State : Type uState}
    {Step : State → State → Type uStep}
    {TargetPassage : State → State → Type uTargetPassage}
    (target : ConstitutiveIdentitySystem State TargetPassage)
    (onStep : {left right : State} →
      Step left right → TargetPassage left right)
    {left right : State}
    (history : History Step left right) : TargetPassage left right :=
  match history with
  | .root => target.identity _
  | .extend prior step =>
      target.compose (fold target onStep prior) (onStep step)

@[simp] theorem fold_root
    {State : Type uState}
    {Step : State → State → Type uStep}
    {TargetPassage : State → State → Type uTargetPassage}
    (target : ConstitutiveIdentitySystem State TargetPassage)
    (onStep : {left right : State} →
      Step left right → TargetPassage left right)
    (state : State) :
    fold target onStep (.root : History Step state state) =
      target.identity state :=
  rfl

@[simp] theorem fold_extend
    {State : Type uState}
    {Step : State → State → Type uStep}
    {TargetPassage : State → State → Type uTargetPassage}
    (target : ConstitutiveIdentitySystem State TargetPassage)
    (onStep : {left right : State} →
      Step left right → TargetPassage left right)
    {left middle right : State}
    (prior : History Step left middle)
    (step : Step middle right) :
    fold target onStep (.extend prior step) =
      target.compose (fold target onStep prior) (onStep step) :=
  rfl

theorem fold_append
    {State : Type uState}
    {Step : State → State → Type uStep}
    {TargetPassage : State → State → Type uTargetPassage}
    (target : ConstitutiveIdentitySystem State TargetPassage)
    (onStep : {left right : State} →
      Step left right → TargetPassage left right)
    {left middle right : State}
    (first : History Step left middle)
    (second : History Step middle right) :
    fold target onStep (History.append first second) =
      target.compose (fold target onStep first) (fold target onStep second) := by
  induction second with
  | root =>
      exact (target.compose_identity (fold target onStep first)).symm
  | extend prior step inductionHypothesis =>
      change
        target.compose
            (fold target onStep (History.append first prior))
            (onStep step) =
          target.compose
            (fold target onStep first)
            (target.compose (fold target onStep prior) (onStep step))
      rw [inductionHypothesis]
      exact
        target.compose_associative
          (fold target onStep first)
          (fold target onStep prior)
          (onStep step)

/-- The canonical extension of a generator interpretation to all histories. -/
def foldMorphism
    {State : Type uState}
    {Step : State → State → Type uStep}
    {TargetPassage : State → State → Type uTargetPassage}
    (target : ConstitutiveIdentitySystem State TargetPassage)
    (onStep : {left right : State} →
      Step left right → TargetPassage left right) :
    ConstitutiveIdentityMorphism
      (constitutiveIdentitySystem Step) target :=
  { map := fold target onStep
    map_identity := fun _ => rfl
    map_compose := fold_append target onStep }

@[simp] theorem foldMorphism_single
    {State : Type uState}
    {Step : State → State → Type uStep}
    {TargetPassage : State → State → Type uTargetPassage}
    (target : ConstitutiveIdentitySystem State TargetPassage)
    (onStep : {left right : State} →
      Step left right → TargetPassage left right)
    {left right : State}
    (step : Step left right) :
    (foldMorphism target onStep).map (single step) = onStep step :=
  target.identity_compose (onStep step)

/--
Pointwise uniqueness of the history interpretation.  No equality of functions
or proof-relevant structures is used.
-/
theorem fold_uniqueAt
    {State : Type uState}
    {Step : State → State → Type uStep}
    {TargetPassage : State → State → Type uTargetPassage}
    (target : ConstitutiveIdentitySystem State TargetPassage)
    (onStep : {left right : State} →
      Step left right → TargetPassage left right)
    (candidate :
      ConstitutiveIdentityMorphism
        (constitutiveIdentitySystem Step) target)
    (onStepExact : {left right : State} →
      (step : Step left right) →
      candidate.map (single step) = onStep step)
    {left right : State}
    (history : History Step left right) :
    candidate.map history = (foldMorphism target onStep).map history := by
  induction history with
  | root =>
      exact candidate.map_identity _
  | extend prior step inductionHypothesis =>
      calc
        candidate.map (.extend prior step) =
            target.compose
              (candidate.map prior)
              (candidate.map (single step)) :=
          candidate.map_compose prior (single step)
        _ = target.compose
              ((foldMorphism target onStep).map prior)
              (onStep step) := by
          rw [inductionHypothesis, onStepExact step]
        _ = (foldMorphism target onStep).map (.extend prior step) := rfl

end History

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.ConstitutiveIdentitySystem
#print axioms StrongPerimetralTurning.ConstitutiveIdentityAction
#print axioms StrongPerimetralTurning.ConstitutivePersistence
#print axioms StrongPerimetralTurning.ConstitutivePersistence.ofCarry
#print axioms StrongPerimetralTurning.ConstitutivePersistence.identity
#print axioms StrongPerimetralTurning.ConstitutivePersistence.compose
#print axioms StrongPerimetralTurning.ConstitutivePersistence.realizations
#print axioms StrongPerimetralTurning.ConstitutivePersistence.rejectOfMismatch
#print axioms StrongPerimetralTurning.ConstitutivePersistence.rejectOfNoPassage
#print axioms StrongPerimetralTurning.ConstitutiveIdentityMorphism
#print axioms StrongPerimetralTurning.History.constitutiveIdentitySystem
#print axioms StrongPerimetralTurning.History.single
#print axioms StrongPerimetralTurning.History.fold
#print axioms StrongPerimetralTurning.History.fold_root
#print axioms StrongPerimetralTurning.History.fold_extend
#print axioms StrongPerimetralTurning.History.fold_append
#print axioms StrongPerimetralTurning.History.foldMorphism
#print axioms StrongPerimetralTurning.History.foldMorphism_single
#print axioms StrongPerimetralTurning.History.fold_uniqueAt
/- AXIOM_AUDIT_END -/
