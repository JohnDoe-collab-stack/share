import ConstitutiveCircularity.Continuation.FiniteMemoryPresentation
import ConstitutiveCircularity.Latent.FiniteCarrier
import ConstitutiveCircularity.Latent.FiniteModelInputs

/-! Constructive finite worklist closure with positively carried reachability. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {dynamics : NeuralDynamics coverage ModelInput Latent}

inductive PositiveMem {alpha : Type u} (value : alpha) : List alpha → Type u where
  | head (tail : List alpha) : PositiveMem value (value :: tail)
  | tail (head : alpha) {tail : List alpha} :
      PositiveMem value tail → PositiveMem value (head :: tail)

def PositiveMem.cast
    {alpha : Type u}
    {left right : alpha}
    {values : List alpha}
    (same : left = right)
    (member : PositiveMem left values) : PositiveMem right values :=
  same ▸ member

structure PositiveMapPreimage
    {alpha beta : Type u}
    (mapValue : alpha → beta)
    (target : beta)
    (values : List alpha) : Type u where
  source : alpha
  member : PositiveMem source values
  exact : mapValue source = target

def positiveMemMapPreimage
    {alpha beta : Type u}
    (mapValue : alpha → beta)
    {target : beta} :
    {values : List alpha} →
    PositiveMem target (values.map mapValue) →
    PositiveMapPreimage mapValue target values
  | _ :: _, .head _ => ⟨_, .head _, rfl⟩
  | head :: _, .tail _ prior =>
      let previous := positiveMemMapPreimage mapValue prior
      ⟨previous.source, .tail head previous.member, previous.exact⟩

def positiveMemAppendCases
    {alpha : Type u}
    {value : alpha} :
    {left right : List alpha} →
    PositiveMem value (left ++ right) →
    Sum (PositiveMem value left) (PositiveMem value right)
  | [], _, member => .inr member
  | _ :: _, _, .head _ => .inl (.head _)
  | head :: tail, right, .tail _ prior =>
      match positiveMemAppendCases (left := tail) (right := right) prior with
      | .inl inTail => .inl (.tail head inTail)
      | .inr inRight => .inr inRight

theorem latent_list_append_assoc
    {alpha : Type u} :
    ∀ first second third : List alpha,
      (first ++ second) ++ third = first ++ (second ++ third)
  | [], _, _ => rfl
  | head :: tail, second, third =>
      congrArg (List.cons head)
        (latent_list_append_assoc tail second third)

theorem latent_list_append_nil
    {alpha : Type u} :
    ∀ values : List alpha, values ++ [] = values
  | [] => rfl
  | head :: tail =>
      congrArg (List.cons head) (latent_list_append_nil tail)

def latentContains
    (decEq : DecidableEq Latent)
    (value : Latent) : List Latent → Bool
  | [] => false
  | head :: tail =>
      match decEq value head with
      | .isTrue _ => true
      | .isFalse _ => latentContains decEq value tail

theorem latentContains_eq_true_iff_mem
    (decEq : DecidableEq Latent)
    (value : Latent) :
    ∀ values : List Latent,
      latentContains decEq value values = true ↔ value ∈ values
  | [] => ⟨fun impossible => Bool.noConfusion impossible, fun member => nomatch member⟩
  | head :: tail => by
      unfold latentContains
      cases compared : decEq value head with
      | isTrue same =>
          exact ⟨fun _ => same ▸ .head tail, fun _ => rfl⟩
      | isFalse different =>
          constructor
          · intro found
            exact .tail head
              ((latentContains_eq_true_iff_mem decEq value tail).1 found)
          · intro member
            cases member with
            | head => exact False.elim (different rfl)
            | tail _ prior =>
                exact (latentContains_eq_true_iff_mem decEq value tail).2 prior

structure ReachableEntry
    (dynamics : NeuralDynamics coverage ModelInput Latent) : Type u where
  value : Latent
  witness : ReachableLatent coverage dynamics value

def ReachableEntry.step
    (entry : ReachableEntry dynamics)
    (input : Input) : ReachableEntry dynamics :=
  { value := dynamics.predict entry.value input
    witness := entry.witness.step input }

def reachableEntryValues
    (entries : List (ReachableEntry dynamics)) : List Latent :=
  entries.map ReachableEntry.value

theorem reachableEntryValues_cons
    (head : ReachableEntry dynamics)
    (tail : List (ReachableEntry dynamics)) :
    reachableEntryValues (head :: tail) =
      head.value :: reachableEntryValues tail :=
  rfl

theorem reachableEntryValues_append :
    ∀ (left right : List (ReachableEntry dynamics)),
      reachableEntryValues (left ++ right) =
        reachableEntryValues left ++ reachableEntryValues right
  | [], _ => rfl
  | head :: tail, right =>
      congrArg (List.cons head.value)
        (reachableEntryValues_append tail right)

theorem reachableEntryValues_length :
    ∀ entries : List (ReachableEntry dynamics),
      (reachableEntryValues entries).length = entries.length
  | [] => rfl
  | _ :: tail => congrArg Nat.succ (reachableEntryValues_length tail)

def seedEntriesFrom
    (dynamics : NeuralDynamics coverage ModelInput Latent) :
    (values : List ModelInput) →
    ((input : ModelInput) → input ∈ values →
      Sigma fun covered : CoveredSource coverage =>
        ModelInputReceipt dynamics covered input) →
    List (ReachableEntry dynamics)
  | [], _ => []
  | head :: tail, sound =>
      let received := sound head (.head tail)
      let entry : ReachableEntry dynamics :=
        { value := dynamics.encode head
          witness := received.2.exact ▸ ReachableLatent.seed received.1 }
      entry :: seedEntriesFrom dynamics tail
        (fun input member => sound input (.tail head member))

theorem seedEntriesFrom_values
    (dynamics : NeuralDynamics coverage ModelInput Latent) :
    ∀ (values : List ModelInput)
      (sound : (input : ModelInput) → input ∈ values →
        Sigma fun covered : CoveredSource coverage =>
          ModelInputReceipt dynamics covered input),
      reachableEntryValues (seedEntriesFrom dynamics values sound) =
        values.map dynamics.encode
  | [], _ => rfl
  | head :: tail, sound => by
      change dynamics.encode head ::
          reachableEntryValues
            (seedEntriesFrom dynamics tail
              (fun input member => sound input (.tail head member))) =
        dynamics.encode head :: tail.map dynamics.encode
      exact congrArg (List.cons (dynamics.encode head))
        (seedEntriesFrom_values dynamics tail
          (fun input member => sound input (.tail head member)))

def freshReachableEntries
    (decEq : DecidableEq Latent)
    (seen : List Latent) :
    List (ReachableEntry dynamics) → List (ReachableEntry dynamics)
  | [] => []
  | head :: tail =>
      match latentContains decEq head.value seen with
      | true => freshReachableEntries decEq seen tail
      | false =>
          match latentContains decEq head.value
              (reachableEntryValues (freshReachableEntries decEq seen tail)) with
          | true => freshReachableEntries decEq seen tail
          | false => head :: freshReachableEntries decEq seen tail

theorem freshReachableEntries_nodup
    (decEq : DecidableEq Latent)
    (seen : List Latent) :
    ∀ raw : List (ReachableEntry dynamics),
      (reachableEntryValues (freshReachableEntries decEq seen raw)).Nodup
  | [] => .nil
  | head :: tail => by
      unfold freshReachableEntries
      cases inSeen : latentContains decEq head.value seen with
      | true => exact freshReachableEntries_nodup decEq seen tail
      | false =>
          cases inRest : latentContains decEq head.value
              (reachableEntryValues (freshReachableEntries decEq seen tail)) with
          | true => exact freshReachableEntries_nodup decEq seen tail
          | false =>
              exact .cons
                (fun value member same => by
                  have found : head.value ∈
                      reachableEntryValues
                        (freshReachableEntries decEq seen tail) :=
                    same.symm ▸ member
                  have trueFound :=
                    (latentContains_eq_true_iff_mem decEq head.value _).2 found
                  rw [inRest] at trueFound
                  exact Bool.noConfusion trueFound)
                (freshReachableEntries_nodup decEq seen tail)

theorem freshReachableEntries_member_absent
    (decEq : DecidableEq Latent)
    (seen : List Latent) :
    ∀ (raw : List (ReachableEntry dynamics)) {value : Latent},
      value ∈ reachableEntryValues (freshReachableEntries decEq seen raw) →
      value ∉ seen
  | [], _, member => nomatch member
  | head :: tail, value, member => by
      cases inSeen : latentContains decEq head.value seen with
      | true =>
          rw [freshReachableEntries, inSeen] at member
          exact freshReachableEntries_member_absent decEq seen tail member
      | false =>
          cases inRest : latentContains decEq head.value
              (reachableEntryValues (freshReachableEntries decEq seen tail)) with
          | true =>
              rw [freshReachableEntries, inSeen, inRest] at member
              exact freshReachableEntries_member_absent decEq seen tail member
          | false =>
              rw [freshReachableEntries, inSeen, inRest] at member
              cases member with
              | head =>
                  intro present
                  have trueFound :=
                    (latentContains_eq_true_iff_mem decEq head.value seen).2 present
                  rw [inSeen] at trueFound
                  exact Bool.noConfusion trueFound
              | tail _ prior =>
                  exact freshReachableEntries_member_absent decEq seen tail prior

theorem freshReachableEntries_complete
    (decEq : DecidableEq Latent)
    (seen : List Latent) :
    ∀ (raw : List (ReachableEntry dynamics)) {value : Latent},
      value ∈ reachableEntryValues raw →
      value ∉ seen →
      value ∈ reachableEntryValues (freshReachableEntries decEq seen raw)
  | [], _, member, _ => nomatch member
  | head :: tail, value, member, absent => by
      unfold freshReachableEntries
      cases inSeen : latentContains decEq head.value seen with
      | true =>
          cases member with
          | head =>
              exact False.elim
                (absent ((latentContains_eq_true_iff_mem decEq head.value seen).1
                  inSeen))
          | tail _ prior =>
              exact freshReachableEntries_complete decEq seen tail prior absent
      | false =>
          cases inRest : latentContains decEq head.value
              (reachableEntryValues (freshReachableEntries decEq seen tail)) with
          | true =>
              cases member with
              | head =>
                  exact (latentContains_eq_true_iff_mem decEq head.value _).1 inRest
              | tail _ prior =>
                  exact freshReachableEntries_complete decEq seen tail prior absent
          | false =>
              cases member with
              | head => exact .head _
              | tail _ prior =>
                  exact .tail head.value
                    (freshReachableEntries_complete decEq seen tail prior absent)

theorem latent_list_nodup_append_left
    {left right : List Latent}
    (nodup : (left ++ right).Nodup) : left.Nodup := by
  induction left with
  | nil => exact .nil
  | cons head tail inductionHypothesis =>
      cases nodup with
      | cons headFresh restNodup =>
          exact .cons
            (fun value member same =>
              headFresh value
                (ConstitutiveSearch.Constructive.list_mem_append_left member)
                same)
            (inductionHypothesis restNodup)

theorem latent_list_nodup_append_right
    {left right : List Latent}
    (nodup : (left ++ right).Nodup) : right.Nodup := by
  induction left with
  | nil => exact nodup
  | cons _ tail inductionHypothesis =>
      cases nodup with
      | cons _ restNodup => exact inductionHypothesis restNodup

theorem latent_list_nodup_append_disjoint
    {left right : List Latent}
    (nodup : (left ++ right).Nodup)
    {leftValue rightValue : Latent}
    (leftMember : leftValue ∈ left)
    (rightMember : rightValue ∈ right) :
    leftValue ≠ rightValue := by
  induction left generalizing leftValue with
  | nil => exact nomatch leftMember
  | cons head tail inductionHypothesis =>
      cases nodup with
      | cons headFresh restNodup =>
          cases leftMember with
          | head =>
              intro same
              exact headFresh rightValue
                (ConstitutiveSearch.Constructive.list_mem_append_right tail rightMember)
                same
          | tail _ prior =>
              exact inductionHypothesis
                (leftValue := leftValue) restNodup prior

theorem latent_list_move_head_nodup
    {priorValues tail : List Latent}
    {head : Latent}
    (nodup : (priorValues ++ head :: tail).Nodup) :
    ((head :: priorValues) ++ tail).Nodup := by
  have priorNodup : priorValues.Nodup := latent_list_nodup_append_left nodup
  have headTailNodup : (head :: tail).Nodup :=
    latent_list_nodup_append_right nodup
  cases headTailNodup with
  | cons headFresh tailNodup =>
      have priorTailNodup : (priorValues ++ tail).Nodup :=
        ConstitutiveSearch.Constructive.list_nodup_append
          priorNodup tailNodup
          (fun leftValue leftMember rightValue rightMember =>
            latent_list_nodup_append_disjoint nodup leftMember
              (.tail head rightMember))
      change (head :: (priorValues ++ tail)).Nodup
      exact .cons
        (fun value member same =>
          match ConstitutiveSearch.Constructive.list_mem_append_cases member with
          | .inl inPrior =>
              (latent_list_nodup_append_disjoint nodup inPrior (.head tail))
                same.symm
          | .inr inTail => headFresh value inTail same)
        priorTailNodup

theorem latent_list_move_head_forward
    {priorValues tail : List Latent}
    {head value : Latent}
    (member : value ∈ priorValues ++ head :: tail) :
    value ∈ (head :: priorValues) ++ tail := by
  cases ConstitutiveSearch.Constructive.list_mem_append_cases member with
  | inl inPrior =>
      exact .tail head
        (ConstitutiveSearch.Constructive.list_mem_append_left inPrior)
  | inr inPending =>
      cases inPending with
      | head => exact .head _
      | tail _ inTail =>
          exact .tail head
            (ConstitutiveSearch.Constructive.list_mem_append_right priorValues inTail)

theorem latent_list_move_head_backward
    {priorValues tail : List Latent}
    {head value : Latent}
    (member : value ∈ (head :: priorValues) ++ tail) :
    value ∈ priorValues ++ head :: tail := by
  change value ∈ head :: (priorValues ++ tail) at member
  cases member with
  | head =>
      exact ConstitutiveSearch.Constructive.list_mem_append_right priorValues (.head tail)
  | tail _ rest =>
      cases ConstitutiveSearch.Constructive.list_mem_append_cases rest with
      | inl inPrior =>
          exact ConstitutiveSearch.Constructive.list_mem_append_left inPrior
      | inr inTail =>
          exact ConstitutiveSearch.Constructive.list_mem_append_right priorValues
            (.tail head inTail)

structure PredictionReceipt
    (dynamics : NeuralDynamics coverage ModelInput Latent)
    (actions : List Input)
    (latent : Latent) (input : Input) : Type u where
  reachable : ReachableLatent coverage dynamics latent
  enumerated : PositiveMem input actions
  output : Latent
  output_exact : output = dynamics.predict latent input

def PredictionReceipt.execute
    (dynamics : NeuralDynamics coverage ModelInput Latent)
    (actions : List Input)
    (latent : Latent) (input : Input)
    (reachable : ReachableLatent coverage dynamics latent)
    (enumerated : PositiveMem input actions) :
    PredictionReceipt dynamics actions latent input :=
  { reachable := reachable
    enumerated := enumerated
    output := dynamics.predict latent input
    output_exact := rfl }

structure WorklistState
    (dynamics : NeuralDynamics coverage ModelInput Latent) : Type u where
  processed : List (ReachableEntry dynamics)
  pending : List (ReachableEntry dynamics)
  combined_nodup :
    (reachableEntryValues processed ++ reachableEntryValues pending).Nodup
  processed_closed : (entry : ReachableEntry dynamics) → entry ∈ processed →
    (input : Input) →
      dynamics.predict entry.value input ∈
        reachableEntryValues processed ++ reachableEntryValues pending

def WorklistState.seen
    (state : WorklistState dynamics) : List Latent :=
  reachableEntryValues state.processed ++ reachableEntryValues state.pending

theorem WorklistState.seen_nodup
    (state : WorklistState dynamics) : state.seen.Nodup :=
  state.combined_nodup

theorem WorklistState.processed_values_nodup
    (state : WorklistState dynamics) :
    (reachableEntryValues state.processed).Nodup :=
  latent_list_nodup_append_left state.combined_nodup

def WorklistState.positiveSound
    (state : WorklistState dynamics)
    (latent : Latent)
    (member : PositiveMem latent state.seen) :
    ReachableLatent coverage dynamics latent := by
  cases positiveMemAppendCases member with
  | inl inProcessed =>
      let previous := positiveMemMapPreimage ReachableEntry.value inProcessed
      exact previous.exact ▸ previous.source.witness
  | inr inPending =>
      let previous := positiveMemMapPreimage ReachableEntry.value inPending
      exact previous.exact ▸ previous.source.witness

def WorklistState.initial
    (code : FiniteLatentCode Latent)
    (inputs : FiniteModelInputs dynamics) : WorklistState dynamics := by
  let rawSeeds := seedEntriesFrom dynamics inputs.values inputs.sound
  let seeds := freshReachableEntries code.decEq [] rawSeeds
  exact
    { processed := []
      pending := seeds
      combined_nodup := freshReachableEntries_nodup code.decEq [] rawSeeds
      processed_closed := by
        intro _ member
        exact nomatch member }

theorem WorklistState.initial_seed_complete
    (code : FiniteLatentCode Latent)
    (inputs : FiniteModelInputs dynamics)
    (covered : CoveredSource coverage) :
    dynamics.encode (dynamics.modelInput covered.1) ∈
      (WorklistState.initial code inputs).seen := by
  let rawSeeds := seedEntriesFrom dynamics inputs.values inputs.sound
  have rawMember : dynamics.encode (dynamics.modelInput covered.1) ∈
      reachableEntryValues rawSeeds := by
    rw [seedEntriesFrom_values dynamics inputs.values inputs.sound]
    exact ConstitutiveSearch.Constructive.list_mem_map dynamics.encode
      (inputs.complete covered)
  have freshMember : dynamics.encode (dynamics.modelInput covered.1) ∈
      reachableEntryValues (freshReachableEntries code.decEq [] rawSeeds) :=
    freshReachableEntries_complete code.decEq [] rawSeeds rawMember
      (fun impossible => nomatch impossible)
  exact freshMember

def WorklistState.advance
    (code : FiniteLatentCode Latent)
    (actions : FiniteMemoryPresentation Input)
    (state : WorklistState dynamics)
    (selected : ReachableEntry dynamics)
    (remaining : List (ReachableEntry dynamics))
    (pendingExact : state.pending = selected :: remaining) :
    WorklistState dynamics := by
  letI : DecidableEq Latent := code.decEq
  let rawOutputs := actions.values.map selected.step
  let fresh := freshReachableEntries code.decEq state.seen rawOutputs
  have oldNodup :
      (reachableEntryValues state.processed ++
        selected.value :: reachableEntryValues remaining).Nodup := by
    rw [← reachableEntryValues_cons selected remaining, ← pendingExact]
    exact state.combined_nodup
  have baseNodup :
      ((selected.value :: reachableEntryValues state.processed) ++
        reachableEntryValues remaining).Nodup :=
    latent_list_move_head_nodup oldNodup
  have oldToBase : (latent : Latent) →
      latent ∈ state.seen →
      latent ∈ (selected.value :: reachableEntryValues state.processed) ++
        reachableEntryValues remaining := by
    intro latent member
    apply latent_list_move_head_forward
    unfold WorklistState.seen at member
    rw [pendingExact, reachableEntryValues_cons] at member
    exact member
  have baseToOld : (latent : Latent) →
      latent ∈ (selected.value :: reachableEntryValues state.processed) ++
        reachableEntryValues remaining →
      latent ∈ state.seen := by
    intro latent member
    unfold WorklistState.seen
    rw [pendingExact, reachableEntryValues_cons]
    exact latent_list_move_head_backward member
  exact
    { processed := selected :: state.processed
      pending := remaining ++ fresh
      combined_nodup := by
        rw [reachableEntryValues_cons, reachableEntryValues_append]
        rw [← latent_list_append_assoc
          (selected.value :: reachableEntryValues state.processed)
          (reachableEntryValues remaining)
          (reachableEntryValues fresh)]
        apply ConstitutiveSearch.Constructive.list_nodup_append
          baseNodup (freshReachableEntries_nodup code.decEq state.seen rawOutputs)
        intro base baseMember new newMember same
        exact (freshReachableEntries_member_absent code.decEq state.seen
          rawOutputs newMember) (same ▸ baseToOld base baseMember)
      processed_closed := by
        intro entry member input
        rw [reachableEntryValues_cons, reachableEntryValues_append]
        rw [← latent_list_append_assoc
          (selected.value :: reachableEntryValues state.processed)
          (reachableEntryValues remaining)
          (reachableEntryValues fresh)]
        cases member with
        | head =>
            have inputMember : input ∈ actions.values := actions.complete input
            have rawEntryMember : selected.step input ∈ rawOutputs :=
              ConstitutiveSearch.Constructive.list_mem_map selected.step inputMember
            have rawValueMember : dynamics.predict selected.value input ∈
                reachableEntryValues rawOutputs :=
              ConstitutiveSearch.Constructive.list_mem_map ReachableEntry.value
                rawEntryMember
            cases known : latentContains code.decEq
                (dynamics.predict selected.value input) state.seen with
            | true =>
                exact ConstitutiveSearch.Constructive.list_mem_append_left
                  (oldToBase _
                    ((latentContains_eq_true_iff_mem code.decEq _ _).1 known))
            | false =>
                have absent : dynamics.predict selected.value input ∉ state.seen := by
                  intro present
                  have found :=
                    (latentContains_eq_true_iff_mem code.decEq _ _).2 present
                  rw [known] at found
                  exact Bool.noConfusion found
                exact ConstitutiveSearch.Constructive.list_mem_append_right _
                  (freshReachableEntries_complete code.decEq state.seen rawOutputs
                    rawValueMember absent)
        | tail _ prior =>
            exact ConstitutiveSearch.Constructive.list_mem_append_left
              (oldToBase _ (state.processed_closed entry prior input)) }

theorem WorklistState.advance_seen_monotone
    (code : FiniteLatentCode Latent)
    (actions : FiniteMemoryPresentation Input)
    (state : WorklistState dynamics)
    (selected : ReachableEntry dynamics)
    (remaining : List (ReachableEntry dynamics))
    (pendingExact : state.pending = selected :: remaining)
    {latent : Latent}
    (member : latent ∈ state.seen) :
    latent ∈ (state.advance code actions selected remaining pendingExact).seen := by
  unfold WorklistState.advance WorklistState.seen
  rw [reachableEntryValues_cons, reachableEntryValues_append]
  rw [← latent_list_append_assoc
    (selected.value :: reachableEntryValues state.processed)
    (reachableEntryValues remaining)]
  apply ConstitutiveSearch.Constructive.list_mem_append_left
  apply latent_list_move_head_forward
  unfold WorklistState.seen at member
  rw [pendingExact, reachableEntryValues_cons] at member
  exact member

inductive WorklistTrace
    (code : FiniteLatentCode Latent)
    (actions : FiniteMemoryPresentation Input) :
    WorklistState dynamics → WorklistState dynamics → Type u where
  | done (state : WorklistState dynamics) : WorklistTrace code actions state state
  | next
      (state : WorklistState dynamics)
      (selected : ReachableEntry dynamics)
      (remaining : List (ReachableEntry dynamics))
      (pendingExact : state.pending = selected :: remaining)
      {final : WorklistState dynamics}
      (rest : WorklistTrace code actions
        (state.advance code actions selected remaining pendingExact) final) :
      WorklistTrace code actions state final

theorem WorklistTrace.seen_monotone
    {code : FiniteLatentCode Latent}
    {actions : FiniteMemoryPresentation Input}
    {first last : WorklistState dynamics}
    (trace : WorklistTrace code actions first last)
    {latent : Latent}
    (member : latent ∈ first.seen) :
    latent ∈ last.seen := by
  induction trace with
  | done => exact member
  | next state selected remaining pendingExact rest inductionHypothesis =>
      exact inductionHypothesis
        (WorklistState.advance_seen_monotone code actions _ selected remaining
          pendingExact member)

structure WorklistCompletion
    (code : FiniteLatentCode Latent)
    (actions : FiniteMemoryPresentation Input)
    (initial : WorklistState dynamics) : Type u where
  final : WorklistState dynamics
  exploration : WorklistTrace code actions initial final
  final_pending_empty : final.pending = []

def completeWorklist
    (code : FiniteLatentCode Latent)
    (actions : FiniteMemoryPresentation Input) :
    (state : WorklistState dynamics) →
    (fuel : Nat) →
    code.capacity < state.processed.length + fuel →
    WorklistCompletion code actions state
  | state, 0, enough => by
      have valuesBound :
          (reachableEntryValues state.processed).length ≤ code.capacity :=
        code.list_length_le_capacity state.processed_values_nodup
      have lengthBound : state.processed.length ≤ code.capacity := by
        rw [reachableEntryValues_length] at valuesBound
        exact valuesBound
      have impossible : code.capacity < state.processed.length := enough
      exact False.elim (Nat.not_lt_of_ge lengthBound impossible)
  | state, Nat.succ fuel, enough =>
      match pendingExact : state.pending with
      | [] =>
          { final := state
            exploration := .done state
            final_pending_empty := pendingExact }
      | selected :: remaining =>
          let next := state.advance code actions selected remaining pendingExact
          have nextEnough :
              code.capacity < next.processed.length + fuel := by
            change code.capacity < Nat.succ state.processed.length + fuel
            rw [ConstitutiveSearch.Constructive.nat_succ_add]
            exact enough
          let completed := completeWorklist code actions next fuel nextEnough
          { final := completed.final
            exploration := .next state selected remaining pendingExact completed.exploration
            final_pending_empty := completed.final_pending_empty }

structure FiniteClosure
    (dynamics : NeuralDynamics coverage ModelInput Latent) : Type u where
  code : FiniteLatentCode Latent
  actions : FiniteMemoryPresentation Input
  modelInputs : FiniteModelInputs dynamics
  final : WorklistState dynamics
  exploration : WorklistTrace code actions
    (WorklistState.initial code modelInputs) final
  final_pending_empty : final.pending = []

def FiniteClosure.construct
    (code : FiniteLatentCode Latent)
    (actions : FiniteMemoryPresentation Input)
    (modelInputs : FiniteModelInputs dynamics) :
    FiniteClosure dynamics := by
  let initial := WorklistState.initial code modelInputs
  have enough : code.capacity < initial.processed.length + (code.capacity + 1) := by
    have initialEmpty : initial.processed = [] := rfl
    rw [initialEmpty]
    rw [List.length_nil, Nat.zero_add]
    exact Nat.lt_succ_self code.capacity
  let completed := completeWorklist code actions initial
    (code.capacity + 1) enough
  exact
    { code := code
      actions := actions
      modelInputs := modelInputs
      final := completed.final
      exploration := completed.exploration
      final_pending_empty := completed.final_pending_empty }

def FiniteClosure.allReachableLatents
    (closure : FiniteClosure dynamics) : List Latent :=
  closure.final.seen

theorem FiniteClosure.list_nodup
    (closure : FiniteClosure dynamics) :
    closure.allReachableLatents.Nodup :=
  closure.final.seen_nodup

def FiniteClosure.list_sound
    (closure : FiniteClosure dynamics)
    (latent : Latent)
    (member : PositiveMem latent closure.allReachableLatents) :
    ReachableLatent coverage dynamics latent :=
  closure.final.positiveSound latent member

theorem FiniteClosure.seed_complete
    (closure : FiniteClosure dynamics)
    (covered : CoveredSource coverage) :
    dynamics.encode (dynamics.modelInput covered.1) ∈
      closure.allReachableLatents :=
  closure.exploration.seen_monotone
    (WorklistState.initial_seed_complete closure.code closure.modelInputs covered)

theorem FiniteClosure.processed_complete
    (closure : FiniteClosure dynamics)
    (latent : Latent)
    (member : latent ∈ closure.allReachableLatents) :
    latent ∈ reachableEntryValues closure.final.processed := by
  unfold FiniteClosure.allReachableLatents WorklistState.seen at member
  rw [closure.final_pending_empty] at member
  change latent ∈ reachableEntryValues closure.final.processed ++ [] at member
  rw [latent_list_append_nil] at member
  exact member

theorem FiniteClosure.step_closed
    (closure : FiniteClosure dynamics)
    (latent : Latent)
    (member : latent ∈ closure.allReachableLatents)
    (input : Input) :
    dynamics.predict latent input ∈ closure.allReachableLatents := by
  have processedMember := closure.processed_complete latent member
  let ⟨entry, entryMember, entryExact⟩ :=
    ConstitutiveSearch.Constructive.list_mem_map_preimage
      ReachableEntry.value processedMember
  exact entryExact ▸ closure.final.processed_closed entry entryMember input

theorem FiniteClosure.reachable_complete
    (closure : FiniteClosure dynamics)
    {latent : Latent}
    (reachable : ReachableLatent coverage dynamics latent) :
    latent ∈ closure.allReachableLatents := by
  induction reachable with
  | seed covered => exact closure.seed_complete covered
  | step prior input inductionHypothesis =>
      exact closure.step_closed _ inductionHypothesis input

def FiniteClosure.transitionReceipt
    (closure : FiniteClosure dynamics)
    (latent : Latent)
    (latentMember : PositiveMem latent closure.allReachableLatents)
    (input : Input)
    (inputMember : PositiveMem input closure.actions.values) :
    PredictionReceipt dynamics closure.actions.values latent input :=
  PredictionReceipt.execute dynamics closure.actions.values latent input
    (closure.list_sound latent latentMember) inputMember

theorem FiniteClosure.length_le_capacity
    (closure : FiniteClosure dynamics) :
    closure.allReachableLatents.length ≤ closure.code.capacity :=
  closure.code.list_length_le_capacity closure.list_nodup

theorem FiniteClosure.worklist_terminates
    (closure : FiniteClosure dynamics) :
    closure.final.pending = [] :=
  closure.final_pending_empty

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PositiveMem
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PositiveMem.cast
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PositiveMapPreimage
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.positiveMemMapPreimage
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.positiveMemAppendCases
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_append_assoc
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_append_nil
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latentContains
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latentContains_eq_true_iff_mem
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachableEntry
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ReachableEntry.step
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.reachableEntryValues
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.reachableEntryValues_cons
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.reachableEntryValues_append
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.reachableEntryValues_length
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.seedEntriesFrom
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.seedEntriesFrom_values
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.freshReachableEntries
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.freshReachableEntries_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.freshReachableEntries_member_absent
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.freshReachableEntries_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_nodup_append_left
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_nodup_append_right
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_nodup_append_disjoint
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_move_head_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_move_head_forward
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.latent_list_move_head_backward
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PredictionReceipt
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.PredictionReceipt.execute
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.seen
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.seen_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.processed_values_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.positiveSound
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.initial
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.initial_seed_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.advance
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistState.advance_seen_monotone
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistTrace
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistTrace.seen_monotone
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.WorklistCompletion
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.completeWorklist
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.construct
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.allReachableLatents
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.list_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.list_sound
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.seed_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.processed_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.step_closed
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.reachable_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.transitionReceipt
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.length_le_capacity
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteClosure.worklist_terminates
/- AXIOM_AUDIT_END -/
