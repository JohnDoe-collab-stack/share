import ConstitutiveCircularity.Latent.FiniteClosure

/-! Exact finite enumeration with abstract prediction receipts for each listed pair. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input ModelInput Latent : Type u}
variable {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}
variable {dynamics : NeuralDynamics coverage ModelInput Latent}

def transitionPairs
    (latents : List Latent)
    (actions : List Input) : List (Latent × Input) :=
  match latents with
  | [] => []
  | latent :: tail =>
      actions.map (fun input => (latent, input)) ++
        transitionPairs tail actions

theorem transitionPairs_member
    {latents : List Latent}
    {actions : List Input}
    {latent : Latent}
    {input : Input}
    (latentMember : latent ∈ latents)
    (inputMember : input ∈ actions) :
    (latent, input) ∈ transitionPairs latents actions := by
  induction latents with
  | nil => exact nomatch latentMember
  | cons head tail inductionHypothesis =>
      cases latentMember with
      | head =>
          exact ConstitutiveSearch.Constructive.list_mem_append_left
            (ConstitutiveSearch.Constructive.list_mem_map
              (fun action => (latent, action)) inputMember)
      | tail _ prior =>
          exact ConstitutiveSearch.Constructive.list_mem_append_right _
            (inductionHypothesis prior)

theorem transitionPairs_left_member
    {latents : List Latent}
    {actions : List Input}
    {latent : Latent}
    {input : Input}
    (member : (latent, input) ∈ transitionPairs latents actions) :
    latent ∈ latents := by
  induction latents with
  | nil => exact nomatch member
  | cons head tail inductionHypothesis =>
      cases ConstitutiveSearch.Constructive.list_mem_append_cases member with
      | inl inHead =>
          let ⟨action, _actionMember, exactPair⟩ :=
            ConstitutiveSearch.Constructive.list_mem_map_preimage
              (fun action => (head, action)) inHead
          have exactHead : head = latent := congrArg Prod.fst exactPair
          exact exactHead ▸ List.Mem.head tail
      | inr inTail =>
          exact List.Mem.tail head (inductionHypothesis inTail)

theorem transitionPairs_right_member
    {latents : List Latent}
    {actions : List Input}
    {latent : Latent}
    {input : Input}
    (member : (latent, input) ∈ transitionPairs latents actions) :
    input ∈ actions := by
  induction latents with
  | nil => exact nomatch member
  | cons head tail inductionHypothesis =>
      cases ConstitutiveSearch.Constructive.list_mem_append_cases member with
      | inl inHead =>
          let ⟨action, actionMember, exactPair⟩ :=
            ConstitutiveSearch.Constructive.list_mem_map_preimage
              (fun action => (head, action)) inHead
          have exactAction : action = input := congrArg Prod.snd exactPair
          exact exactAction ▸ actionMember
      | inr inTail => exact inductionHypothesis inTail

def positiveTransitionPairsLeft
    {latent : Latent}
    {input : Input} :
    (latents : List Latent) →
    (actions : List Input) →
    PositiveMem (latent, input) (transitionPairs latents actions) →
    PositiveMem latent latents
  | [], _, member => nomatch member
  | head :: tail, actions, member =>
      match positiveMemAppendCases member with
      | .inl inHead => by
          let previous := positiveMemMapPreimage
            (fun action : Input => (head, action)) inHead
          have exactHead : head = latent := congrArg Prod.fst previous.exact
          cases exactHead
          exact .head tail
      | .inr inTail =>
          .tail head (positiveTransitionPairsLeft tail actions inTail)

def positiveTransitionPairsRight
    {latent : Latent}
    {input : Input} :
    (latents : List Latent) →
    (actions : List Input) →
    PositiveMem (latent, input) (transitionPairs latents actions) →
    PositiveMem input actions
  | [], _, member => nomatch member
  | head :: tail, actions, member =>
      match positiveMemAppendCases member with
      | .inl inHead => by
          let previous := positiveMemMapPreimage
            (fun action : Input => (head, action)) inHead
          have exactInput : previous.source = input :=
            congrArg Prod.snd previous.exact
          exact previous.member.cast exactInput
      | .inr inTail =>
          positiveTransitionPairsRight tail actions inTail

theorem transitionPairs_nodup
    {latents : List Latent}
    {actions : List Input}
    (latentsNodup : latents.Nodup)
    (actionsNodup : actions.Nodup) :
    (transitionPairs latents actions).Nodup := by
  induction latents with
  | nil => exact .nil
  | cons head tail inductionHypothesis =>
      cases latentsNodup with
      | cons headFresh tailNodup =>
          apply ConstitutiveSearch.Constructive.list_nodup_append
            (ConstitutiveSearch.Constructive.list_nodup_map
              (fun action => (head, action))
              (fun _left _right same => congrArg Prod.snd same)
              actionsNodup)
            (inductionHypothesis tailNodup)
          intro left leftMember right rightMember same
          let ⟨action, _actionMember, leftExact⟩ :=
            ConstitutiveSearch.Constructive.list_mem_map_preimage
              (fun action => (head, action)) leftMember
          have headExact : head = right.1 :=
            (congrArg Prod.fst leftExact).trans (congrArg Prod.fst same)
          exact headFresh right.1
            (transitionPairs_left_member rightMember) headExact

theorem transitionPairs_length
    (latents : List Latent)
    (actions : List Input) :
    (transitionPairs latents actions).length =
      latents.length * actions.length := by
  induction latents with
  | nil => exact (Nat.zero_mul actions.length).symm
  | cons head tail inductionHypothesis =>
      calc
        (transitionPairs (head :: tail) actions).length =
            (actions.map (fun input => (head, input))).length +
              (transitionPairs tail actions).length :=
          ConstitutiveSearch.Constructive.list_length_append _ _
        _ = actions.length + (transitionPairs tail actions).length :=
          ConstitutiveSearch.Constructive.nat_add_congr
            (ConstitutiveSearch.Constructive.list_length_map
              (fun input => (head, input)) actions)
            rfl
        _ = actions.length + tail.length * actions.length :=
          congrArg (fun value => actions.length + value) inductionHypothesis
        _ = tail.length * actions.length + actions.length :=
          Nat.add_comm _ _
        _ = (head :: tail).length * actions.length := by
          exact (Nat.succ_mul tail.length actions.length).symm

structure FiniteCertificate
    (dynamics : NeuralDynamics coverage ModelInput Latent) : Type u where
  closure : FiniteClosure dynamics

def FiniteCertificate.reachableCount
    (certificate : FiniteCertificate dynamics) : Nat :=
  certificate.closure.allReachableLatents.length

def FiniteCertificate.actionCount
    (certificate : FiniteCertificate dynamics) : Nat :=
  certificate.closure.actions.values.length

def FiniteCertificate.checkedPairs
    (certificate : FiniteCertificate dynamics) :
    List (Latent × Input) :=
  transitionPairs certificate.closure.allReachableLatents
    certificate.closure.actions.values

theorem FiniteCertificate.checkedPairs_complete
    (certificate : FiniteCertificate dynamics)
    {latent : Latent}
    {input : Input}
    (latentMember : latent ∈ certificate.closure.allReachableLatents)
    (inputMember : input ∈ certificate.closure.actions.values) :
    (latent, input) ∈ certificate.checkedPairs :=
  transitionPairs_member latentMember inputMember

theorem FiniteCertificate.checkedPairs_nodup
    (certificate : FiniteCertificate dynamics) :
    certificate.checkedPairs.Nodup :=
  transitionPairs_nodup certificate.closure.list_nodup
    certificate.closure.actions.nodup

theorem FiniteCertificate.checkedPairs_count
    (certificate : FiniteCertificate dynamics) :
    certificate.checkedPairs.length =
      certificate.reachableCount * certificate.actionCount :=
  transitionPairs_length _ _

def FiniteCertificate.receipt
    (certificate : FiniteCertificate dynamics)
    (latent : Latent)
    (input : Input)
    (member : PositiveMem (latent, input) certificate.checkedPairs) :
    PredictionReceipt dynamics certificate.closure.actions.values latent input :=
  certificate.closure.transitionReceipt latent
    (positiveTransitionPairsLeft certificate.closure.allReachableLatents
      certificate.closure.actions.values member)
    input
    (positiveTransitionPairsRight certificate.closure.allReachableLatents
      certificate.closure.actions.values member)

theorem FiniteCertificate.receipt_exact
    (certificate : FiniteCertificate dynamics)
    (latent : Latent)
    (input : Input)
    (member : PositiveMem (latent, input) certificate.checkedPairs) :
    (certificate.receipt latent input member).output =
      dynamics.predict latent input :=
  (certificate.receipt latent input member).output_exact

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.transitionPairs
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.transitionPairs_member
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.transitionPairs_left_member
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.transitionPairs_right_member
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.positiveTransitionPairsLeft
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.positiveTransitionPairsRight
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.transitionPairs_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.transitionPairs_length
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.reachableCount
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.actionCount
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.checkedPairs
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.checkedPairs_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.checkedPairs_nodup
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.checkedPairs_count
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.receipt
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteCertificate.receipt_exact
/- AXIOM_AUDIT_END -/
