import ConstitutiveCircularity.Runtime.GeneratedHistory
import ConstitutiveCircularity.Segmented.ResidualBoundary
import ConstitutiveCircularity.Perimeter.GeneratedOccurrencePersistence

/-!
# Runtime constituted from Strong perimetral histories

The runtime stores the proof-relevant Strong history itself.  One advance
stores exactly one result of the Strong producer; its successor history,
strict prefix, and old/fresh occurrence split are all derived from that same
result.  No instance-specific state or second execution datatype occurs here.
-/

namespace ConstitutiveSearch
namespace PerimetralRuntime

open StrongPerimetralTurning

open GeneratedHistoryRuntime

/-- Generic generated-history parameters specialized to one presentation. -/
def strongParameters (P : CircularPresentation) : Parameters where
  State := PositiveConstitution P
  Step := @GeneratedStep P
  origin := initialPositive P

/-- The Strong producer viewed through the unique generic runtime engine. -/
def strongProducer (P : CircularPresentation) : TotalProducer (strongParameters P) where
  produce := generate

/-- Forget only the Strong deployment provenance of one rooted history. -/
def ofRootedGeneratedHistory {P : CircularPresentation}
    (history : RootedGeneratedHistory P) :
    GeneratedHistoryRuntime.RuntimeState (strongParameters P) :=
  GeneratedHistoryRuntime.RuntimeState.ofHistory history.history

/-- Recover the exact rooted Strong history stored by the generic runtime. -/
def toRootedGeneratedHistory {P : CircularPresentation}
    (state : GeneratedHistoryRuntime.RuntimeState (strongParameters P)) :
    RootedGeneratedHistory P :=
  { endpoint := state.endpoint
    history := state.history }

@[simp] theorem toRooted_ofRooted {P : CircularPresentation}
    (history : RootedGeneratedHistory P) :
    toRootedGeneratedHistory (ofRootedGeneratedHistory history) = history := by
  cases history
  rfl

@[simp] theorem ofRooted_toRooted {P : CircularPresentation}
    (state : GeneratedHistoryRuntime.RuntimeState (strongParameters P)) :
    ofRootedGeneratedHistory (toRootedGeneratedHistory state) = state := by
  cases state
  rfl

/-- A reached runtime state together with its exact provenance from deployment. -/
structure RuntimeState (P : CircularPresentation) where
  private mk ::
  history : RootedGeneratedHistory P
  fromDeployment : ConstitutivePrefix (perimeterDeployment P) history

/-- The positive deployment provenance retained by one reached Strong state. -/
abbrev FromDeployment (P : CircularPresentation)
    (state : RuntimeState P) : Type _ :=
  ConstitutivePrefix (perimeterDeployment P) state.history

/--
Seal an already produced Strong history as a runtime state.  The caller must
provide its actual prefix witness from the perimeter deployment; this is the
only public construction path besides `initial`, and it does not reconstruct
the history from a numeric depth.
-/
def RuntimeState.ofHistory {P : CircularPresentation}
    (history : RootedGeneratedHistory P)
    (fromDeployment : ConstitutivePrefix (perimeterDeployment P) history) :
    RuntimeState P :=
  { history := history
    fromDeployment := fromDeployment }

/-- The canonical post-perimeter initial state. -/
def initial (P : CircularPresentation) : RuntimeState P :=
  { history := perimeterDeployment P
    fromDeployment := prefixReflexive _ }

/--
One executed advance.  The dependent producer output is stored once; every
other view of the advance is derived below.
-/
structure ExecutedAdvance {P : CircularPresentation}
    (source : RuntimeState P) where
  private mk ::
  produced :
    Σ target : PositiveConstitution P,
      GeneratedStep source.history.endpoint target
  producedExact :
    produced =
      generate source.history.endpoint

/--
Seal one producer result already stored by an instance.  The equality ties
that very dependent pair to the Strong producer at the reached endpoint, so
the facade consumes the stored result instead of invoking a parallel engine.
-/
def ExecutedAdvance.ofProduced {P : CircularPresentation}
    (source : RuntimeState P)
    (produced :
      Σ target : PositiveConstitution P,
        GeneratedStep source.history.endpoint target)
    (producedExact :
      produced =
        generate source.history.endpoint) :
    ExecutedAdvance source :=
  { produced := produced
    producedExact := producedExact }

namespace ExecutedAdvance

variable {P : CircularPresentation} {source : RuntimeState P}

/-- The unique one-step continuation carried by the stored production. -/
def continuation (advance : ExecutedAdvance source) :
    GeneratedHistory source.history.endpoint advance.produced.1 :=
  .extend .root advance.produced.2

/-- The successor history is computed from the stored production. -/
def nextHistory (advance : ExecutedAdvance source) : RootedGeneratedHistory P :=
  appendGenerated source.history advance.produced

/-- The source history is an exact prefix of the computed successor. -/
def stepPrefix (advance : ExecutedAdvance source) :
    ConstitutivePrefix source.history advance.nextHistory :=
  { continuation := advance.continuation
    historyExact := rfl }

/-- The same advance is positively nonempty, hence a strict prefix. -/
def stepStrict (advance : ExecutedAdvance source) :
    StrictConstitutivePrefix source.history advance.nextHistory :=
  { continuation :=
      { predecessor := source.history.endpoint
        priorHistory := .root
        lastStep := advance.produced.2 }
    historyExact := rfl }

/-- The next runtime state retains the original deployment provenance. -/
def next (advance : ExecutedAdvance source) : RuntimeState P :=
  { history := advance.nextHistory
    fromDeployment :=
      prefixTransitive source.fromDeployment advance.stepPrefix }

/-- The exact old-plus-fresh decomposition of successor occurrences. -/
def occurrenceSplit (advance : ExecutedAdvance source) :
    ExactTypeTransport
      (History.Occurrence source.history.history ⊕ Unit)
      (History.Occurrence advance.nextHistory.history) :=
  History.appendExactlyOneOccurrenceTransport
    source.history.history (.single advance.produced.2)

/-- Embed an old occurrence through this exact advance. -/
def oldOccurrence (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence source.history.history) :
    History.Occurrence advance.nextHistory.history :=
  advance.occurrenceSplit.forward (.inl occurrence)

/-- The freshly produced occurrence of this exact advance. -/
def freshOccurrence (advance : ExecutedAdvance source) :
    History.Occurrence advance.nextHistory.history :=
  advance.occurrenceSplit.forward (.inr ())

@[simp] theorem occurrenceSplit_old (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence source.history.history) :
    advance.occurrenceSplit.forward (.inl occurrence) =
      History.Occurrence.earlier occurrence :=
  rfl

@[simp] theorem occurrenceSplit_fresh (advance : ExecutedAdvance source) :
    advance.occurrenceSplit.forward (.inr ()) = History.Occurrence.last :=
  rfl

theorem oldOccurrence_injective (advance : ExecutedAdvance source) :
    Function.Injective advance.oldOccurrence := by
  intro left right same
  have sameSum :
      (Sum.inl left : History.Occurrence source.history.history ⊕ Unit) =
        Sum.inl right := by
    calc
      Sum.inl left =
          advance.occurrenceSplit.backward
            (advance.occurrenceSplit.forward (Sum.inl left)) :=
        (advance.occurrenceSplit.forwardBackward _).symm
      _ = advance.occurrenceSplit.backward
            (advance.occurrenceSplit.forward (Sum.inl right)) :=
        congrArg advance.occurrenceSplit.backward same
      _ = Sum.inl right := advance.occurrenceSplit.forwardBackward _
  exact Sum.inl.inj sameSum

theorem old_fresh_disjoint (advance : ExecutedAdvance source)
    (old : History.Occurrence source.history.history) :
    advance.oldOccurrence old ≠ advance.freshOccurrence := by
  change History.Occurrence.earlier old ≠ History.Occurrence.last
  intro same
  cases same

/-- Every successor occurrence is classified by the stored exact split. -/
def classifyOccurrence (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence advance.nextHistory.history) :
    History.Occurrence source.history.history ⊕ Unit :=
  advance.occurrenceSplit.backward occurrence

theorem classify_old (advance : ExecutedAdvance source)
    (occurrence : History.Occurrence source.history.history) :
    advance.classifyOccurrence (advance.oldOccurrence occurrence) =
      .inl occurrence :=
  advance.occurrenceSplit.forwardBackward _

theorem classify_fresh (advance : ExecutedAdvance source) :
    advance.classifyOccurrence advance.freshOccurrence = .inr () :=
  advance.occurrenceSplit.forwardBackward _

/-- The local boundary generator is derived from this very advance. -/
def boundaryGenerator (advance : ExecutedAdvance source) :
    AbstractSegmentedTurning.BoundaryGenerator
      (RootedGeneratedHistory P) (@StrictConstitutivePrefix P) :=
  { boundary := source.history
    continuation := advance.nextHistory
    generates := advance.stepStrict
    extensionIrreflexive := fun _ strict => strictPrefix_ne strict rfl }

end ExecutedAdvance

/-- Execute exactly the Strong producer at the reached endpoint. -/
def execute {P : CircularPresentation} (source : RuntimeState P) :
    ExecutedAdvance source :=
  { produced :=
      generate source.history.endpoint
    producedExact := rfl }

/-- Finite execution by repeated consumption of the reached Strong history. -/
def runFor (P : CircularPresentation) : Nat → RuntimeState P
  | 0 => initial P
  | n + 1 => (execute (runFor P n)).next

@[simp] theorem runFor_zero (P : CircularPresentation) :
    runFor P 0 = initial P :=
  rfl

@[simp] theorem runFor_history (P : CircularPresentation) :
    (n : Nat) → (runFor P n).history = GeneratedOccurrencePersistence.iteratedGeneratedHistory P n
  | 0 => rfl
  | n + 1 => by
      change
        appendGenerated (runFor P n).history
            (generate (runFor P n).history.endpoint) =
          appendGenerated (GeneratedOccurrencePersistence.iteratedGeneratedHistory P n)
            (generate (GeneratedOccurrencePersistence.iteratedGeneratedHistory P n).endpoint)
      rw [runFor_history P n]

@[simp] theorem firstAdvance_history (P : CircularPresentation) :
    (execute (initial P)).nextHistory = oneStepAfterPerimeter P :=
  rfl

/--
The existing finite persistence index is an exact index for the occurrences
of the history actually reached by this runtime.  The equality is supplied by
`runFor_history`; no parallel history is introduced by the facade.
-/
def finiteOccurrencePersistence (P : CircularPresentation) (n : Nat) :
    ExactTypeTransport
      (OccurrencePersistence.IteratedCarrier
        (GeneratedOccurrencePersistence.InitialFreeOccurrence P) n)
      (History.Occurrence (runFor P n).history.history) := by
  rw [runFor_history]
  exact GeneratedOccurrencePersistence.iteratedOccurrenceSpoke P n

/-! ## Exact specialization of the common constitutive runtime authority -/

/-- The dependent Strong production retained by the common authority. -/
structure AuthorityAdvance (P : CircularPresentation)
    (history : RootedGeneratedHistory P) where
  produced :
    (target : PositiveConstitution P) ×
      GeneratedStep history.endpoint target
  producedExact :
    produced = generate history.endpoint

/-- Strong histories instantiate the common runtime without changing the
underlying producer or rebuilding a successor from a depth. -/
def constitutiveAuthority (P : CircularPresentation) :
    ConstitutiveRuntimeAuthority.Authority where
  Node := PositiveConstitution P
  Formation := GeneratedStep
  History := RootedGeneratedHistory P
  Occurrence := fun history => History.Occurrence history.history
  located := fun occurrence =>
    ⟨occurrence.locatedStep.source, occurrence.locatedStep.target,
      occurrence.locatedStep.step⟩
  Reached := fun history => ConstitutivePrefix (perimeterDeployment P) history
  Advance := fun history _ => AuthorityAdvance P history
  nextHistory := fun _reached advance => appendGenerated _ advance.produced
  nextReached := fun reached advance =>
    prefixTransitive reached
      { continuation := .extend .root advance.produced.2
        historyExact := rfl }
  occurrenceSplit := fun _reached advance =>
    History.appendExactlyOneOccurrenceTransport
      _ (.single advance.produced.2)
  oldLocated := by
    intro history reached advance old
    rfl

/-- View an existing Strong runtime state through the common authority. -/
def RuntimeState.toConstitutive {P : CircularPresentation}
    (state : RuntimeState P) :
    ConstitutiveRuntimeAuthority.RuntimeState (constitutiveAuthority P) where
  history := state.history
  reached := state.fromDeployment

/-- View one stored Strong advance through the common authority. -/
def ExecutedAdvance.toConstitutive
    {P : CircularPresentation} {source : RuntimeState P}
    (advance : ExecutedAdvance source) :
    ConstitutiveRuntimeAuthority.ExecutedAdvance
      (constitutiveAuthority P) source.toConstitutive where
  produced := advance.produced
  producedExact := advance.producedExact

@[simp] theorem ExecutedAdvance.toConstitutive_next_history
    {P : CircularPresentation} {source : RuntimeState P}
    (advance : ExecutedAdvance source) :
    (advance.toConstitutive.next).history = advance.next.history :=
  rfl

@[simp] theorem ExecutedAdvance.toConstitutive_oldOccurrence
    {P : CircularPresentation} {source : RuntimeState P}
    (advance : ExecutedAdvance source)
    (old : History.Occurrence source.history.history) :
    advance.toConstitutive.oldOccurrence old = advance.oldOccurrence old :=
  rfl

@[simp] theorem ExecutedAdvance.toConstitutive_freshOccurrence
    {P : CircularPresentation} {source : RuntimeState P}
    (advance : ExecutedAdvance source) :
    advance.toConstitutive.freshOccurrence = advance.freshOccurrence :=
  rfl

end PerimetralRuntime
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.PerimetralRuntime.strongParameters
#print axioms ConstitutiveSearch.PerimetralRuntime.strongProducer
#print axioms ConstitutiveSearch.PerimetralRuntime.ofRootedGeneratedHistory
#print axioms ConstitutiveSearch.PerimetralRuntime.toRootedGeneratedHistory
#print axioms ConstitutiveSearch.PerimetralRuntime.toRooted_ofRooted
#print axioms ConstitutiveSearch.PerimetralRuntime.ofRooted_toRooted
#print axioms ConstitutiveSearch.PerimetralRuntime.FromDeployment
#print axioms ConstitutiveSearch.PerimetralRuntime.RuntimeState
#print axioms ConstitutiveSearch.PerimetralRuntime.RuntimeState.ofHistory
#print axioms ConstitutiveSearch.PerimetralRuntime.initial
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.ofProduced
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.continuation
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.nextHistory
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.stepPrefix
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.stepStrict
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.next
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.occurrenceSplit
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.oldOccurrence
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.freshOccurrence
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.oldOccurrence_injective
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.old_fresh_disjoint
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.classifyOccurrence
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.classify_old
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.classify_fresh
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.boundaryGenerator
#print axioms ConstitutiveSearch.PerimetralRuntime.execute
#print axioms ConstitutiveSearch.PerimetralRuntime.runFor
#print axioms ConstitutiveSearch.PerimetralRuntime.runFor_history
#print axioms ConstitutiveSearch.PerimetralRuntime.firstAdvance_history
#print axioms ConstitutiveSearch.PerimetralRuntime.finiteOccurrencePersistence
#print axioms ConstitutiveSearch.PerimetralRuntime.AuthorityAdvance
#print axioms ConstitutiveSearch.PerimetralRuntime.constitutiveAuthority
#print axioms ConstitutiveSearch.PerimetralRuntime.RuntimeState.toConstitutive
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.toConstitutive
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.toConstitutive_next_history
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.toConstitutive_oldOccurrence
#print axioms ConstitutiveSearch.PerimetralRuntime.ExecutedAdvance.toConstitutive_freshOccurrence
/- AXIOM_AUDIT_END -/
