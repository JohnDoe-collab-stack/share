import ConstitutiveCircularity.Foundation.ConstitutiveIdentity
import ConstitutiveCircularity.Perimeter.Certificate

/-!
# Constitutive transport of a persistent determination

An algorithmic proof has as its result the exact transport of one and the same
constitutive determination across distinct layers, while preserving their
differences in status. Constitutive identity is the persistence of that same
determination despite the change of layer, under the composed action of the
passages actually produced.

The constructive form of the result is:

```text
Σ target layer,
  Σ passage produced from the source layer,
    realization of the same determination in the target layer
```

The source layer and the target layer remain distinct positive constitutions.
The `GeneratedStep` retains their productive relation, their statuses, and the
renewal proper to the target. The determination remains literally the same
index in the source and target realizations; its identity is therefore carried
by the type of the result.

`ConstitutiveDeterminationTransport` realizes this passage for the initial
positive closure obstruction and for the complete origin of provenance. Its
composition over a proof-relevant history carries the same determination from
the root to the terminal layer by recursively consuming every `GeneratedStep`
recorded in that history.

At the final boundary, the certificate is reindexed to the exact target of the
interpretation. Its equality connects the transported obstruction to the
obstruction stored in the attachment. The explicit or implicit contraction
produced by the bilateral attempt then consumes that same authority.

The proof follows this chain:

```text
produced passage
→ same indexing determination in the target layer
→ historical composition
→ exact terminal reindexing
→ consumption by the final rejection
```
-/

/- Independent transport families retain distinct universes. Equality-valued
   fields are carried inside positive Type-valued data. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe
  uLayer uPassage uDetermination uRealization
  uE uI uK uD uP uN uEnd uLoop uA uB uV

/-! ## Directed transport of a constitutive determination -/

structure ConstitutiveDeterminationTransport
    {Layer : Type uLayer}
    (Passage : Layer → Layer → Type uPassage)
    (Determination : Type uDetermination)
    (At : Layer → Determination → Type uRealization) where
  carry :
    {source target : Layer} →
    Passage source target →
    {determination : Determination} →
    At source determination →
    At target determination

namespace ConstitutiveDeterminationTransport

def carryAlongHistory
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source target : Layer}
    {determination : Determination}
    (history : History Passage source target)
    (realization : At source determination) :
    At target determination :=
  match history with
  | .root => realization
  | .extend prior step =>
      transport.carry step
        (transport.carryAlongHistory prior realization)

@[simp] theorem carryAlongHistory_root
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    (state : Layer)
    {determination : Determination}
    (realization : At state determination) :
    transport.carryAlongHistory
        (.root : History Passage state state) realization = realization :=
  rfl

theorem carryAlongHistory_append
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source middle target : Layer}
    {determination : Determination}
    (first : History Passage source middle)
    (second : History Passage middle target)
    (realization : At source determination) :
    transport.carryAlongHistory (History.append first second) realization =
      transport.carryAlongHistory second
        (transport.carryAlongHistory first realization) := by
  induction second with
  | root => rfl
  | extend prior step inductionHypothesis =>
      change
        transport.carry step
            (transport.carryAlongHistory
              (History.append first prior) realization) =
          transport.carry step
            (transport.carryAlongHistory prior
              (transport.carryAlongHistory first realization))
      rw [inductionHypothesis]

/-- Package the existing recursive transport as an action of histories. -/
def toConstitutiveIdentityAction
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At) :
    ConstitutiveIdentityAction
      (History.constitutiveIdentitySystem Passage) Determination At :=
  { carry := by
      intro source target history determination realization
      exact transport.carryAlongHistory history realization
    carry_identity := by
      intro state determination realization
      rfl
    carry_compose := by
      intro source middle target first second determination realization
      exact transport.carryAlongHistory_append first second realization }

/--
Reify the recursively produced transport along one history as a constitutive
persistence.  The history itself is retained as the productive passage.
-/
def persistenceAlongHistory
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source target : Layer}
    {determination : Determination}
    (history : History Passage source target)
    (sourceRealization : At source determination) :
    ConstitutivePersistence
      transport.toConstitutiveIdentityAction
      sourceRealization
      (transport.carryAlongHistory history sourceRealization) :=
  ConstitutivePersistence.ofCarry
    transport.toConstitutiveIdentityAction history sourceRealization

@[simp] theorem persistenceAlongHistory_passage
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source target : Layer}
    {determination : Determination}
    (history : History Passage source target)
    (sourceRealization : At source determination) :
    (transport.persistenceAlongHistory history sourceRealization).passage =
      history :=
  rfl

@[simp] theorem persistenceAlongHistory_targetExact
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source target : Layer}
    {determination : Determination}
    (history : History Passage source target)
    (sourceRealization : At source determination) :
    transport.toConstitutiveIdentityAction.carry history sourceRealization =
      transport.carryAlongHistory history sourceRealization :=
  (transport.persistenceAlongHistory history sourceRealization).targetExact

/--
The persistence of an appended history is produced by composing the first
persistence with the second one at the first produced target.
-/
def persistenceAlongHistory_append
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source middle target : Layer}
    {determination : Determination}
    (first : History Passage source middle)
    (second : History Passage middle target)
    (sourceRealization : At source determination) :
    ConstitutivePersistence
      transport.toConstitutiveIdentityAction
      sourceRealization
      (transport.carryAlongHistory second
        (transport.carryAlongHistory first sourceRealization)) :=
  ConstitutivePersistence.compose
    (transport.persistenceAlongHistory first sourceRealization)
    (transport.persistenceAlongHistory second
      (transport.carryAlongHistory first sourceRealization))

@[simp] theorem persistenceAlongHistory_append_passage
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source middle target : Layer}
    {determination : Determination}
    (first : History Passage source middle)
    (second : History Passage middle target)
    (sourceRealization : At source determination) :
    (transport.persistenceAlongHistory
        (History.append first second) sourceRealization).passage =
      (transport.persistenceAlongHistory_append
        first second sourceRealization).passage :=
  rfl

theorem persistenceAlongHistory_append_target
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source middle target : Layer}
    {determination : Determination}
    (first : History Passage source middle)
    (second : History Passage middle target)
    (sourceRealization : At source determination) :
    transport.carryAlongHistory
        (History.append first second) sourceRealization =
      transport.carryAlongHistory second
        (transport.carryAlongHistory first sourceRealization) :=
  transport.carryAlongHistory_append first second sourceRealization

@[simp] theorem carryAlongHistory_single
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    {source target : Layer}
    (step : Passage source target)
    {determination : Determination}
    (realization : At source determination) :
    transport.carryAlongHistory (History.single step) realization =
      transport.carry step realization :=
  rfl

/--
Any history action agreeing with the elementary transport is pointwise equal
to the recursively produced action.
-/
theorem carryAlongHistory_uniqueAt
    {Layer : Type uLayer}
    {Passage : Layer → Layer → Type uPassage}
    {Determination : Type uDetermination}
    {At : Layer → Determination → Type uRealization}
    (transport :
      ConstitutiveDeterminationTransport Passage Determination At)
    (candidate :
      ConstitutiveIdentityAction
        (History.constitutiveIdentitySystem Passage) Determination At)
    (onStepExact : {source target : Layer} →
      (step : Passage source target) →
      {determination : Determination} →
      (realization : At source determination) →
      candidate.carry (History.single step) realization =
        transport.carry step realization)
    {source target : Layer}
    {determination : Determination}
    (history : History Passage source target)
    (realization : At source determination) :
    candidate.carry history realization =
      transport.carryAlongHistory history realization := by
  induction history generalizing realization with
  | root =>
      exact candidate.carry_identity _ realization
  | extend prior step inductionHypothesis =>
      calc
        candidate.carry (.extend prior step) realization =
            candidate.carry (History.single step)
              (candidate.carry prior realization) :=
          candidate.carry_compose prior (History.single step) realization
        _ = transport.carry step (candidate.carry prior realization) :=
          onStepExact step (candidate.carry prior realization)
        _ = transport.carry step
              (transport.carryAlongHistory prior realization) := by
          rw [inductionHypothesis realization]
        _ = transport.carryAlongHistory (.extend prior step) realization := rfl

end ConstitutiveDeterminationTransport

/-! ## Two determinations already carried by generated steps -/

structure ClosureObstructionAt
    {P : CircularPresentation}
    (state : PositiveConstitution P)
    (obstruction : PositiveClosureObstruction P) : Type _ where
  obstructionExact :
    state.2.1.1.inheritedClosureObstruction = obstruction

abbrev HistoricalOriginAt
    {P : CircularPresentation}
    (state origin : PositiveConstitution P) : Type _ :=
  HistoricalProvenanceRecord P origin state.2.1

def closureObstructionTransport
    (P : CircularPresentation) :
    ConstitutiveDeterminationTransport
      (@GeneratedStep P)
      (PositiveClosureObstruction P)
      (@ClosureObstructionAt P) :=
  { carry := by
      intro source target step determination realized
      exact
        { obstructionExact :=
            step.inheritedClosureObstructionExact.trans
              realized.obstructionExact } }

def historicalOriginTransport
    (P : CircularPresentation) :
    ConstitutiveDeterminationTransport
      (@GeneratedStep P)
      (PositiveConstitution P)
      (@HistoricalOriginAt P) :=
  { carry := by
      intro source target step origin record
      exact preserveHistoricalProvenanceAlongStep step record }

def closureObstructionIdentityAction
    (P : CircularPresentation) :
    ConstitutiveIdentityAction
      (History.constitutiveIdentitySystem (@GeneratedStep P))
      (PositiveClosureObstruction P)
      (@ClosureObstructionAt P) :=
  (closureObstructionTransport P).toConstitutiveIdentityAction

def historicalOriginIdentityAction
    (P : CircularPresentation) :
    ConstitutiveIdentityAction
      (History.constitutiveIdentitySystem (@GeneratedStep P))
      (PositiveConstitution P)
      (@HistoricalOriginAt P) :=
  (historicalOriginTransport P).toConstitutiveIdentityAction

/-! ## Productive one-step results -/

def generateWithClosureObstruction
    {P : CircularPresentation}
    (source : PositiveConstitution P) :
    Σ target : PositiveConstitution P,
      Σ _step : GeneratedStep source target,
        ClosureObstructionAt target
          source.2.1.1.inheritedClosureObstruction :=
  let generated := generate source
  let initial :
      ClosureObstructionAt source
        source.2.1.1.inheritedClosureObstruction :=
    { obstructionExact := rfl }
  ⟨generated.1, generated.2,
    (closureObstructionTransport P).carry generated.2 initial⟩

def generateWithHistoricalOrigin
    {P : CircularPresentation}
    (source origin : PositiveConstitution P)
    (record : HistoricalOriginAt source origin) :
    Σ target : PositiveConstitution P,
      Σ _step : GeneratedStep source target,
        HistoricalOriginAt target origin :=
  let generated := generate source
  ⟨generated.1, generated.2,
    (historicalOriginTransport P).carry generated.2 record⟩

/-! ## Composition over the existing generated history -/

def closureObstructionAlongHistory
    {P : CircularPresentation}
    {source target : PositiveConstitution P}
    {obstruction : PositiveClosureObstruction P}
    (history : GeneratedHistory source target)
    (realized : ClosureObstructionAt source obstruction) :
    ClosureObstructionAt target obstruction :=
  (closureObstructionTransport P).carryAlongHistory history realized

def historicalOriginAlongHistory
    {P : CircularPresentation}
    {source target origin : PositiveConstitution P}
    (history : GeneratedHistory source target)
    (record : HistoricalOriginAt source origin) :
    HistoricalOriginAt target origin :=
  (historicalOriginTransport P).carryAlongHistory history record

theorem historicalOriginAlongHistory_is_existingTransport
    {P : CircularPresentation}
    {source target origin : PositiveConstitution P}
    (history : GeneratedHistory source target)
    (record : HistoricalOriginAt source origin) :
    historicalOriginAlongHistory history record =
      preserveHistoricalProvenanceAlongHistory history record := by
  induction history with
  | root => rfl
  | extend prior step inductionHypothesis =>
      change preserveHistoricalProvenanceAlongStep step
          (historicalOriginAlongHistory prior record) =
        preserveHistoricalProvenanceAlongStep step
          (preserveHistoricalProvenanceAlongHistory prior record)
      rw [inductionHypothesis]

/-! ## Rooting and exact reindexing at the final boundary -/

def rootClosureObstructionAt
    (P : CircularPresentation) :
    ClosureObstructionAt (initialPositive P) P.positiveClosureObstruction :=
  { obstructionExact :=
      FreeConstitution.root_inheritedClosureObstruction_exact }

def rootedClosureObstructionAt
    {P : CircularPresentation}
    (history : RootedGeneratedHistory P) :
    ClosureObstructionAt history.endpoint P.positiveClosureObstruction :=
  closureObstructionAlongHistory history.history
    (rootClosureObstructionAt P)

theorem rootedClosureObstructionAt_is_existingTheorem
    {P : CircularPresentation}
    (history : RootedGeneratedHistory P) :
    (rootedClosureObstructionAt history).obstructionExact =
      history.terminalClosureObstruction_is_initial :=
  Subsingleton.elim _ _

def ClosureObstructionAt.reindexState
    {P : CircularPresentation}
    {first second : PositiveConstitution P}
    {obstruction : PositiveClosureObstruction P}
    (stateExact : first = second)
    (realized : ClosureObstructionAt second obstruction) :
    ClosureObstructionAt first obstruction :=
  { obstructionExact :=
      (congrArg
        (fun state : PositiveConstitution P =>
          state.2.1.1.inheritedClosureObstruction)
        stateExact).trans realized.obstructionExact }

def finalBoundaryClosureObstructionAt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    ClosureObstructionAt interpretation.boundary.target
      P.positiveClosureObstruction :=
  ClosureObstructionAt.reindexState
    interpretation.boundary.target_is_historyEndpoint
    (rootedClosureObstructionAt history)

/-! ## Terminal consumption of the transported authority -/

theorem attachmentObstructionIsTransportedInitial
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (transported :
      ClosureObstructionAt interpretation.boundary.target
        P.positiveClosureObstruction)
    (attempt : BilateralClosureAttemptAt interpretation) :
    attempt.attachment.obstruction = P.positiveClosureObstruction :=
  attempt.attachment.obstructionIsExact.trans
    (interpretation.targetObstructionIsExact.trans
      transported.obstructionExact)

/-! ## Positive transported terminal result -/

structure TransportedBilateralClosureAttemptAt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) where
  transported :
    ClosureObstructionAt interpretation.boundary.target
      P.positiveClosureObstruction
  attempt : BilateralClosureAttemptAt interpretation

namespace TransportedBilateralClosureAttemptAt

theorem attachmentExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (result : TransportedBilateralClosureAttemptAt interpretation) :
    result.attempt.attachment.obstruction = P.positiveClosureObstruction :=
  attachmentObstructionIsTransportedInitial
    result.transported result.attempt

def ofAttempt
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) :
    TransportedBilateralClosureAttemptAt interpretation :=
  let transported := finalBoundaryClosureObstructionAt interpretation
  { transported := transported
    attempt := attempt }

def rejectExplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (result : TransportedBilateralClosureAttemptAt interpretation) : False := by
  exact
    (fun (obstruction : PositiveClosureObstruction P)
        (obstructionExact : obstruction = P.positiveClosureObstruction) =>
      match obstructionExact with
      | rfl =>
          obstruction.rejectsContraction
            result.attempt.explicitContraction.initialPoleContraction)
      result.attempt.attachment.obstruction
      result.attachmentExact

def rejectImplicit
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (result : TransportedBilateralClosureAttemptAt interpretation) : False := by
  exact
    (fun (obstruction : PositiveClosureObstruction P)
        (obstructionExact : obstruction = P.positiveClosureObstruction) =>
      match obstructionExact with
      | rfl =>
          obstruction.rejectsContraction
            result.attempt.implicitContraction.initialPoleContraction)
      result.attempt.attachment.obstruction
      result.attachmentExact

end TransportedBilateralClosureAttemptAt

def rejectExplicitWithTransport
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (transported :
      ClosureObstructionAt interpretation.boundary.target
        P.positiveClosureObstruction)
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  TransportedBilateralClosureAttemptAt.rejectExplicit
    { transported := transported
      attempt := attempt }

def rejectImplicitWithTransport
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (transported :
      ClosureObstructionAt interpretation.boundary.target
        P.positiveClosureObstruction)
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  TransportedBilateralClosureAttemptAt.rejectImplicit
    { transported := transported
      attempt := attempt }

/-! ## Canonical interpretation-level certificate -/

structure TransportedStrongPerimetralTurningCertificate
    (P : CircularPresentation) where
  core : StrongPerimetralTurningCertificate P
  transportAttempt :
    {history : RootedGeneratedHistory P} →
    {interpretation : FinalClosureInterpretation P history} →
    BilateralClosureAttemptAt interpretation →
      TransportedBilateralClosureAttemptAt interpretation

def transportedStrongPerimetralTurning
    (P : CircularPresentation) :
    TransportedStrongPerimetralTurningCertificate P :=
  { core := strongPerimetralTurning P
    transportAttempt :=
      TransportedBilateralClosureAttemptAt.ofAttempt }

namespace TransportedStrongPerimetralTurningCertificate

def rejectsExplicitAttemptAt
    {P : CircularPresentation}
    (certificate : TransportedStrongPerimetralTurningCertificate P)
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  (certificate.transportAttempt attempt).rejectExplicit

def rejectsImplicitAttemptAt
    {P : CircularPresentation}
    (certificate : TransportedStrongPerimetralTurningCertificate P)
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  (certificate.transportAttempt attempt).rejectImplicit

end TransportedStrongPerimetralTurningCertificate

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.carryAlongHistory
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.carryAlongHistory_root
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.carryAlongHistory_append
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.toConstitutiveIdentityAction
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.persistenceAlongHistory
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.persistenceAlongHistory_passage
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.persistenceAlongHistory_targetExact
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.persistenceAlongHistory_append
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.persistenceAlongHistory_append_passage
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.persistenceAlongHistory_append_target
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.carryAlongHistory_single
#print axioms StrongPerimetralTurning.ConstitutiveDeterminationTransport.carryAlongHistory_uniqueAt
#print axioms StrongPerimetralTurning.ClosureObstructionAt
#print axioms StrongPerimetralTurning.HistoricalOriginAt
#print axioms StrongPerimetralTurning.closureObstructionTransport
#print axioms StrongPerimetralTurning.historicalOriginTransport
#print axioms StrongPerimetralTurning.closureObstructionIdentityAction
#print axioms StrongPerimetralTurning.historicalOriginIdentityAction
#print axioms StrongPerimetralTurning.generateWithClosureObstruction
#print axioms StrongPerimetralTurning.generateWithHistoricalOrigin
#print axioms StrongPerimetralTurning.closureObstructionAlongHistory
#print axioms StrongPerimetralTurning.historicalOriginAlongHistory
#print axioms StrongPerimetralTurning.historicalOriginAlongHistory_is_existingTransport
#print axioms StrongPerimetralTurning.rootClosureObstructionAt
#print axioms StrongPerimetralTurning.rootedClosureObstructionAt
#print axioms StrongPerimetralTurning.rootedClosureObstructionAt_is_existingTheorem
#print axioms StrongPerimetralTurning.ClosureObstructionAt.reindexState
#print axioms StrongPerimetralTurning.finalBoundaryClosureObstructionAt
#print axioms StrongPerimetralTurning.attachmentObstructionIsTransportedInitial
#print axioms StrongPerimetralTurning.TransportedBilateralClosureAttemptAt
#print axioms StrongPerimetralTurning.TransportedBilateralClosureAttemptAt.attachmentExact
#print axioms StrongPerimetralTurning.TransportedBilateralClosureAttemptAt.ofAttempt
#print axioms StrongPerimetralTurning.TransportedBilateralClosureAttemptAt.rejectExplicit
#print axioms StrongPerimetralTurning.TransportedBilateralClosureAttemptAt.rejectImplicit
#print axioms StrongPerimetralTurning.rejectExplicitWithTransport
#print axioms StrongPerimetralTurning.rejectImplicitWithTransport
#print axioms StrongPerimetralTurning.TransportedStrongPerimetralTurningCertificate
#print axioms StrongPerimetralTurning.transportedStrongPerimetralTurning
#print axioms StrongPerimetralTurning.TransportedStrongPerimetralTurningCertificate.rejectsExplicitAttemptAt
#print axioms StrongPerimetralTurning.TransportedStrongPerimetralTurningCertificate.rejectsImplicitAttemptAt
/- AXIOM_AUDIT_END -/
