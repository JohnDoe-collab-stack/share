import ConstitutiveCircularity.Perimeter.Certificate

/-!
# Constitutive transport of a persistent determination

An algorithmic proof has as its result the exact transport of one and the same
constitutive determination across distinct layers, while preserving their
differences in status. Identity is the persistence of that determination
through these transports, without erasing those differences.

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
#print axioms StrongPerimetralTurning.ClosureObstructionAt
#print axioms StrongPerimetralTurning.HistoricalOriginAt
#print axioms StrongPerimetralTurning.closureObstructionTransport
#print axioms StrongPerimetralTurning.historicalOriginTransport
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
