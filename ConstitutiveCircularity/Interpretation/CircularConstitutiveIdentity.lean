import ConstitutiveCircularity.Interpretation.ConstitutiveTransport

set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uEnd uLoop

/-!
# Circular constitutive identity

The certificate joins the free directed identity laws, the two existing
actions of generated histories, finite old/fresh occurrence persistence, and
the terminal compatibility boundary.  Every field consumes an upstream
construction; none reconstructs its output independently.
-/

structure CircularConstitutiveIdentityCertificate
    (P : CircularPresentation.{uE, uI, uK, uD, uP, uEnd, uLoop}) where
  closureAction :
    ConstitutiveIdentityAction
      (History.constitutiveIdentitySystem (@GeneratedStep P))
      (PositiveClosureObstruction P)
      (@ClosureObstructionAt P)
  provenanceAction :
    ConstitutiveIdentityAction
      (History.constitutiveIdentitySystem (@GeneratedStep P))
      (PositiveConstitution P)
      (@HistoricalOriginAt P)
  occurrenceAlignment : (depth : Nat) →
    OccurrencePersistence.FiniteConstitutiveAlignment.{
      max uE uI uK uD uP, max uE uI uK uD uP}
      (GeneratedOccurrencePersistence.InitialFreeOccurrence P) depth
  terminalBoundary : RawJunctionWithSeparatedEndpoints P

/-- The canonical certificate consumes only the established upstream data. -/
def circularConstitutiveIdentityCertificate
    (P : CircularPresentation) :
    CircularConstitutiveIdentityCertificate P :=
  { closureAction := closureObstructionIdentityAction P
    provenanceAction := historicalOriginIdentityAction P
    occurrenceAlignment :=
      GeneratedOccurrencePersistence.iteratedAlignment P
    terminalBoundary := P.junctionWithSeparatedEndpoints }

namespace CircularConstitutiveIdentityCertificate

@[simp] theorem closure_carry_identity
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    (state : PositiveConstitution P)
    {obstruction : PositiveClosureObstruction P}
    (realized : ClosureObstructionAt state obstruction) :
    certificate.closureAction.carry
        (.root : History (@GeneratedStep P) state state) realized = realized :=
  certificate.closureAction.carry_identity state realized

theorem closure_carry_compose
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {source middle target : PositiveConstitution P}
    (first : History (@GeneratedStep P) source middle)
    (second : History (@GeneratedStep P) middle target)
    {obstruction : PositiveClosureObstruction P}
    (realized : ClosureObstructionAt source obstruction) :
    certificate.closureAction.carry
        (History.append first second) realized =
      certificate.closureAction.carry second
        (certificate.closureAction.carry first realized) :=
  certificate.closureAction.carry_compose first second realized

@[simp] theorem provenance_carry_identity
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    (state : PositiveConstitution P)
    {origin : PositiveConstitution P}
    (realized : HistoricalOriginAt state origin) :
    certificate.provenanceAction.carry
        (.root : History (@GeneratedStep P) state state) realized = realized :=
  certificate.provenanceAction.carry_identity state realized

theorem provenance_carry_compose
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {source middle target : PositiveConstitution P}
    (first : History (@GeneratedStep P) source middle)
    (second : History (@GeneratedStep P) middle target)
    {origin : PositiveConstitution P}
    (realized : HistoricalOriginAt source origin) :
    certificate.provenanceAction.carry
        (History.append first second) realized =
      certificate.provenanceAction.carry second
        (certificate.provenanceAction.carry first realized) :=
  certificate.provenanceAction.carry_compose first second realized

/--
The canonical obstruction action is the unique history action extending its
already constructed elementary transport, pointwise on every realization.
-/
theorem closureAction_uniqueAt
    (P : CircularPresentation)
    (candidate :
      ConstitutiveIdentityAction
        (History.constitutiveIdentitySystem (@GeneratedStep P))
        (PositiveClosureObstruction P)
        (@ClosureObstructionAt P))
    (onStepExact :
      {source target : PositiveConstitution P} →
      (step : GeneratedStep source target) →
      {obstruction : PositiveClosureObstruction P} →
      (realized : ClosureObstructionAt source obstruction) →
      candidate.carry (History.single step) realized =
        (closureObstructionTransport P).carry step realized)
    {source target : PositiveConstitution P}
    {obstruction : PositiveClosureObstruction P}
    (history : History (@GeneratedStep P) source target)
    (realized : ClosureObstructionAt source obstruction) :
    candidate.carry history realized =
      (circularConstitutiveIdentityCertificate P).closureAction.carry
        history realized :=
  (closureObstructionTransport P).carryAlongHistory_uniqueAt
    candidate onStepExact history realized

/--
The canonical provenance action is likewise fixed by its elementary
transport, rather than selected after the history has been formed.
-/
theorem provenanceAction_uniqueAt
    (P : CircularPresentation)
    (candidate :
      ConstitutiveIdentityAction
        (History.constitutiveIdentitySystem (@GeneratedStep P))
        (PositiveConstitution P)
        (@HistoricalOriginAt P))
    (onStepExact :
      {source target : PositiveConstitution P} →
      (step : GeneratedStep source target) →
      {origin : PositiveConstitution P} →
      (realized : HistoricalOriginAt source origin) →
      candidate.carry (History.single step) realized =
        (historicalOriginTransport P).carry step realized)
    {source target : PositiveConstitution P}
    {origin : PositiveConstitution P}
    (history : History (@GeneratedStep P) source target)
    (realized : HistoricalOriginAt source origin) :
    candidate.carry history realized =
      (circularConstitutiveIdentityCertificate P).provenanceAction.carry
        history realized :=
  (historicalOriginTransport P).carryAlongHistory_uniqueAt
    candidate onStepExact history realized

/--
The stored closure-obstruction action positively realizes the same
obstruction along the supplied generated history.
-/
def closurePersistence
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {source target : PositiveConstitution P}
    (history : History (@GeneratedStep P) source target)
    {obstruction : PositiveClosureObstruction P}
    (realized : ClosureObstructionAt source obstruction) :
    ConstitutivePersistence certificate.closureAction realized
      (certificate.closureAction.carry history realized) :=
  ConstitutivePersistence.ofCarry
    certificate.closureAction history realized

/--
The stored provenance action positively realizes the same historical origin
along the supplied generated history.
-/
def provenancePersistence
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {source target : PositiveConstitution P}
    (history : History (@GeneratedStep P) source target)
    {origin : PositiveConstitution P}
    (realized : HistoricalOriginAt source origin) :
    ConstitutivePersistence certificate.provenanceAction realized
      (certificate.provenanceAction.carry history realized) :=
  ConstitutivePersistence.ofCarry
    certificate.provenanceAction history realized

/-!
## Terminal consumption of the named closure persistence

The following chain receives an explicit terminal realization, proves from the
stored persistence that the rooted history produced precisely this target, and
then transports that certified target to the final boundary.  The explicit and
implicit rejection mechanisms consume the resulting certified boundary value.
-/

/-- The initial closure obstruction persists along the supplied rooted history. -/
def rootedClosurePersistence
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    (history : RootedGeneratedHistory P) :
    ConstitutivePersistence
      certificate.closureAction
      (rootClosureObstructionAt P)
      (certificate.closureAction.carry history.history
        (rootClosureObstructionAt P)) :=
  certificate.closurePersistence history.history
    (rootClosureObstructionAt P)

@[simp] theorem rootedClosurePersistence_passage
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    (history : RootedGeneratedHistory P) :
    (certificate.rootedClosurePersistence history).passage = history.history :=
  rfl

/--
An explicitly supplied endpoint realization, its productive persistence and
the equation identifying the stored passage with the actual rooted history.
-/
structure RootedClosurePersistenceTarget
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    (history : RootedGeneratedHistory P) where
  targetRealization :
    ClosureObstructionAt history.endpoint P.positiveClosureObstruction
  persistence : ConstitutivePersistence
    certificate.closureAction
    (rootClosureObstructionAt P)
    targetRealization
  passageExact : persistence.passage = history.history

/-- The canonical explicit target is produced by the actual rooted history. -/
def rootedClosurePersistenceTarget
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    (history : RootedGeneratedHistory P) :
    RootedClosurePersistenceTarget certificate history where
  targetRealization := certificate.closureAction.carry history.history
    (rootClosureObstructionAt P)
  persistence := certificate.rootedClosurePersistence history
  passageExact := rfl

/--
The supplied endpoint realization is exactly the one produced by the rooted
history.  Both the stored persistence equation and the stored passage equation
are consumed.
-/
theorem RootedClosurePersistenceTarget.target_exact
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    (target : RootedClosurePersistenceTarget certificate history) :
    certificate.closureAction.carry history.history
        (rootClosureObstructionAt P) =
      target.targetRealization := by
  calc
    certificate.closureAction.carry history.history
        (rootClosureObstructionAt P) =
      certificate.closureAction.carry target.persistence.passage
        (rootClosureObstructionAt P) := by
          rw [target.passageExact]
    _ = target.targetRealization := target.persistence.targetExact

/--
The exact terminal product of persistence: its endpoint target, its transport
to the final boundary, and both equations recording their constitutive source.
-/
structure FinalBoundaryClosurePersistence
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) where
  rootedTarget : RootedClosurePersistenceTarget certificate history
  transported :
    ClosureObstructionAt interpretation.boundary.target
      P.positiveClosureObstruction
  targetIsProduced :
    certificate.closureAction.carry history.history
        (rootClosureObstructionAt P) =
      rootedTarget.targetRealization
  transportedFromTarget :
    transported = ClosureObstructionAt.reindexState
      interpretation.boundary.target_is_historyEndpoint
      rootedTarget.targetRealization

/-- Build the final boundary value from the explicitly certified target. -/
def finalBoundaryClosureObstructionFromPersistence
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history)
    (target : RootedClosurePersistenceTarget certificate history) :
    FinalBoundaryClosurePersistence certificate interpretation where
  rootedTarget := target
  transported := ClosureObstructionAt.reindexState
    interpretation.boundary.target_is_historyEndpoint
    target.targetRealization
  targetIsProduced := target.target_exact
  transportedFromTarget := rfl

namespace FinalBoundaryClosurePersistence

/--
The stored boundary obstruction is exactly the reindexing of the obstruction
produced by the actual rooted history.  The proof consumes both constitutive
equations stored by the terminal certificate.
-/
theorem transported_is_produced
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (terminal : FinalBoundaryClosurePersistence certificate interpretation) :
    terminal.transported = ClosureObstructionAt.reindexState
      interpretation.boundary.target_is_historyEndpoint
      (certificate.closureAction.carry history.history
        (rootClosureObstructionAt P)) := by
  calc
    terminal.transported = ClosureObstructionAt.reindexState
        interpretation.boundary.target_is_historyEndpoint
        terminal.rootedTarget.targetRealization :=
      terminal.transportedFromTarget
    _ = ClosureObstructionAt.reindexState
        interpretation.boundary.target_is_historyEndpoint
        (certificate.closureAction.carry history.history
          (rootClosureObstructionAt P)) := by
      exact congrArg
        (ClosureObstructionAt.reindexState
          interpretation.boundary.target_is_historyEndpoint)
        terminal.targetIsProduced.symm

/--
The three products of the terminal persistence.  The history is retained as
the proof-relevant component: unlike a proof-only obstruction witness, Lean
cannot erase or definitionally identify it with another generated history.
-/
structure TerminalPersistenceIndex
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) where
  private mk ::
  passage : History (@GeneratedStep P) (initialPositive P) history.endpoint
  targetRealization :
    ClosureObstructionAt history.endpoint P.positiveClosureObstruction
  transported :
    ClosureObstructionAt interpretation.boundary.target
      P.positiveClosureObstruction

/-- Equality of terminal indices is established field by field. -/
theorem TerminalPersistenceIndex.ext
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    {first second : TerminalPersistenceIndex certificate interpretation}
    (passageExact : first.passage = second.passage)
    (targetExact : first.targetRealization = second.targetRealization)
    (transportedExact : first.transported = second.transported) :
    first = second := by
  cases first
  cases second
  cases passageExact
  cases targetExact
  cases transportedExact
  rfl

/-- The products stored by an arbitrary terminal persistence certificate. -/
def storedIndex
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (terminal : FinalBoundaryClosurePersistence certificate interpretation) :
    TerminalPersistenceIndex certificate interpretation where
  passage := terminal.rootedTarget.persistence.passage
  targetRealization := terminal.rootedTarget.targetRealization
  transported := terminal.transported

/--
The products computed in the required constitutive order from the actual
rooted history.
-/
def producedIndex
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history) :
    TerminalPersistenceIndex certificate interpretation where
  passage := history.history
  targetRealization := certificate.closureAction.carry history.history
    (rootClosureObstructionAt P)
  transported := ClosureObstructionAt.reindexState
    interpretation.boundary.target_is_historyEndpoint
    (certificate.closureAction.carry history.history
      (rootClosureObstructionAt P))

/--
The stored index is the produced index.  Its three fields respectively consume
the exact passage, the exact carried target and the exact boundary transport.
-/
theorem index_is_produced
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (terminal : FinalBoundaryClosurePersistence certificate interpretation) :
    terminal.storedIndex = producedIndex certificate interpretation := by
  apply TerminalPersistenceIndex.ext
  · exact terminal.rootedTarget.passageExact
  · exact terminal.targetIsProduced.symm
  · exact terminal.transported_is_produced

/--
An attempt indexed by the complete products of its constitutive source.  The
index is proof-relevant because it contains the generated history.  The
terminal consumer receives that index, not an independently rebuilt
obstruction.
-/
structure PersistenceIndexedBilateralClosureAttemptAt
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    (interpretation : FinalClosureInterpretation P history)
    (index : TerminalPersistenceIndex certificate interpretation) where
  private mk ::
  attempt : BilateralClosureAttemptAt interpretation

namespace PersistenceIndexedBilateralClosureAttemptAt

/-- Consume the obstruction carried in the dependent index. -/
theorem rejectExplicit
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (result : PersistenceIndexedBilateralClosureAttemptAt
      (certificate := certificate) interpretation
      (producedIndex certificate interpretation)) : False :=
  rejectExplicitWithTransport
    (producedIndex certificate interpretation).transported result.attempt

/-- Consume the same dependent index on the implicit side. -/
theorem rejectImplicit
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (result : PersistenceIndexedBilateralClosureAttemptAt
      (certificate := certificate) interpretation
      (producedIndex certificate interpretation)) : False :=
  rejectImplicitWithTransport
    (producedIndex certificate interpretation).transported result.attempt

end PersistenceIndexedBilateralClosureAttemptAt

/-- Index an attempt by all products stored in the terminal certificate. -/
def storedAttempt
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (terminal : FinalBoundaryClosurePersistence certificate interpretation)
    (attempt : BilateralClosureAttemptAt interpretation) :
    PersistenceIndexedBilateralClosureAttemptAt
      (certificate := certificate) interpretation terminal.storedIndex :=
  { attempt := attempt }

/--
Transport the attempt's proof-relevant index from the stored products to the
products generated by the actual rooted history.  Omitting this transport is a
type error whenever the stored passage is not definitionally that history.
-/
def producedAttempt
    {P : CircularPresentation}
    {certificate : CircularConstitutiveIdentityCertificate P}
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (terminal : FinalBoundaryClosurePersistence certificate interpretation)
    (attempt : BilateralClosureAttemptAt interpretation) :
    PersistenceIndexedBilateralClosureAttemptAt
      (certificate := certificate) interpretation
      (producedIndex certificate interpretation) :=
  terminal.index_is_produced ▸ terminal.storedAttempt attempt

end FinalBoundaryClosurePersistence

/--
The explicit terminal closure boundary receives the certified terminal product
of the named persistence and consumes its transported obstruction.
-/
theorem rejectExplicitAttemptThroughClosurePersistence
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  let target := certificate.rootedClosurePersistenceTarget history
  let terminal := certificate.finalBoundaryClosureObstructionFromPersistence
    interpretation target
  (terminal.producedAttempt attempt).rejectExplicit

/--
The implicit terminal closure boundary receives the same certified terminal
product rather than reconstructing an obstruction independently.
-/
theorem rejectImplicitAttemptThroughClosurePersistence
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    {history : RootedGeneratedHistory P}
    {interpretation : FinalClosureInterpretation P history}
    (attempt : BilateralClosureAttemptAt interpretation) : False :=
  let target := certificate.rootedClosurePersistenceTarget history
  let terminal := certificate.finalBoundaryClosureObstructionFromPersistence
    interpretation target
  (terminal.producedAttempt attempt).rejectImplicit

/--
Consume the positively stored junction and its stored separation.  The
presentation is not reread and no independent separation is reconstructed.
-/
theorem rejectTerminalAsIdentity
    {P : CircularPresentation}
    (certificate : CircularConstitutiveIdentityCertificate P)
    (identify :
      FinalJunctionCompatibility P →
        P.leftEndpoint = P.rightEndpoint) : False :=
  certificate.terminalBoundary.separated
    (identify certificate.terminalBoundary.junction)

end CircularConstitutiveIdentityCertificate

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate
#print axioms StrongPerimetralTurning.circularConstitutiveIdentityCertificate
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.closure_carry_identity
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.closure_carry_compose
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.provenance_carry_identity
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.provenance_carry_compose
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.closureAction_uniqueAt
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.provenanceAction_uniqueAt
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.closurePersistence
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.provenancePersistence
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.rootedClosurePersistence
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.rootedClosurePersistence_passage
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.RootedClosurePersistenceTarget
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.rootedClosurePersistenceTarget
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.RootedClosurePersistenceTarget.target_exact
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.finalBoundaryClosureObstructionFromPersistence
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.transported_is_produced
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.TerminalPersistenceIndex
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.TerminalPersistenceIndex.ext
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.storedIndex
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.producedIndex
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.index_is_produced
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.PersistenceIndexedBilateralClosureAttemptAt
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.PersistenceIndexedBilateralClosureAttemptAt.rejectExplicit
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.PersistenceIndexedBilateralClosureAttemptAt.rejectImplicit
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.storedAttempt
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.FinalBoundaryClosurePersistence.producedAttempt
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.rejectExplicitAttemptThroughClosurePersistence
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.rejectImplicitAttemptThroughClosurePersistence
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.rejectTerminalAsIdentity
/- AXIOM_AUDIT_END -/
