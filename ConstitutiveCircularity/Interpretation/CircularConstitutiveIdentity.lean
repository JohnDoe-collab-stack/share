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
#print axioms StrongPerimetralTurning.CircularConstitutiveIdentityCertificate.rejectTerminalAsIdentity
/- AXIOM_AUDIT_END -/
