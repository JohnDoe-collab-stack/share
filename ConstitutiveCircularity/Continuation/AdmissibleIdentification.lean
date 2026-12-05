import ConstitutiveCircularity.Continuation.RepresentationSufficiency

/-!
# Contract-relative admissible identifications

Two sources are admissibly identified only through a projection that already
has exact representation authority for the fixed future contract.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures
namespace Reconstruction

universe uSource uInput uMemory uEvent uObservation uAllow

variable {Source : Type uSource} {Input : Type uInput}
  {Memory : Type uMemory} {Event : Type uEvent}
  {Observation : Type uObservation}

structure AdmissibleIdentification
    (contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
      Source Input Event Observation)
    (project : Source → Memory)
    (left right : Source) where
  sufficient : RepresentationSufficient contract project
  identified : project left = project right

namespace AdmissibleIdentification

variable
  {contract : FutureContract.{uSource, uInput, uEvent, uObservation, uAllow}
    Source Input Event Observation}
  {project : Source → Memory}
  {left middle right : Source}

def ofFiberExact
    (split : SplitProjection project)
    (fiber : ContractFiberExact contract project)
    (identified : project left = project right) :
    AdmissibleIdentification contract project left right where
  sufficient := RepresentationSufficient.compileRepresentation split fiber
  identified := identified

def fiberExactness
    (admissible : AdmissibleIdentification contract project left right) :
    ContractFiberExact contract project :=
  RepresentationSufficient.extractFiberExactness admissible.sufficient

theorem sameRealizationMemory
    (admissible : AdmissibleIdentification contract project left right) :
    admissible.sufficient.realization.project left =
      admissible.sufficient.realization.project right :=
  (admissible.sufficient.project_exact left).trans
    (admissible.identified.trans
      (admissible.sufficient.project_exact right).symm)

def allowTransport
    (admissible : AdmissibleIdentification contract project left right)
    (input : Input) :
    ExactTypeTransport (contract.Allow left input) (contract.Allow right input) :=
  admissible.sufficient.realization.allowTransportOfEqualMemory
    admissible.sameRealizationMemory input

theorem nextAgreement
    (admissible : AdmissibleIdentification contract project left right)
    (input : Input) :
    project (contract.next left input) =
      project (contract.next right input) :=
  admissible.fiberExactness.next admissible.identified input

theorem eventAgreement
    (admissible : AdmissibleIdentification contract project left right)
    (input : Input) :
    contract.event left input = contract.event right input :=
  admissible.fiberExactness.event admissible.identified input

theorem readAgreement
    (admissible : AdmissibleIdentification contract project left right) :
    contract.read left = contract.read right :=
  admissible.fiberExactness.read admissible.identified

theorem futureEquivalent
    (admissible : AdmissibleIdentification contract project left right) :
    FutureEquivalent contract left right :=
  admissible.sufficient.realization.equal_memory_same_futures
    admissible.sameRealizationMemory

theorem rejectedByFutureSeparator
    (admissible : AdmissibleIdentification contract project left right)
    (separator : FutureSeparator contract left right) : False :=
  separator.not_equivalent admissible.futureEquivalent

theorem rejectedByAdmissionWitnessSeparator
    (admissible : AdmissibleIdentification contract project left right)
    (separator : AdmissionWitnessSeparator contract left right) : False :=
  separator.incompatible (admissible.allowTransport separator.input)

theorem rejectedByExactRepresentationNecessityAt
    (admissible : AdmissibleIdentification contract project left right)
    (necessity :
      ExactRepresentationNecessityAt contract Memory left right) : False :=
  necessity admissible.sufficient.realization admissible.sameRealizationMemory

def refl
    (sufficient : RepresentationSufficient contract project)
    (source : Source) :
    AdmissibleIdentification contract project source source where
  sufficient := sufficient
  identified := rfl

def symm
    (admissible : AdmissibleIdentification contract project left right) :
    AdmissibleIdentification contract project right left where
  sufficient := admissible.sufficient
  identified := admissible.identified.symm

def trans
    (first : AdmissibleIdentification contract project left middle)
    (second : AdmissibleIdentification contract project middle right) :
    AdmissibleIdentification contract project left right where
  sufficient := first.sufficient
  identified := first.identified.trans second.identified

end AdmissibleIdentification
end Reconstruction
end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.ofFiberExact
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.fiberExactness
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.sameRealizationMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.allowTransport
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.nextAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.eventAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.readAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.futureEquivalent
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.rejectedByFutureSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.rejectedByAdmissionWitnessSeparator
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.rejectedByExactRepresentationNecessityAt
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.refl
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.symm
#print axioms ConstitutiveSearch.ContinuationSignatures.Reconstruction.AdmissibleIdentification.trans
/- AXIOM_AUDIT_END -/
