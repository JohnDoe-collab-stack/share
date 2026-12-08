import ConstitutiveCircularity.Latent.EquivalentContractAbstraction
import ConstitutiveCircularity.Latent.ProjectedContractAbstraction

/-! The common abstraction is a tagged sum; no opaque third branch exists. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}

inductive ContractAbstraction (coverage : Coverage contract) where
  | equivalent : EquivalentContractAbstraction coverage → ContractAbstraction coverage
  | projected : ProjectedContractAbstraction coverage → ContractAbstraction coverage

def ContractAbstraction.LeftMemory {coverage : Coverage contract} :
    ContractAbstraction coverage → Type u
  | .equivalent data => data.LeftMemory
  | .projected data => data.LeftMemory

def ContractAbstraction.RightMemory {coverage : Coverage contract} :
    ContractAbstraction coverage → Type u
  | .equivalent data => data.RightMemory
  | .projected data => data.RightMemory

def ContractAbstraction.ContractMemory {coverage : Coverage contract} :
    ContractAbstraction coverage → Type u
  | .equivalent data => data.RightMemory
  | .projected data => data.ContractMemory

def ContractAbstraction.leftRealization {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage) :
    ExactRealization contract abstraction.LeftMemory :=
  match abstraction with
  | .equivalent data => data.left.minimality.realization
  | .projected data => data.leftRealization

def ContractAbstraction.rightRealization {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage) :
    ExactRealization contract abstraction.RightMemory :=
  match abstraction with
  | .equivalent data => data.right.minimality.realization
  | .projected data => data.rightRealization

def ContractAbstraction.contractMinimality {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage) :
    BehavioralMinimality contract abstraction.ContractMemory :=
  match abstraction with
  | .equivalent data => data.right.minimality
  | .projected data => data.target

def ContractAbstraction.toContractLeft {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage) :
    abstraction.LeftMemory → abstraction.ContractMemory :=
  match abstraction with
  | .equivalent data => data.equivalence.forward
  | .projected data => data.leftProjection.forget

def ContractAbstraction.toContractRight {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage) :
    abstraction.RightMemory → abstraction.ContractMemory :=
  match abstraction with
  | .equivalent _ => id
  | .projected data => data.rightProjection.forget

theorem ContractAbstraction.left_project_exact {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage) (source : Source) :
    abstraction.toContractLeft (abstraction.leftRealization.project source) =
      abstraction.contractMinimality.realization.project source := by
  cases abstraction with
  | equivalent data => exact data.equivalence.project_exact source
  | projected data => exact data.leftProjection.project_exact source

theorem ContractAbstraction.right_project_exact {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage) (source : Source) :
    abstraction.toContractRight (abstraction.rightRealization.project source) =
      abstraction.contractMinimality.realization.project source := by
  cases abstraction with
  | equivalent _ => rfl
  | projected data => exact data.rightProjection.project_exact source

def ContractAbstraction.leftAdmission {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage)
    (memory : abstraction.LeftMemory) (input : Input) :
    ExactTypeTransport
      (abstraction.leftRealization.reduced.Allow memory input)
      (abstraction.contractMinimality.reduced.Allow
        (abstraction.toContractLeft memory) input) :=
  match abstraction with
  | .equivalent data => data.equivalence.admission memory input
  | .projected data => data.leftProjection.admission memory input

def ContractAbstraction.rightAdmission {coverage : Coverage contract}
    (abstraction : ContractAbstraction coverage)
    (memory : abstraction.RightMemory) (input : Input) :
    ExactTypeTransport
      (abstraction.rightRealization.reduced.Allow memory input)
      (abstraction.contractMinimality.reduced.Allow
        (abstraction.toContractRight memory) input) :=
  match abstraction with
  | .equivalent _ => ExactTypeTransport.reflexive _
  | .projected data => data.rightProjection.admission memory input

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.LeftMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.RightMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.ContractMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.leftRealization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.rightRealization
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.contractMinimality
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.toContractLeft
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.toContractRight
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.left_project_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.right_project_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.leftAdmission
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.ContractAbstraction.rightAdmission
/- AXIOM_AUDIT_END -/
