import ConstitutiveCircularity.Continuation.RepresentationSufficiency
import ConstitutiveCircularity.Runtime.DecoratedUnaryGeneration

/-!
# Quantitative authority of decoration forgetting

The same produced decorated histories admit a contract whose entire future
depends only on their undecorated production.  Fiber exactness is constructed
for transitions, events, reads and dependent admissions, then compiled into
an exact realization on `ProducedNatural`.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open ContinuationSignatures.Reconstruction

universe uLabel

/-- Only the positive request is admitted. -/
inductive UnaryRequestAdmission : Bool → Type
  | accepted : UnaryRequestAdmission true

def unaryRequestDecision : (request : Bool) →
    PSum (UnaryRequestAdmission request)
      (UnaryRequestAdmission request → False)
  | true => .inl .accepted
  | false => .inr (fun impossible => nomatch impossible)

namespace DecoratedProducedNatural

variable {Label : Type uLabel}

/-- A contract whose transitions and observations retain exactly the
undecorated produced quantity. -/
def quantityContract (canonical : CanonicalProvenance Label) :
    FutureContract (DecoratedProducedNatural Label) Bool Bool ProducedNatural where
  next source request :=
    match request with
    | true => source.extendWith canonical.value
    | false => source
  event _ request := request
  read := forgetDecoration
  Allow _ request := UnaryRequestAdmission request
  decision _ request := unaryRequestDecision request

/-- Canonical decoration is a positive section of forgetting. -/
def forgetSplit (canonical : CanonicalProvenance Label) :
    ContinuationSignatures.SplitProjection
      (forgetDecoration : DecoratedProducedNatural Label → ProducedNatural) where
  representative memory :=
    ⟨decorateCanonical canonical memory,
      forget_decorateCanonical canonical memory⟩

/-- Every field of the quantitative contract is exact on fibers of
decoration forgetting. -/
def quantityFiberExact (canonical : CanonicalProvenance Label) :
    ContractFiberExact (quantityContract canonical)
      (forgetDecoration : DecoratedProducedNatural Label → ProducedNatural) where
  next {left right} same request := by
    cases request with
    | false => exact same
    | true => exact congrArg ProducedNatural.succC same
  event := fun _ _ => rfl
  read := fun same => same
  allow := fun _ _ => ExactTypeTransport.reflexive _

/-- The undecorated produced natural has exact representation authority for
the quantitative contract. -/
def quantityRepresentation
    (canonical : CanonicalProvenance Label) :
    RepresentationSufficient (quantityContract canonical)
      (forgetDecoration : DecoratedProducedNatural Label → ProducedNatural) :=
  RepresentationSufficient.compileRepresentation
    (forgetSplit canonical) (quantityFiberExact canonical)

theorem quantity_next_true
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (quantityContract canonical).next source true =
      source.extendWith canonical.value := rfl

theorem quantity_next_false
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (quantityContract canonical).next source false = source := rfl

theorem quantity_event
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label)
    (request : Bool) :
    (quantityContract canonical).event source request = request := rfl

def quantity_admits_true
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (quantityContract canonical).Allow source true :=
  .accepted

theorem quantity_rejects_false
    (canonical : CanonicalProvenance Label)
    (source : DecoratedProducedNatural Label) :
    (quantityContract canonical).Allow source false → False :=
  fun impossible => nomatch impossible

end DecoratedProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.UnaryRequestAdmission
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.unaryRequestDecision
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantityContract
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.forgetSplit
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantityFiberExact
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantityRepresentation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantity_next_true
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantity_next_false
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantity_event
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantity_admits_true
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.quantity_rejects_false
/- AXIOM_AUDIT_END -/
