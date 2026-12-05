import ConstitutiveCircularity.Foundation.ExactFiniteCarrierPresentation
import ConstitutiveCircularity.Continuation.FiniteMemoryPresentation

/-!
# Exact bridge between finite carrier and finite memory presentations

The two existing positive presentation interfaces carry the same executable
data.  These conversions expose that agreement pointwise without asserting a
global equality between structures containing proof fields.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ContinuationSignatures

open ConstitutiveReconstruction

universe u

def finiteMemoryOfCarrier
    {Carrier : Type u}
    (presentation : ExactFiniteCarrierPresentation Carrier) :
    FiniteMemoryPresentation Carrier where
  decEq := presentation.decEq
  values := presentation.values
  complete := presentation.complete
  nodup := presentation.nodup

def finiteCarrierOfMemory
    {Memory : Type u}
    (presentation : FiniteMemoryPresentation Memory) :
    ExactFiniteCarrierPresentation Memory where
  decEq := presentation.decEq
  values := presentation.values
  complete := presentation.complete
  nodup := presentation.nodup

@[simp] theorem finiteMemoryOfCarrier_values
    {Carrier : Type u}
    (presentation : ExactFiniteCarrierPresentation Carrier) :
    (finiteMemoryOfCarrier presentation).values = presentation.values :=
  rfl

@[simp] theorem finiteCarrierOfMemory_values
    {Memory : Type u}
    (presentation : FiniteMemoryPresentation Memory) :
    (finiteCarrierOfMemory presentation).values = presentation.values :=
  rfl

theorem finiteMemoryOfCarrier_complete
    {Carrier : Type u}
    (presentation : ExactFiniteCarrierPresentation Carrier)
    (value : Carrier) :
    value ∈ (finiteMemoryOfCarrier presentation).values :=
  presentation.complete value

theorem finiteCarrierOfMemory_complete
    {Memory : Type u}
    (presentation : FiniteMemoryPresentation Memory)
    (value : Memory) :
    value ∈ (finiteCarrierOfMemory presentation).values :=
  presentation.complete value

theorem finiteMemoryOfCarrier_width
    {Carrier : Type u}
    (presentation : ExactFiniteCarrierPresentation Carrier) :
    (finiteMemoryOfCarrier presentation).values.length =
      presentation.cardinality :=
  rfl

theorem finiteCarrierOfMemory_width
    {Memory : Type u}
    (presentation : FiniteMemoryPresentation Memory) :
    (finiteCarrierOfMemory presentation).cardinality =
      presentation.values.length :=
  rfl

end ContinuationSignatures
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteMemoryOfCarrier
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteCarrierOfMemory
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteMemoryOfCarrier_values
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteCarrierOfMemory_values
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteMemoryOfCarrier_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteCarrierOfMemory_complete
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteMemoryOfCarrier_width
#print axioms ConstitutiveSearch.ContinuationSignatures.finiteCarrierOfMemory_width
/- AXIOM_AUDIT_END -/
