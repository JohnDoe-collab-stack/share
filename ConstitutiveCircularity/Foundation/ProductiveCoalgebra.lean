import ConstitutiveCircularity.Foundation.PolynomialContainer

/-!
# Local proof-relevant coalgebra production

Productivity is supplied by one local producer.  Every call returns the layer
and its receipt in the same dependent pair.  `CanonicalProductionAt` names one
executed result so downstream constructions can share it without rebuilding a
parallel layer or receipt.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uShape uPosition uState uReceipt

set_option linter.checkUnivs false in
/-- A coalgebra whose next layer is positively produced at every state. -/
structure ProductiveCoalgebra
    (signature : PolynomialContainerSignature.{uShape, uPosition}) where
  State : Type uState
  Produced : State → CoalgebraLayer signature State → Type uReceipt
  produce : (source : State) →
    Σ layer : CoalgebraLayer signature State, Produced source layer

namespace ProductiveCoalgebra

/-- The dependent type of one layer and its retained production receipt. -/
abbrev ProductionAt
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    (coalgebra : ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt}
      signature)
    (source : coalgebra.State) :=
  Σ layer : CoalgebraLayer signature coalgebra.State,
    coalgebra.Produced source layer

end ProductiveCoalgebra

set_option linter.checkUnivs false in
/-- A named production proven to be the result of the stored producer. -/
structure CanonicalProductionAt
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    (coalgebra : ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt}
      signature)
    (source : coalgebra.State) where
  production : coalgebra.ProductionAt source
  exact : production = coalgebra.produce source

namespace CanonicalProductionAt

/-- Execute and retain the unique producer used by downstream clients. -/
def calculate
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    (coalgebra : ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt}
      signature)
    (source : coalgebra.State) : CanonicalProductionAt coalgebra source :=
  let production := coalgebra.produce source
  { production := production
    exact := rfl }

/-- The layer retained in the canonical dependent pair. -/
def layer
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {coalgebra : ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt}
      signature}
    {source : coalgebra.State}
    (production : CanonicalProductionAt coalgebra source) :
    CoalgebraLayer signature coalgebra.State :=
  production.production.1

/-- The receipt retained next to the canonical layer. -/
def receipt
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {coalgebra : ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt}
      signature}
    {source : coalgebra.State}
    (production : CanonicalProductionAt coalgebra source) :
    coalgebra.Produced source production.layer :=
  production.production.2

/-- The retained layer is exactly the layer returned by the stored producer. -/
theorem layerExact
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {coalgebra : ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt}
      signature}
    {source : coalgebra.State}
    (production : CanonicalProductionAt coalgebra source) :
    production.layer = (coalgebra.produce source).1 :=
  congrArg Sigma.fst production.exact

@[simp] theorem calculate_production
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    (coalgebra : ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt}
      signature)
    (source : coalgebra.State) :
    (calculate coalgebra source).production = coalgebra.produce source :=
  rfl

end CanonicalProductionAt
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProductiveCoalgebra
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProductiveCoalgebra.ProductionAt
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalProductionAt
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalProductionAt.calculate
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalProductionAt.layer
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalProductionAt.receipt
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalProductionAt.layerExact
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalProductionAt.calculate_production
/- AXIOM_AUDIT_END -/
