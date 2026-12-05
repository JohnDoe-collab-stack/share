/-!
# Dependent polynomial containers

A container receives its shapes and every shape's positions positively.  A
coalgebra layer retains one shape and exactly one successor for each of its
positions.  Mapping and its laws are pointwise: no function extensionality is
required.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uShape uPosition uLeft uRight uLast uRelation

set_option linter.checkUnivs false in
/-- A dependent polynomial signature.  Position types may be infinite. -/
structure PolynomialContainerSignature where
  Shape : Type uShape
  Position : Shape → Type uPosition

set_option linter.checkUnivs false in
/-- One produced layer over a received state carrier. -/
structure CoalgebraLayer
    (signature : PolynomialContainerSignature.{uShape, uPosition})
    (State : Type uLeft) where
  shape : signature.Shape
  successor : signature.Position shape → State

namespace CoalgebraLayer

set_option linter.checkUnivs false in
/-- Pointwise, proof-relevant agreement between two layers. -/
structure Related
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {LeftState : Type uLeft}
    {RightState : Type uRight}
    (Relation : LeftState → RightState → Sort uRelation)
    (left : CoalgebraLayer signature LeftState)
    (right : CoalgebraLayer signature RightState) where
  shapeExact : left.shape = right.shape
  successorRelated :
    (position : signature.Position left.shape) →
      Relation (left.successor position)
        (right.successor (shapeExact ▸ position))

/-- Map only the successor carrier, retaining the produced shape. -/
def map
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {Source : Type uLeft}
    {Target : Type uRight}
    (transform : Source → Target)
    (layer : CoalgebraLayer signature Source) :
    CoalgebraLayer signature Target where
  shape := layer.shape
  successor := fun position => transform (layer.successor position)

/-- Mapping by the identity agrees pointwise with the received layer. -/
def mapIdentity
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {State : Type uLeft}
    (layer : CoalgebraLayer signature State) :
    Related Eq (map (fun state => state) layer) layer where
  shapeExact := rfl
  successorRelated := fun _ => rfl

/-- Successive maps agree pointwise with their calculated composition. -/
def mapComposition
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {First : Type uLeft}
    {Middle : Type uRight}
    {Last : Type uLast}
    (first : First → Middle)
    (second : Middle → Last)
    (layer : CoalgebraLayer signature First) :
    Related Eq (map second (map first layer))
      (map (fun value => second (first value)) layer) where
  shapeExact := rfl
  successorRelated := fun _ => rfl

/-- Equality of complete layers determines equality of each dependently
transported successor without function extensionality. -/
theorem successorExactOfLayerExact
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {State : Type uLeft}
    {left right : CoalgebraLayer signature State}
    (layerExact : left = right)
    (position : signature.Position left.shape) :
    left.successor position =
      right.successor
        ((congrArg CoalgebraLayer.shape layerExact) ▸ position) := by
  cases layerExact
  rfl

end CoalgebraLayer
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PolynomialContainerSignature
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CoalgebraLayer
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CoalgebraLayer.Related
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CoalgebraLayer.map
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CoalgebraLayer.mapIdentity
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CoalgebraLayer.mapComposition
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CoalgebraLayer.successorExactOfLayerExact
/- AXIOM_AUDIT_END -/
