import ConstitutiveCircularity.Foundation.CanonicalProductivePrefix

/-!
# Proof-relevant bisimulation of productive coalgebras

Every bisimulation step consumes two named canonical productions, retains their
exact receipts and relates all transported successors.  Identity, reversal and
composition are constructive.  Composition calculates the middle production
once and supplies that same value to both component steps.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uShape uPosition
  uLeft uMiddle uRight
  uLeftReceipt uMiddleReceipt uRightReceipt
  uRelation uSecondRelation

namespace DependentPositionTransport

/-- Transporting backward and then forward along the same shape equality
returns the received dependent position. -/
theorem reverseForward
    {Shape : Type uShape}
    (Position : Shape → Type uPosition)
    {leftShape rightShape : Shape}
    (shapeExact : leftShape = rightShape)
    (position : Position rightShape) :
    shapeExact ▸ (shapeExact.symm ▸ position) = position := by
  cases shapeExact
  rfl

/-- Two successive dependent transports agree with transport along the
composed equality. -/
theorem composition
    {Shape : Type uShape}
    (Position : Shape → Type uPosition)
    {firstShape middleShape lastShape : Shape}
    (firstExact : firstShape = middleShape)
    (secondExact : middleShape = lastShape)
    (position : Position firstShape) :
    secondExact ▸ (firstExact ▸ position) =
      (firstExact.trans secondExact) ▸ position := by
  cases firstExact
  cases secondExact
  rfl

end DependentPositionTransport

/-- Proof-relevant identity, kept in `Type` rather than collapsed into `Prop`. -/
structure StateIdentity (State : Type uLeft) (left right : State) : Type uLeft where
  exact : left = right

set_option linter.checkUnivs false in
/-- The exact layer evidence produced by one bisimulation step. -/
structure BisimulationLayerStep
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature}
    {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature}
    (Relation : left.State → right.State → Type uRelation)
    {leftState : left.State}
    {rightState : right.State}
    (leftProduction : CanonicalProductionAt left leftState)
    (rightProduction : CanonicalProductionAt right rightState) where
  leftReceipt : left.Produced leftState leftProduction.layer
  leftReceiptExact : leftReceipt = leftProduction.receipt
  rightReceipt : right.Produced rightState rightProduction.layer
  rightReceiptExact : rightReceipt = rightProduction.receipt
  shapeExact : leftProduction.layer.shape = rightProduction.layer.shape
  successorRelated :
    (position : signature.Position leftProduction.layer.shape) →
      Relation (leftProduction.layer.successor position)
        (rightProduction.layer.successor (shapeExact ▸ position))

set_option linter.checkUnivs false in
/-- A proof-relevant bisimulation consumes canonical productions at each pair
of related states. -/
structure ProofRelevantBisimulation
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    (left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature)
    (right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature) where
  Relation : left.State → right.State → Type uRelation
  step : {leftState : left.State} → {rightState : right.State} →
    Relation leftState rightState →
    (leftProduction : CanonicalProductionAt left leftState) →
    (rightProduction : CanonicalProductionAt right rightState) →
      BisimulationLayerStep Relation leftProduction rightProduction

namespace BisimulationLayerStep

/-- Reverse one layer step without choosing any new state or receipt. -/
def reverse
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature}
    {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature}
    {Relation : left.State → right.State → Type uRelation}
    {leftState : left.State}
    {rightState : right.State}
    {leftProduction : CanonicalProductionAt left leftState}
    {rightProduction : CanonicalProductionAt right rightState}
    (layerStep :
      BisimulationLayerStep Relation leftProduction rightProduction) :
    BisimulationLayerStep (fun rightValue leftValue =>
      Relation leftValue rightValue) rightProduction leftProduction :=
  { leftReceipt := layerStep.rightReceipt
    leftReceiptExact := layerStep.rightReceiptExact
    rightReceipt := layerStep.leftReceipt
    rightReceiptExact := layerStep.leftReceiptExact
    shapeExact := layerStep.shapeExact.symm
    successorRelated := fun position =>
      let originalPosition := layerStep.shapeExact.symm ▸ position
      let witness := layerStep.successorRelated originalPosition
      have positionExact :
          layerStep.shapeExact ▸ originalPosition = position := by
        exact DependentPositionTransport.reverseForward
          signature.Position layerStep.shapeExact position
      have stateExact :
          rightProduction.layer.successor
              (layerStep.shapeExact ▸ originalPosition) =
            rightProduction.layer.successor position :=
        congrArg rightProduction.layer.successor positionExact
      _root_.cast
        (congrArg
          (fun state => Relation
            (leftProduction.layer.successor originalPosition) state)
          stateExact)
        witness }

/-- Compose two layer steps over one explicitly shared middle production. -/
def compose
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature}
    {middle : ProductiveCoalgebra.{uShape, uPosition, uMiddle, uMiddleReceipt}
      signature}
    {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature}
    {FirstRelation : left.State → middle.State → Type uRelation}
    {SecondRelation : middle.State → right.State → Type uSecondRelation}
    {leftState : left.State}
    {middleState : middle.State}
    {rightState : right.State}
    {leftProduction : CanonicalProductionAt left leftState}
    {middleProduction : CanonicalProductionAt middle middleState}
    {rightProduction : CanonicalProductionAt right rightState}
    (firstStep : BisimulationLayerStep FirstRelation
      leftProduction middleProduction)
    (secondStep : BisimulationLayerStep SecondRelation
      middleProduction rightProduction) :
    BisimulationLayerStep
      (fun leftValue rightValue =>
        Σ middleValue : middle.State,
          FirstRelation leftValue middleValue ×
            SecondRelation middleValue rightValue)
      leftProduction rightProduction :=
  { leftReceipt := firstStep.leftReceipt
    leftReceiptExact := firstStep.leftReceiptExact
    rightReceipt := secondStep.rightReceipt
    rightReceiptExact := secondStep.rightReceiptExact
    shapeExact := firstStep.shapeExact.trans secondStep.shapeExact
    successorRelated := fun position =>
      let middlePosition := firstStep.shapeExact ▸ position
      let firstWitness := firstStep.successorRelated position
      let secondWitness := secondStep.successorRelated middlePosition
      have positionExact :
          secondStep.shapeExact ▸ middlePosition =
            (firstStep.shapeExact.trans secondStep.shapeExact) ▸ position := by
        exact DependentPositionTransport.composition signature.Position
          firstStep.shapeExact secondStep.shapeExact position
      have stateExact :
          rightProduction.layer.successor
              (secondStep.shapeExact ▸ middlePosition) =
            rightProduction.layer.successor
              ((firstStep.shapeExact.trans secondStep.shapeExact) ▸ position) :=
        congrArg rightProduction.layer.successor positionExact
      ⟨middleProduction.layer.successor middlePosition,
        firstWitness,
        _root_.cast
          (congrArg
            (fun state => SecondRelation
              (middleProduction.layer.successor middlePosition) state)
            stateExact)
          secondWitness⟩ }

end BisimulationLayerStep

namespace ProofRelevantBisimulation

/-- Identity bisimulation, with canonical productions identified through their
exact returns to the one stored producer. -/
def identity
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    (coalgebra :
      ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt} signature) :
    ProofRelevantBisimulation coalgebra coalgebra where
  Relation := StateIdentity coalgebra.State
  step := by
    intro leftState rightState related leftProduction rightProduction
    cases related.exact
    have layerExact : leftProduction.layer = rightProduction.layer :=
      congrArg Sigma.fst
        (leftProduction.exact.trans rightProduction.exact.symm)
    exact
      { leftReceipt := leftProduction.receipt
        leftReceiptExact := rfl
        rightReceipt := rightProduction.receipt
        rightReceiptExact := rfl
        shapeExact := congrArg CoalgebraLayer.shape layerExact
        successorRelated := fun position =>
          ⟨CoalgebraLayer.successorExactOfLayerExact layerExact position⟩ }

/-- Reverse a bisimulation pointwise. -/
def reverse
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature}
    {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature}
    (bisimulation : ProofRelevantBisimulation left right) :
    ProofRelevantBisimulation right left where
  Relation := fun rightValue leftValue =>
    bisimulation.Relation leftValue rightValue
  step := fun related rightProduction leftProduction =>
    (bisimulation.step related leftProduction rightProduction).reverse

/-- Compose bisimulations using a positively supplied middle state and the one
canonical middle production shared by both layer steps. -/
def compose
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature}
    {middle : ProductiveCoalgebra.{uShape, uPosition, uMiddle, uMiddleReceipt}
      signature}
    {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature}
    (first : ProofRelevantBisimulation.{uShape, uPosition,
      uLeft, uMiddle, uLeftReceipt, uMiddleReceipt, uRelation} left middle)
    (second : ProofRelevantBisimulation.{uShape, uPosition,
      uMiddle, uRight, uMiddleReceipt, uRightReceipt, uSecondRelation}
      middle right) :
    ProofRelevantBisimulation left right where
  Relation := fun leftValue rightValue =>
    Σ middleValue : middle.State,
      first.Relation leftValue middleValue ×
        second.Relation middleValue rightValue
  step := by
    intro leftState rightState related leftProduction rightProduction
    let middleProduction :=
      CanonicalProductionAt.calculate middle related.1
    exact BisimulationLayerStep.compose
      (first.step related.2.1 leftProduction middleProduction)
      (second.step related.2.2 middleProduction rightProduction)

mutual
  /-- Transport a finite demand along a received proof-relevant relation. -/
  def transportDemand
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
        signature}
      {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
        signature}
      (bisimulation : ProofRelevantBisimulation left right)
      {leftState : left.State}
      {rightState : right.State}
      (related : bisimulation.Relation leftState rightState)
      (demand : FiniteObservationDemand left leftState) :
      FiniteObservationDemand right rightState :=
    match demand with
    | .stop _ => .stop rightState
    | .deepen _ branches =>
        let leftProduction :=
          CanonicalProductionAt.calculate left leftState
        let rightProduction :=
          CanonicalProductionAt.calculate right rightState
        let layerStep := bisimulation.step related
          leftProduction rightProduction
        .deepen rightState
          (transportDemandBranches bisimulation related
            layerStep.shapeExact layerStep.successorRelated branches)

  /-- Transport every branch in its received order, using the successor
  witness produced by the same root layer step. -/
  def transportDemandBranches
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
        signature}
      {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
        signature}
      (bisimulation : ProofRelevantBisimulation left right)
      {leftState : left.State}
      {rightState : right.State}
      (related : bisimulation.Relation leftState rightState)
      (shapeExact :
        (left.produce leftState).1.shape =
          (right.produce rightState).1.shape)
      (successorRelated :
        (position : signature.Position (left.produce leftState).1.shape) →
          bisimulation.Relation
            ((left.produce leftState).1.successor position)
            ((right.produce rightState).1.successor
              (shapeExact ▸ position)))
      (branches : FiniteDemandBranches left leftState) :
      FiniteDemandBranches right rightState :=
    match branches with
    | .nil _ => .nil rightState
    | .cons _ position demand tail =>
        .cons rightState (shapeExact ▸ position)
          (transportDemand bisimulation
            (successorRelated position) demand)
          (transportDemandBranches bisimulation related shapeExact
            successorRelated tail)
end

mutual
  /-- Transport positive evidence that one finite demand deepens another. -/
  def transportDemandRefinement
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
        signature}
      {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
        signature}
      (bisimulation : ProofRelevantBisimulation left right)
      {leftState : left.State}
      {rightState : right.State}
      (related : bisimulation.Relation leftState rightState)
      {shallower deeper : FiniteObservationDemand left leftState}
      (refinement : DemandRefinement left shallower deeper) :
      DemandRefinement right
        (bisimulation.transportDemand related shallower)
        (bisimulation.transportDemand related deeper) :=
    match refinement with
    | .stop deeperDemand =>
        DemandRefinement.stop
          (bisimulation.transportDemand related deeperDemand)
    | .deepen branches =>
        let leftProduction :=
          CanonicalProductionAt.calculate left leftState
        let rightProduction :=
          CanonicalProductionAt.calculate right rightState
        let layerStep := bisimulation.step related
          leftProduction rightProduction
        DemandRefinement.deepen
          (transportDemandBranchesRefinement bisimulation related
            layerStep.shapeExact layerStep.successorRelated branches)

  /-- Transport branchwise refinement with the same root successor witnesses
  used by `transportDemandBranches`. -/
  def transportDemandBranchesRefinement
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
        signature}
      {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
        signature}
      (bisimulation : ProofRelevantBisimulation left right)
      {leftState : left.State}
      {rightState : right.State}
      (related : bisimulation.Relation leftState rightState)
      (shapeExact :
        (left.produce leftState).1.shape =
          (right.produce rightState).1.shape)
      (successorRelated :
        (position : signature.Position (left.produce leftState).1.shape) →
          bisimulation.Relation
            ((left.produce leftState).1.successor position)
            ((right.produce rightState).1.successor
              (shapeExact ▸ position)))
      {shallower deeper : FiniteDemandBranches left leftState}
      (refinement : DemandBranchesRefinement left shallower deeper) :
      DemandBranchesRefinement right
        (bisimulation.transportDemandBranches related shapeExact
          successorRelated shallower)
        (bisimulation.transportDemandBranches related shapeExact
          successorRelated deeper) :=
    match refinement with
    | .nil _ => DemandBranchesRefinement.nil rightState
    | .cons head tail =>
        DemandBranchesRefinement.cons
          (transportDemandRefinement bisimulation
            (successorRelated _) head)
          (transportDemandBranchesRefinement bisimulation related
            shapeExact successorRelated tail)
end

end ProofRelevantBisimulation

mutual
  /-- Proof-relevant agreement of two finite observations. Shapes are related
  by the exact equality produced at the corresponding bisimulation step. -/
  inductive FiniteObservationAgreement
      (signature : PolynomialContainerSignature.{uShape, uPosition}) :
      FiniteCoalgebraObservation signature →
      FiniteCoalgebraObservation signature →
      Type (max (uShape + 1) (uPosition + 1))
    | stop : FiniteObservationAgreement signature .stop .stop
    | deepen {leftShape rightShape : signature.Shape}
        {leftBranches : FiniteObservationBranches signature leftShape}
        {rightBranches : FiniteObservationBranches signature rightShape}
        (shapeExact : leftShape = rightShape)
        (branches : FiniteObservationBranchesAgreement signature shapeExact
          leftBranches rightBranches) :
        FiniteObservationAgreement signature
          (.deepen leftShape leftBranches)
          (.deepen rightShape rightBranches)

  /-- Ordered agreement of observed branches. The right position is exactly
  the dependent transport of the received left position. -/
  inductive FiniteObservationBranchesAgreement
      (signature : PolynomialContainerSignature.{uShape, uPosition}) :
      {leftShape rightShape : signature.Shape} →
      leftShape = rightShape →
      FiniteObservationBranches signature leftShape →
      FiniteObservationBranches signature rightShape →
      Type (max (uShape + 1) (uPosition + 1))
    | nil {leftShape rightShape : signature.Shape}
        (shapeExact : leftShape = rightShape) :
        FiniteObservationBranchesAgreement signature shapeExact
          (.nil leftShape) (.nil rightShape)
    | cons {leftShape rightShape : signature.Shape}
        {shapeExact : leftShape = rightShape}
        (position : signature.Position leftShape)
        {leftObservation rightObservation :
          FiniteCoalgebraObservation signature}
        {leftTail : FiniteObservationBranches signature leftShape}
        {rightTail : FiniteObservationBranches signature rightShape}
        (head : FiniteObservationAgreement signature
          leftObservation rightObservation)
        (tail : FiniteObservationBranchesAgreement signature shapeExact
          leftTail rightTail) :
        FiniteObservationBranchesAgreement signature shapeExact
          (.cons position leftObservation leftTail)
          (.cons (shapeExact ▸ position) rightObservation rightTail)
end

namespace ProofRelevantBisimulation

mutual
  /-- Canonical observations agree after transporting their finite demand
  along the same proof-relevant bisimulation witness. -/
  def canonicalObservationAgreement
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
        signature}
      {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
        signature}
      (bisimulation : ProofRelevantBisimulation left right)
      {leftState : left.State}
      {rightState : right.State}
      (related : bisimulation.Relation leftState rightState)
      (demand : FiniteObservationDemand left leftState) :
      FiniteObservationAgreement signature
        (canonicalPrefix left demand).observe
        (canonicalPrefix right
          (bisimulation.transportDemand related demand)).observe :=
    match demand with
    | .stop _ => FiniteObservationAgreement.stop
    | .deepen _ branches =>
        let leftProduction :=
          CanonicalProductionAt.calculate left leftState
        let rightProduction :=
          CanonicalProductionAt.calculate right rightState
        let layerStep := bisimulation.step related
          leftProduction rightProduction
        FiniteObservationAgreement.deepen layerStep.shapeExact
          (canonicalObservationBranchesAgreement bisimulation related
            layerStep.shapeExact layerStep.successorRelated branches)

  /-- Branchwise agreement uses exactly the successor witnesses returned by
  the same canonical root step. -/
  def canonicalObservationBranchesAgreement
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
        signature}
      {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
        signature}
      (bisimulation : ProofRelevantBisimulation left right)
      {leftState : left.State}
      {rightState : right.State}
      (related : bisimulation.Relation leftState rightState)
      (shapeExact :
        (left.produce leftState).1.shape =
          (right.produce rightState).1.shape)
      (successorRelated :
        (position : signature.Position (left.produce leftState).1.shape) →
          bisimulation.Relation
            ((left.produce leftState).1.successor position)
            ((right.produce rightState).1.successor
              (shapeExact ▸ position)))
      (branches : FiniteDemandBranches left leftState) :
      FiniteObservationBranchesAgreement signature shapeExact
        (ProducedPrefixBranches.observe
          (CanonicalProductionAt.calculate left leftState)
          (canonicalPrefixBranches left branches))
        (ProducedPrefixBranches.observe
          (CanonicalProductionAt.calculate right rightState)
          (canonicalPrefixBranches right
            (bisimulation.transportDemandBranches related shapeExact
              successorRelated branches))) :=
    match branches with
    | .nil _ => FiniteObservationBranchesAgreement.nil shapeExact
    | .cons _ position demand tail =>
        FiniteObservationBranchesAgreement.cons position
          (canonicalObservationAgreement bisimulation
            (successorRelated position) demand)
          (canonicalObservationBranchesAgreement bisimulation related
            shapeExact successorRelated tail)
end

/-- A positively transported canonical prefix retains its transported demand,
its produced right prefix and the proof-relevant agreement of observations. -/
abbrev TransportedCanonicalPrefix
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature}
    {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature}
    (bisimulation : ProofRelevantBisimulation left right)
    {leftState : left.State}
    {rightState : right.State}
    (related : bisimulation.Relation leftState rightState)
    (demand : FiniteObservationDemand left leftState) :=
  Σ rightPrefix : ProducedPrefix right
      (bisimulation.transportDemand related demand),
    FiniteObservationAgreement signature
      (canonicalPrefix left demand).observe rightPrefix.observe

/-- Construct the transported canonical prefix from the local bisimulation
steps used to transport its finite demand. -/
def transportCanonicalPrefix
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    {left : ProductiveCoalgebra.{uShape, uPosition, uLeft, uLeftReceipt}
      signature}
    {right : ProductiveCoalgebra.{uShape, uPosition, uRight, uRightReceipt}
      signature}
    (bisimulation : ProofRelevantBisimulation left right)
    {leftState : left.State}
    {rightState : right.State}
    (related : bisimulation.Relation leftState rightState)
    (demand : FiniteObservationDemand left leftState) :
    TransportedCanonicalPrefix bisimulation related demand :=
  let rightDemand := bisimulation.transportDemand related demand
  let rightPrefix := canonicalPrefix right rightDemand
  ⟨rightPrefix,
    canonicalObservationAgreement bisimulation related demand⟩

end ProofRelevantBisimulation
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.StateIdentity
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DependentPositionTransport.reverseForward
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DependentPositionTransport.composition
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.BisimulationLayerStep
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.BisimulationLayerStep.reverse
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.BisimulationLayerStep.compose
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.identity
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.reverse
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.compose
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.transportDemand
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.transportDemandBranches
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteObservationAgreement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteObservationBranchesAgreement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.canonicalObservationAgreement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.canonicalObservationBranchesAgreement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.transportDemandRefinement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.transportDemandBranchesRefinement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.TransportedCanonicalPrefix
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProofRelevantBisimulation.transportCanonicalPrefix
/- AXIOM_AUDIT_END -/
