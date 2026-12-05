import ConstitutiveCircularity.Foundation.ProductiveCoalgebra

/-!
# Canonical finite demands and productive prefixes

A finite demand selects finitely many positions from each produced layer.
`stop` performs no production. `deepen` uses one finite, ordered, positive
branch spine. This custom spine keeps the dependence of every position on its
produced shape explicit.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uShape uPosition uState uReceipt

mutual
  /-- A finite state-indexed observation request. -/
  inductive FiniteObservationDemand
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      coalgebra.State → Type (max uPosition uState uReceipt)
    | stop (source : coalgebra.State) :
        FiniteObservationDemand coalgebra source
    | deepen (source : coalgebra.State)
        (branches : FiniteDemandBranches coalgebra source) :
        FiniteObservationDemand coalgebra source

  /-- A finite ordered spine of positions and dependent subdemands. -/
  inductive FiniteDemandBranches
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      coalgebra.State → Type (max uPosition uState uReceipt)
    | nil (source : coalgebra.State) : FiniteDemandBranches coalgebra source
    | cons (source : coalgebra.State)
        (position : signature.Position
          (coalgebra.produce source).1.shape)
        (demand : FiniteObservationDemand coalgebra
          ((coalgebra.produce source).1.successor position))
        (tail : FiniteDemandBranches coalgebra source) :
        FiniteDemandBranches coalgebra source
end

mutual
  /-- Strictly positive recursion weight of a demand. -/
  def FiniteObservationDemand.weight
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State} :
      FiniteObservationDemand coalgebra source → Nat
    | .stop _ => 1
    | .deepen _ branches => branches.weight + 1

  /-- Strictly positive recursion weight of a branch spine. -/
  def FiniteDemandBranches.weight
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State} : FiniteDemandBranches coalgebra source → Nat
    | .nil _ => 1
    | .cons _ _ demand tail => demand.weight + tail.weight + 1
end

mutual
  /-- Greatest structural depth of a demand. -/
  def FiniteObservationDemand.depth
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State} :
      FiniteObservationDemand coalgebra source → Nat
    | .stop _ => 0
    | .deepen _ branches => Nat.max 1 branches.depth

  /-- Greatest structural depth in a finite ordered branch spine. -/
  def FiniteDemandBranches.depth
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State} : FiniteDemandBranches coalgebra source → Nat
    | .nil _ => 0
    | .cons _ _ demand tail => Nat.max (demand.depth + 1) tail.depth
end

mutual
  /-- A canonical prefix retains one canonical root production and every
  recursively requested child. -/
  inductive ProducedPrefix
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      {source : coalgebra.State} →
        FiniteObservationDemand coalgebra source →
        Type (max uShape uPosition uState uReceipt)
    | stop (source : coalgebra.State) :
        ProducedPrefix coalgebra (.stop source)
    | deepen (source : coalgebra.State)
        (production : CanonicalProductionAt coalgebra source)
        {branches : FiniteDemandBranches coalgebra source}
        (children : ProducedPrefixBranches coalgebra branches) :
        ProducedPrefix coalgebra (.deepen source branches)

  /-- Prefixes for exactly the finite ordered spine retained by a demand. -/
  inductive ProducedPrefixBranches
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      {source : coalgebra.State} →
        FiniteDemandBranches coalgebra source →
        Type (max uShape uPosition uState uReceipt)
    | nil (source : coalgebra.State) :
        ProducedPrefixBranches coalgebra
          (FiniteDemandBranches.nil (coalgebra := coalgebra) source)
    | cons {source : coalgebra.State}
        {position : signature.Position
          (coalgebra.produce source).1.shape}
        {demand : FiniteObservationDemand coalgebra
          ((coalgebra.produce source).1.successor position)}
        {tail : FiniteDemandBranches coalgebra source}
        (head : ProducedPrefix coalgebra demand)
        (rest : ProducedPrefixBranches coalgebra tail) :
        ProducedPrefixBranches coalgebra (.cons source position demand tail)
end

mutual
  /-- Calculate the canonical prefix by structural recursion on the demand. -/
  def canonicalPrefix
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      {source : coalgebra.State} →
      (demand : FiniteObservationDemand coalgebra source) →
        ProducedPrefix coalgebra demand
    | _, .stop source => .stop source
    | _, .deepen source branches =>
        .deepen source (CanonicalProductionAt.calculate coalgebra source)
          (canonicalPrefixBranches coalgebra branches)

  /-- Calculate children in the exact order of the finite branch spine. -/
  def canonicalPrefixBranches
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      {source : coalgebra.State} →
      (branches : FiniteDemandBranches coalgebra source) →
        ProducedPrefixBranches coalgebra branches
    | source, .nil _ => .nil source
    | _, .cons _ _ demand tail =>
        .cons (canonicalPrefix coalgebra demand)
          (canonicalPrefixBranches coalgebra tail)
end

mutual
  /-- Receipt-free observations retain shapes, positions and branch order. -/
  inductive FiniteCoalgebraObservation
      (signature : PolynomialContainerSignature.{uShape, uPosition}) :
      Type (max (uShape + 1) (uPosition + 1))
    | stop
    | deepen (shape : signature.Shape)
        (branches : FiniteObservationBranches signature shape)

  /-- A finite ordered observation spine at one retained shape. -/
  inductive FiniteObservationBranches
      (signature : PolynomialContainerSignature.{uShape, uPosition}) :
      signature.Shape → Type (max (uShape + 1) (uPosition + 1))
    | nil (shape : signature.Shape) :
        FiniteObservationBranches signature shape
    | cons {shape : signature.Shape}
        (position : signature.Position shape)
        (observation : FiniteCoalgebraObservation signature)
        (tail : FiniteObservationBranches signature shape) :
        FiniteObservationBranches signature shape
end

mutual
  /-- Forget receipts and states only after consuming a produced prefix. -/
  def ProducedPrefix.observe
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State}
      {demand : FiniteObservationDemand coalgebra source} :
      ProducedPrefix coalgebra demand → FiniteCoalgebraObservation signature
    | .stop _ => .stop
    | .deepen _ production children =>
        .deepen production.layer.shape
          (ProducedPrefixBranches.observe production children)

  /-- Observe requested children after transporting each position from the
  producer's layer to the retained canonical layer. -/
  def ProducedPrefixBranches.observe
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State}
      (production : CanonicalProductionAt coalgebra source) :
      {branches : FiniteDemandBranches coalgebra source} →
      ProducedPrefixBranches coalgebra branches →
        FiniteObservationBranches signature production.layer.shape
    | .nil _, .nil _ => .nil production.layer.shape
    | .cons _ position _ _, .cons head rest =>
        let shapeExact := congrArg CoalgebraLayer.shape production.layerExact
        .cons (shapeExact.symm ▸ position) head.observe
          (ProducedPrefixBranches.observe production rest)
end

@[simp] theorem canonicalPrefix_stop
    {signature : PolynomialContainerSignature.{uShape, uPosition}}
    (coalgebra :
      ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature)
    (source : coalgebra.State) :
    canonicalPrefix coalgebra (.stop source) = .stop source :=
  rfl

mutual
  /-- Positive evidence that a demand only deepens a previously requested
  finite observation. A stopped observation may be deepened arbitrarily; an
  already opened node retains exactly its ordered positions and refines each
  child. -/
  inductive DemandRefinement
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      {source : coalgebra.State} →
      FiniteObservationDemand coalgebra source →
      FiniteObservationDemand coalgebra source →
      Type (max uPosition uState uReceipt)
    | stop {source : coalgebra.State}
        (deeper : FiniteObservationDemand coalgebra source) :
        DemandRefinement coalgebra (.stop source) deeper
    | deepen {source : coalgebra.State}
        {shallower deeper : FiniteDemandBranches coalgebra source}
        (branches : DemandBranchesRefinement coalgebra shallower deeper) :
        DemandRefinement coalgebra
          (.deepen source shallower) (.deepen source deeper)

  /-- Position-preserving refinement of an ordered finite branch spine. -/
  inductive DemandBranchesRefinement
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      (coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature) :
      {source : coalgebra.State} →
      FiniteDemandBranches coalgebra source →
      FiniteDemandBranches coalgebra source →
      Type (max uPosition uState uReceipt)
    | nil (source : coalgebra.State) :
        DemandBranchesRefinement coalgebra (.nil source) (.nil source)
    | cons {source : coalgebra.State}
        {position : signature.Position
          (coalgebra.produce source).1.shape}
        {shallowerDemand deeperDemand : FiniteObservationDemand coalgebra
          ((coalgebra.produce source).1.successor position)}
        {shallowerTail deeperTail : FiniteDemandBranches coalgebra source}
        (head : DemandRefinement coalgebra shallowerDemand deeperDemand)
        (tail : DemandBranchesRefinement coalgebra shallowerTail deeperTail) :
        DemandBranchesRefinement coalgebra
          (.cons source position shallowerDemand shallowerTail)
          (.cons source position deeperDemand deeperTail)
end

mutual
  /-- Consume a deeper prefix and retain exactly the prefix requested by the
  shallower demand. Root productions are reused; no producer is called here. -/
  def ProducedPrefix.truncate
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State}
      {shallower deeper : FiniteObservationDemand coalgebra source}
      (refinement : DemandRefinement coalgebra shallower deeper)
      (deepPrefix : ProducedPrefix coalgebra deeper) :
      ProducedPrefix coalgebra shallower :=
    match refinement, deepPrefix with
    | .stop _, _ => ProducedPrefix.stop source
    | .deepen branches, .deepen _ production children =>
        ProducedPrefix.deepen source production
          (ProducedPrefixBranches.truncate branches children)

  /-- Truncate child prefixes in the exact order certified by a branch
  refinement. -/
  def ProducedPrefixBranches.truncate
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State}
      {shallower deeper : FiniteDemandBranches coalgebra source}
      (refinement :
        DemandBranchesRefinement coalgebra shallower deeper)
      (deepPrefix : ProducedPrefixBranches coalgebra deeper) :
      ProducedPrefixBranches coalgebra shallower :=
    match refinement, deepPrefix with
    | .nil source, .nil _ => ProducedPrefixBranches.nil source
    | .cons head tail, .cons deeperHead deeperTail =>
        ProducedPrefixBranches.cons
          (ProducedPrefix.truncate head deeperHead)
          (ProducedPrefixBranches.truncate tail deeperTail)
end

mutual
  /-- Truncating a canonical deep prefix yields the canonical shallow prefix. -/
  theorem truncate_canonicalPrefix
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State}
      {shallower deeper : FiniteObservationDemand coalgebra source} :
      (refinement : DemandRefinement coalgebra shallower deeper) →
      (canonicalPrefix coalgebra deeper).truncate refinement =
        canonicalPrefix coalgebra shallower
    | DemandRefinement.stop _ => rfl
    | DemandRefinement.deepen branches => by
        change ProducedPrefix.deepen _ _
            (ProducedPrefixBranches.truncate branches
              (canonicalPrefixBranches coalgebra _)) =
          ProducedPrefix.deepen _ _ (canonicalPrefixBranches coalgebra _)
        rw [truncateBranches_canonicalPrefixBranches branches]

  /-- Branchwise canonicality of truncation. -/
  theorem truncateBranches_canonicalPrefixBranches
      {signature : PolynomialContainerSignature.{uShape, uPosition}}
      {coalgebra :
        ProductiveCoalgebra.{uShape, uPosition, uState, uReceipt} signature}
      {source : coalgebra.State}
      {shallower deeper : FiniteDemandBranches coalgebra source} :
      (refinement :
        DemandBranchesRefinement coalgebra shallower deeper) →
      ProducedPrefixBranches.truncate refinement
          (canonicalPrefixBranches coalgebra deeper) =
        canonicalPrefixBranches coalgebra shallower
    | DemandBranchesRefinement.nil _ => rfl
    | DemandBranchesRefinement.cons head tail => by
        change ProducedPrefixBranches.cons
            (ProducedPrefix.truncate head (canonicalPrefix coalgebra _))
            (ProducedPrefixBranches.truncate tail
              (canonicalPrefixBranches coalgebra _)) =
          ProducedPrefixBranches.cons (canonicalPrefix coalgebra _)
            (canonicalPrefixBranches coalgebra _)
        rw [truncate_canonicalPrefix head,
          truncateBranches_canonicalPrefixBranches tail]
end

end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteObservationDemand
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteDemandBranches
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteObservationDemand.depth
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteDemandBranches.depth
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteObservationDemand.weight
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteDemandBranches.weight
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedPrefix
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedPrefixBranches
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.canonicalPrefix
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.canonicalPrefixBranches
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteCoalgebraObservation
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteObservationBranches
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedPrefix.observe
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedPrefixBranches.observe
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.canonicalPrefix_stop
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DemandRefinement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DemandBranchesRefinement
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedPrefix.truncate
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedPrefixBranches.truncate
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.truncate_canonicalPrefix
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.truncateBranches_canonicalPrefixBranches
/- AXIOM_AUDIT_END -/
