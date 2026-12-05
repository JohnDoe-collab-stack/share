import ConstitutiveCircularity.Foundation.ClosedTarskiTower
import ConstitutiveCircularity.Theory.Reconstruction.Universe.Model.EnvironmentAlgebra

/-!
# Receipt-indexed access to a produced closed Tarski tower

The layer at a raw level is available only after consuming its structural
boundedness receipt.  Stage and edge packages are occurrences in the exact
received tower, rather than an independently reconstructed table.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe uCode uElement

namespace TowerLevelWithin

/-- Preserve an already produced level when the ambient tower grows once. -/
def weakenHeight :
    {level : TowerLevel} → {height : Nat} →
      TowerLevelWithin level height → TowerLevelWithin level (height + 1)
  | .base, _, _ => .base
  | .next _, _, .next prior => .next (weakenHeight prior)

/-- A received successor-level receipt also locates its lower endpoint in the
same ambient tower. -/
def lowerInSameTower :
    {lower : TowerLevel} → {height : Nat} →
      TowerLevelWithin (.next lower) height → TowerLevelWithin lower height
  | _, _, .next prior => weakenHeight prior

end TowerLevelWithin

set_option linter.checkUnivs false

structure IndexedClosedTarskiTower
    {base : ReconstructibleTheory}
    (signature : K1uSignature base) :
    Type (max (uCode + 1) (uElement + 1)) where
  topLayer : TarskiLayer.{uCode, uElement} signature.towerHeight
  tower : FiniteClosedTarskiTower signature.towerHeight topLayer
  layer : (level : TowerLevel) →
    TowerLevelWithin level signature.towerHeight →
      TarskiLayer.{uCode, uElement} level.toNat
  stageOccurrence :
    (level : TowerLevel) →
    (receipt : TowerLevelWithin level signature.towerHeight) →
      FiniteClosedTarskiStageOccurrence tower (layer level receipt)
  edgeOccurrence :
    (lower : TowerLevel) →
    (receipt : TowerLevelWithin (.next lower) signature.towerHeight) →
      FiniteClosedTarskiEdgeOccurrence tower
        (layer lower receipt.lowerInSameTower)
        (layer (.next lower) receipt)

set_option linter.checkUnivs true

namespace IndexedClosedTarskiTower

def closure
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    (indexed : IndexedClosedTarskiTower.{uCode, uElement} signature)
    (level : TowerLevel)
    (receipt : TowerLevelWithin level signature.towerHeight) :
    TarskiBasicClosure (indexed.layer level receipt) :=
  (indexed.stageOccurrence level receipt).closure

def successor
    {base : ReconstructibleTheory}
    {signature : K1uSignature base}
    (indexed : IndexedClosedTarskiTower.{uCode, uElement} signature)
    (lower : TowerLevel)
    (receipt : TowerLevelWithin (.next lower) signature.towerHeight) :
    ExactTarskiSuccessor
      (indexed.layer lower receipt.lowerInSameTower)
      (indexed.layer (.next lower) receipt) :=
  (indexed.edgeOccurrence lower receipt).successor

end IndexedClosedTarskiTower

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevelWithin.weakenHeight
#print axioms ConstitutiveSearch.TheoryReconstruction.TowerLevelWithin.lowerInSameTower
#print axioms ConstitutiveSearch.TheoryReconstruction.IndexedClosedTarskiTower
#print axioms ConstitutiveSearch.TheoryReconstruction.IndexedClosedTarskiTower.closure
#print axioms ConstitutiveSearch.TheoryReconstruction.IndexedClosedTarskiTower.successor
/- AXIOM_AUDIT_END -/
