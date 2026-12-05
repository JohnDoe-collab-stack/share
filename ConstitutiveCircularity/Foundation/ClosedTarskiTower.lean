import ConstitutiveCircularity.Foundation.TarskiUniverse

/-!
# Finite closed Tarski towers

A closed tower retains the basic closure of every produced layer and the
exact successor which produced every adjacent edge.  Stage and edge
occurrences are positive receipts into that retained production history; no
level comparison or reconstruction of a layer is used.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uCode uElement

/-- The four basic closure certificates retained by one Tarski layer. -/
structure TarskiBasicClosure
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) where
  emptyUnit : TarskiEmptyUnitClosure layer
  sum : TarskiSumClosure layer
  piSigma : TarskiPiSigmaClosure layer
  identity : TarskiIdentityClosure layer

set_option linter.checkUnivs false

/-- A finite tower which retains closure and an exact successor at every
production step. -/
inductive FiniteClosedTarskiTower :
    (height : Nat) → TarskiLayer.{uCode, uElement} height →
      Type (max (uCode + 1) (uElement + 1))
  | base
      (layer : TarskiLayer.{uCode, uElement} 0)
      (closure : TarskiBasicClosure layer) :
      FiniteClosedTarskiTower 0 layer
  | extend
      {height : Nat}
      {lower : TarskiLayer.{uCode, uElement} height}
      (prior : FiniteClosedTarskiTower height lower)
      (upper : TarskiLayer.{uCode, uElement} (Nat.succ height))
      (closure : TarskiBasicClosure upper)
      (successor : ExactTarskiSuccessor lower upper) :
      FiniteClosedTarskiTower (Nat.succ height) upper

set_option linter.checkUnivs true

namespace FiniteClosedTarskiTower

/-- Read the closure retained at the current top, without rebuilding it. -/
def topClosure
    {height : Nat}
    {top : TarskiLayer.{uCode, uElement} height}
    (tower : FiniteClosedTarskiTower height top) :
    TarskiBasicClosure top :=
  match tower with
  | .base _ closure => closure
  | .extend _ _ closure _ => closure

end FiniteClosedTarskiTower

/-- One closed stage exactly as retained by a tower constructor. -/
structure FiniteClosedTarskiStage
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) where
  closure : TarskiBasicClosure layer

/-- One exact adjacent edge exactly as retained by a tower constructor. -/
structure FiniteClosedTarskiEdge
    {lowerLevel : Nat}
    (lower : TarskiLayer.{uCode, uElement} lowerLevel)
    (upper : TarskiLayer.{uCode, uElement} (Nat.succ lowerLevel)) where
  successor : ExactTarskiSuccessor lower upper

/-- Positive provenance of an exact retained stage package. -/
inductive FiniteClosedTarskiStagePath :
    {height : Nat} →
    {top : TarskiLayer.{uCode, uElement} height} →
    (tower : FiniteClosedTarskiTower height top) →
    {level : Nat} →
    {layer : TarskiLayer.{uCode, uElement} level} →
    FiniteClosedTarskiStage layer →
      Type (max (uCode + 1) (uElement + 1))
  | baseTop
      {layer : TarskiLayer.{uCode, uElement} 0}
      {closure : TarskiBasicClosure layer} :
      FiniteClosedTarskiStagePath (.base layer closure) ⟨closure⟩
  | extendTop
      {height : Nat}
      {lower : TarskiLayer.{uCode, uElement} height}
      {upper : TarskiLayer.{uCode, uElement} (Nat.succ height)}
      {prior : FiniteClosedTarskiTower height lower}
      {closure : TarskiBasicClosure upper}
      {successor : ExactTarskiSuccessor lower upper} :
      FiniteClosedTarskiStagePath
        (.extend prior upper closure successor) ⟨closure⟩
  | prior
      {height : Nat}
      {lower : TarskiLayer.{uCode, uElement} height}
      {upper : TarskiLayer.{uCode, uElement} (Nat.succ height)}
      {priorTower : FiniteClosedTarskiTower height lower}
      {upperClosure : TarskiBasicClosure upper}
      {successor : ExactTarskiSuccessor lower upper}
      {level : Nat}
      {layer : TarskiLayer.{uCode, uElement} level}
      {stage : FiniteClosedTarskiStage layer} :
      FiniteClosedTarskiStagePath priorTower stage →
      FiniteClosedTarskiStagePath
        (.extend priorTower upper upperClosure successor) stage

/-- Positive provenance of an exact retained edge package. -/
inductive FiniteClosedTarskiEdgePath :
    {height : Nat} →
    {top : TarskiLayer.{uCode, uElement} height} →
    (tower : FiniteClosedTarskiTower height top) →
    {lowerLevel : Nat} →
    {lower : TarskiLayer.{uCode, uElement} lowerLevel} →
    {upper : TarskiLayer.{uCode, uElement} (Nat.succ lowerLevel)} →
    FiniteClosedTarskiEdge lower upper →
      Type (max (uCode + 1) (uElement + 1))
  | top
      {height : Nat}
      {lower : TarskiLayer.{uCode, uElement} height}
      {upper : TarskiLayer.{uCode, uElement} (Nat.succ height)}
      {prior : FiniteClosedTarskiTower height lower}
      {closure : TarskiBasicClosure upper}
      {successor : ExactTarskiSuccessor lower upper} :
      FiniteClosedTarskiEdgePath
        (.extend prior upper closure successor) ⟨successor⟩
  | prior
      {height : Nat}
      {lowerTop : TarskiLayer.{uCode, uElement} height}
      {upperTop : TarskiLayer.{uCode, uElement} (Nat.succ height)}
      {priorTower : FiniteClosedTarskiTower height lowerTop}
      {upperClosure : TarskiBasicClosure upperTop}
      {topSuccessor : ExactTarskiSuccessor lowerTop upperTop}
      {lowerLevel : Nat}
      {lower : TarskiLayer.{uCode, uElement} lowerLevel}
      {upper : TarskiLayer.{uCode, uElement} (Nat.succ lowerLevel)}
      {edge : FiniteClosedTarskiEdge lower upper} :
      FiniteClosedTarskiEdgePath priorTower edge →
      FiniteClosedTarskiEdgePath
        (.extend priorTower upperTop upperClosure topSuccessor) edge

/-- A stage occurrence carries the exact stored stage package and its positive
path through the produced tower. -/
structure FiniteClosedTarskiStageOccurrence
    {height : Nat}
    {top : TarskiLayer.{uCode, uElement} height}
    (tower : FiniteClosedTarskiTower height top)
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) where
  stage : FiniteClosedTarskiStage layer
  path : FiniteClosedTarskiStagePath tower stage

/-- An edge occurrence carries the exact stored successor and its positive
path through the produced tower. -/
structure FiniteClosedTarskiEdgeOccurrence
    {height : Nat}
    {top : TarskiLayer.{uCode, uElement} height}
    (tower : FiniteClosedTarskiTower height top)
    {lowerLevel : Nat}
    (lower : TarskiLayer.{uCode, uElement} lowerLevel)
    (upper : TarskiLayer.{uCode, uElement} (Nat.succ lowerLevel)) where
  edge : FiniteClosedTarskiEdge lower upper
  path : FiniteClosedTarskiEdgePath tower edge

namespace FiniteClosedTarskiStageOccurrence

/-- The exact top-stage occurrence calculated from the tower constructor. -/
def top
    {height : Nat}
    {top : TarskiLayer.{uCode, uElement} height}
    (tower : FiniteClosedTarskiTower height top) :
    FiniteClosedTarskiStageOccurrence tower top :=
  match tower with
  | .base layer closure => ⟨⟨closure⟩, .baseTop⟩
  | .extend _prior upper closure successor =>
      ⟨⟨closure⟩, .extendTop⟩

/-- Preserve an exact prior occurrence through one tower extension. -/
def prior
    {height : Nat}
    {lower : TarskiLayer.{uCode, uElement} height}
    {upper : TarskiLayer.{uCode, uElement} (Nat.succ height)}
    {priorTower : FiniteClosedTarskiTower height lower}
    {upperClosure : TarskiBasicClosure upper}
    {successor : ExactTarskiSuccessor lower upper}
    {level : Nat}
    {layer : TarskiLayer.{uCode, uElement} level}
    (occurrence : FiniteClosedTarskiStageOccurrence priorTower layer) :
    FiniteClosedTarskiStageOccurrence
      (.extend priorTower upper upperClosure successor) layer :=
  ⟨occurrence.stage, .prior occurrence.path⟩

/-- Read exactly the closure stored in the designated stage package. -/
def closure
    {height : Nat}
    {top : TarskiLayer.{uCode, uElement} height}
    {tower : FiniteClosedTarskiTower height top}
    {level : Nat}
    {layer : TarskiLayer.{uCode, uElement} level}
    (occurrence : FiniteClosedTarskiStageOccurrence tower layer) :
      TarskiBasicClosure layer :=
  occurrence.stage.closure

end FiniteClosedTarskiStageOccurrence

namespace FiniteClosedTarskiEdgeOccurrence

/-- The exact newest-edge occurrence calculated from an extension. -/
def top
    {height : Nat}
    {lower : TarskiLayer.{uCode, uElement} height}
    {upper : TarskiLayer.{uCode, uElement} (Nat.succ height)}
    (priorTower : FiniteClosedTarskiTower height lower)
    (upperClosure : TarskiBasicClosure upper)
    (successor : ExactTarskiSuccessor lower upper) :
    FiniteClosedTarskiEdgeOccurrence
      (.extend priorTower upper upperClosure successor) lower upper :=
  ⟨⟨successor⟩, .top⟩

/-- Preserve an exact prior edge through one tower extension. -/
def prior
    {height : Nat}
    {lowerTop : TarskiLayer.{uCode, uElement} height}
    {upperTop : TarskiLayer.{uCode, uElement} (Nat.succ height)}
    {priorTower : FiniteClosedTarskiTower height lowerTop}
    {upperClosure : TarskiBasicClosure upperTop}
    {topSuccessor : ExactTarskiSuccessor lowerTop upperTop}
    {lowerLevel : Nat}
    {lower : TarskiLayer.{uCode, uElement} lowerLevel}
    {upper : TarskiLayer.{uCode, uElement} (Nat.succ lowerLevel)}
    (occurrence : FiniteClosedTarskiEdgeOccurrence priorTower lower upper) :
    FiniteClosedTarskiEdgeOccurrence
      (.extend priorTower upperTop upperClosure topSuccessor) lower upper :=
  ⟨occurrence.edge, .prior occurrence.path⟩

/-- Read exactly the successor stored in the designated edge package. -/
def successor
    {height : Nat}
    {top : TarskiLayer.{uCode, uElement} height}
    {tower : FiniteClosedTarskiTower height top}
    {lowerLevel : Nat}
    {lower : TarskiLayer.{uCode, uElement} lowerLevel}
    {upper : TarskiLayer.{uCode, uElement} (Nat.succ lowerLevel)}
    (occurrence : FiniteClosedTarskiEdgeOccurrence tower lower upper) :
      ExactTarskiSuccessor lower upper :=
  occurrence.edge.successor

end FiniteClosedTarskiEdgeOccurrence

end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.TarskiBasicClosure
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteClosedTarskiTower
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteClosedTarskiStageOccurrence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteClosedTarskiEdgeOccurrence
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteClosedTarskiTower.topClosure
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteClosedTarskiStageOccurrence.closure
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteClosedTarskiEdgeOccurrence.successor
/- AXIOM_AUDIT_END -/
