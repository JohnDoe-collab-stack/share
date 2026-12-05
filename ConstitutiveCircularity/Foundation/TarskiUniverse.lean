import ConstitutiveCircularity.Foundation.ExactSortTransport
import ConstitutiveCircularity.Foundation.ExactTypeTransport

/-!
# Constructive finite Tarski universes

A layer consists of codes and their interpretation.  Every advertised closure
operation carries an exact transport, and every change of level is an explicit
lift with two pointwise return laws.  No implicit coercion, self-code, or
cumulative hierarchy is supplied.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe
  uCode uElement uLowerCode uLowerElement uUpperCode uUpperElement

set_option linter.checkUnivs false

/-- A Tarski layer indexed by its already supplied numerical level. -/
structure TarskiLayer (level : Nat) where
  Code : Type uCode
  El : Code → Type uElement

set_option linter.checkUnivs true

/-- Exact empty and unit codes for one layer. -/
structure TarskiEmptyUnitClosure
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) where
  emptyCode : layer.Code
  emptyExact : ExactTypeTransport (layer.El emptyCode) Empty
  unitCode : layer.Code
  unitExact : ExactTypeTransport (layer.El unitCode) Unit

/-- Exact binary sum codes for one layer. -/
structure TarskiSumClosure
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) where
  sumCode : layer.Code → layer.Code → layer.Code
  sumExact : (left right : layer.Code) →
    ExactTypeTransport
      (layer.El (sumCode left right))
      (layer.El left ⊕ layer.El right)

/-- Exact dependent product and dependent sum codes for one layer. -/
structure TarskiPiSigmaClosure
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) where
  piCode : (domain : layer.Code) → (layer.El domain → layer.Code) → layer.Code
  piExact :
    (domain : layer.Code) → (codomain : layer.El domain → layer.Code) →
      ExactTypeTransport
        (layer.El (piCode domain codomain))
        ((value : layer.El domain) → layer.El (codomain value))
  sigmaCode :
    (domain : layer.Code) → (layer.El domain → layer.Code) → layer.Code
  sigmaExact :
    (domain : layer.Code) → (codomain : layer.El domain → layer.Code) →
      ExactTypeTransport
        (layer.El (sigmaCode domain codomain))
        ((value : layer.El domain) × layer.El (codomain value))

/-- Exact identity codes; `Sort` transport preserves the propositional side. -/
structure TarskiIdentityClosure
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) where
  identityCode :
    (domain : layer.Code) → layer.El domain → layer.El domain → layer.Code
  identityExact :
    (domain : layer.Code) → (left right : layer.El domain) →
      ExactSortTransport
        (layer.El (identityCode domain left right))
        (left = right)

/-- An explicit code lift with exact interpretation in both directions. -/
structure ExactTarskiLift
    {lowerLevel upperLevel : Nat}
    (lower : TarskiLayer.{uLowerCode, uLowerElement} lowerLevel)
    (upper : TarskiLayer.{uUpperCode, uUpperElement} upperLevel) where
  liftCode : lower.Code → upper.Code
  interpretation : (code : lower.Code) →
    ExactTypeTransport (lower.El code) (upper.El (liftCode code))

namespace ExactTarskiLift

/-- A layer lifts to itself without changing codes or interpretations. -/
def reflexive
    {level : Nat}
    (layer : TarskiLayer.{uCode, uElement} level) :
    ExactTarskiLift layer layer where
  liftCode := id
  interpretation code := ExactTypeTransport.reflexive (layer.El code)

/-- Explicit composition of code lifts and their exact interpretation maps. -/
def compose
    {firstLevel secondLevel thirdLevel : Nat}
    {first : TarskiLayer.{uLowerCode, uLowerElement} firstLevel}
    {second : TarskiLayer.{uCode, uElement} secondLevel}
    {third : TarskiLayer.{uUpperCode, uUpperElement} thirdLevel}
    (firstLift : ExactTarskiLift first second)
    (secondLift : ExactTarskiLift second third) :
    ExactTarskiLift first third where
  liftCode code := secondLift.liftCode (firstLift.liftCode code)
  interpretation code :=
    ExactTypeTransport.compose
      (firstLift.interpretation code)
      (secondLift.interpretation (firstLift.liftCode code))

end ExactTarskiLift

/-- A successor layer contains an exact code for the preceding code carrier. -/
structure ExactTarskiSuccessor
    {level : Nat}
    (lower : TarskiLayer.{uLowerCode, uLowerElement} level)
    (upper : TarskiLayer.{uUpperCode, uUpperElement} (Nat.succ level))
    extends ExactTarskiLift lower upper where
  lowerUniverseCode : upper.Code
  lowerUniverseExact : ExactTypeTransport (upper.El lowerUniverseCode) lower.Code

set_option linter.checkUnivs false

/--
A finite homogeneous tower.  Every extension retains the preceding tower, its
new top layer, and the exact adjacent lift which produced that layer.
-/
inductive FiniteTarskiTower :
    (height : Nat) → TarskiLayer.{uCode, uElement} height →
      Type (max (uCode + 1) (uElement + 1))
  | base (layer : TarskiLayer.{uCode, uElement} 0) :
      FiniteTarskiTower 0 layer
  | extend
      {height : Nat}
      {lower : TarskiLayer.{uCode, uElement} height}
      (prior : FiniteTarskiTower height lower)
      (upper : TarskiLayer.{uCode, uElement} (Nat.succ height))
      (adjacent : ExactTarskiLift lower upper) :
      FiniteTarskiTower (Nat.succ height) upper

set_option linter.checkUnivs true

end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.TarskiLayer
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.TarskiEmptyUnitClosure
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.TarskiSumClosure
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.TarskiPiSigmaClosure
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.TarskiIdentityClosure
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactTarskiLift
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactTarskiLift.reflexive
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactTarskiLift.compose
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ExactTarskiSuccessor
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.FiniteTarskiTower
/- AXIOM_AUDIT_END -/
