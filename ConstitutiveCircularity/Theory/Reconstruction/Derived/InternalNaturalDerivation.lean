import ConstitutiveCircularity.Theory.Reconstruction.Derived.InternalNatural
import ConstitutiveCircularity.Theory.Reconstruction.ReconstructibleTheory

/-!
# Formation and typing of the internal natural object

Every field below is produced by applying a reified `K1p` rule to the exact
derivations retained before it.  The receipt therefore records the production
order of `1`, `constant 1`, `X`, `1 + X`, and `W (1 + X)`.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

/-- The complete formation receipt of `W (1 + X)` in a formed context. -/
structure InternalNaturalFormationReceipt
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope) : Type where
  contextFormation :
    Derivation theory.signature (.wellFormedContext context)
  unitFormation :
    Derivation theory.signature (.wellFormedType context .unit)
  constantFormation :
    Derivation theory.signature
      (.wellFormedPolynomial context (.constant .unit))
  recursiveFormation :
    Derivation theory.signature
      (.wellFormedPolynomial context .recursive)
  polynomialFormation :
    Derivation theory.signature
      (.wellFormedPolynomial context
        (internalNaturalPolynomial theory.signature scope))
  naturalFormation :
    Derivation theory.signature
      (.wellFormedType context
        (internalNaturalType theory.signature scope))
  layerFormation :
    Derivation theory.signature
      (.wellFormedType context
        (.sum .unit (internalNaturalType theory.signature scope)))

/-- Produce the formation receipt from the one context authority received. -/
def produceInternalNaturalFormation
    (theory : ReconstructibleTheory) {scope : Nat}
    {context : K1pContext theory.signature scope}
    (contextFormation :
      Derivation theory.signature (.wellFormedContext context)) :
    InternalNaturalFormationReceipt theory context :=
  let unitFormation := theory.applyRule (.typeUnit context)
    (.cons contextFormation .nil)
  let constantFormation := theory.applyRule
    (.polynomialConstant context .unit)
    (.cons contextFormation (.cons unitFormation .nil))
  let recursiveFormation := theory.applyRule (.polynomialRecursive context)
    (.cons contextFormation .nil)
  let polynomialFormation := theory.applyRule
    (.polynomialSum context (.constant .unit) .recursive)
    (.cons contextFormation
      (.cons constantFormation (.cons recursiveFormation .nil)))
  let naturalFormation := theory.applyRule
    (.typeW context (internalNaturalPolynomial theory.signature scope))
    (.cons contextFormation (.cons polynomialFormation .nil))
  let layerFormation := theory.applyRule
    (.typeSum context .unit (internalNaturalType theory.signature scope))
    (.cons contextFormation
      (.cons unitFormation (.cons naturalFormation .nil)))
  { contextFormation := contextFormation
    unitFormation := unitFormation
    constantFormation := constantFormation
    recursiveFormation := recursiveFormation
    polynomialFormation := polynomialFormation
    naturalFormation := naturalFormation
    layerFormation := layerFormation }

/-- The unique unit term used by the zero layer is typed from the same
formation receipt. -/
def internalNaturalUnitTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context) :
    Derivation theory.signature (.hasType context .unitIntro .unit) :=
  theory.applyRule (.unitIntro context)
    (.cons formation.contextFormation
      (.cons formation.unitFormation .nil))

/-- The left layer is typed as `1 + W (1 + X)`. -/
def internalNaturalZeroLayerTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context) :
    Derivation theory.signature
      (.hasType context
        (internalNaturalZeroLayer theory.signature scope)
        (.sum .unit (internalNaturalType theory.signature scope))) :=
  theory.applyRule
    (.sumLeft context .unit
      (internalNaturalType theory.signature scope) .unitIntro)
    (.cons formation.contextFormation
      (.cons formation.layerFormation
        (.cons formation.naturalFormation
          (.cons (internalNaturalUnitTyping formation) .nil))))

/-- Zero is typed by consuming the already typed left layer. -/
def internalNaturalZeroTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context) :
    Derivation theory.signature
      (.hasType context
        (internalNaturalZero theory.signature scope)
        (internalNaturalType theory.signature scope)) :=
  theory.applyRule
    (.wSup context (internalNaturalPolynomial theory.signature scope)
      (internalNaturalZeroLayer theory.signature scope))
    (.cons formation.contextFormation
      (.cons formation.naturalFormation
        (.cons formation.polynomialFormation
          (.cons (internalNaturalZeroLayerTyping formation) .nil))))

/-- A received predecessor typing produces the exact right-layer typing. -/
def internalNaturalSuccessorLayerTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {predecessor : K1pRawTerm theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (predecessorTyping : Derivation theory.signature
      (.hasType context predecessor
        (internalNaturalType theory.signature scope))) :
    Derivation theory.signature
      (.hasType context (internalNaturalSuccessorLayer predecessor)
        (.sum .unit (internalNaturalType theory.signature scope))) :=
  theory.applyRule
    (.sumRight context .unit
      (internalNaturalType theory.signature scope) predecessor)
    (.cons formation.contextFormation
      (.cons formation.layerFormation
        (.cons formation.unitFormation
          (.cons predecessorTyping .nil))))

/-- Successor consumes the exact predecessor typing through its right layer. -/
def internalNaturalSuccessorTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {predecessor : K1pRawTerm theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (predecessorTyping : Derivation theory.signature
      (.hasType context predecessor
        (internalNaturalType theory.signature scope))) :
    Derivation theory.signature
      (.hasType context (internalNaturalSuccessor predecessor)
        (internalNaturalType theory.signature scope)) :=
  theory.applyRule
    (.wSup context (internalNaturalPolynomial theory.signature scope)
      (internalNaturalSuccessorLayer predecessor))
    (.cons formation.contextFormation
      (.cons formation.naturalFormation
        (.cons formation.polynomialFormation
          (.cons
            (internalNaturalSuccessorLayerTyping formation predecessorTyping)
            .nil))))

/-- The existing non-dependent `W` recursor is typed from the received result,
step and tree derivations. -/
def internalNaturalRecursorTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {step tree : K1pRawTerm theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (resultFormation : Derivation theory.signature
      (.wellFormedType context result))
    (stepTyping : Derivation theory.signature
      (.hasType context step
        (.pi
          ((internalNaturalPolynomial theory.signature scope).action result)
          (result.rename (K1pRenaming.weaken scope)))))
    (treeTyping : Derivation theory.signature
      (.hasType context tree
        (internalNaturalType theory.signature scope))) :
    Derivation theory.signature
      (.hasType context
        (.wRec (internalNaturalPolynomial theory.signature scope)
          result step tree)
        result) :=
  theory.applyRule
    (.wRec context (internalNaturalPolynomial theory.signature scope)
      result step tree)
    (.cons formation.contextFormation
      (.cons resultFormation
        (.cons formation.polynomialFormation
          (.cons stepTyping (.cons treeTyping .nil)))))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalFormationReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalUnitTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalZeroLayerTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalZeroTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalSuccessorLayerTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalSuccessorTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalRecursorTyping
/- AXIOM_AUDIT_END -/
