import ConstitutiveCircularity.Theory.Reconstruction.Derived.InternalNaturalDerivation
import ConstitutiveCircularity.Theory.Reconstruction.StructuralNaturality

/-!
# Local computation of the internal natural polynomial

The two receipts below compose only reified `K1p` equalities.  They expose the
otherwise hidden middle term of `polynomialMap` on a sum, then transport the
sub-polynomial computation through the corresponding injection and finish by
term transitivity.  No host equality replaces one of these steps.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

theorem internalNaturalTwoArgumentExact
    {First Second Result : Type}
    (function : First → Second → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond) :
    function leftFirst leftSecond = function rightFirst rightSecond := by
  cases firstExact
  cases secondExact
  rfl

theorem internalNaturalThreeArgumentExact
    {First Second Third Result : Type}
    (function : First → Second → Third → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    {leftThird rightThird : Third}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond)
    (thirdExact : leftThird = rightThird) :
    function leftFirst leftSecond leftThird =
      function rightFirst rightSecond rightThird := by
  cases firstExact
  cases secondExact
  cases thirdExact
  rfl

theorem internalNaturalFourArgumentExact
    {First Second Third Fourth Result : Type}
    (function : First → Second → Third → Fourth → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    {leftThird rightThird : Third} {leftFourth rightFourth : Fourth}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond)
    (thirdExact : leftThird = rightThird)
    (fourthExact : leftFourth = rightFourth) :
    function leftFirst leftSecond leftThird leftFourth =
      function rightFirst rightSecond rightThird rightFourth := by
  cases firstExact
  cases secondExact
  cases thirdExact
  cases fourthExact
  rfl

/-- Instantiating the body retained by `wRecursiveFunction` gives the
recursive call on the exact predecessor received. -/
theorem internalNaturalRecursiveBody_instantiate
    {signature : K1pBindingSignature} {scope : Nat}
    (result : K1pRawType signature scope)
    (step predecessor : K1pRawTerm signature scope) :
    let code := internalNaturalPolynomial signature scope
    let body : K1pRawTerm signature (scope + 1) :=
      .wRec (code.rename (K1pRenaming.weaken scope))
        (result.rename (K1pRenaming.weaken scope))
        (step.rename (K1pRenaming.weaken scope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)
    body.instantiate predecessor =
      .wRec code result step predecessor := by
  exact internalNaturalFourArgumentExact K1pRawTerm.wRec
    (K1pPolynomialCode.substitute_instantiate_after_weaken
      (internalNaturalPolynomial signature scope) predecessor)
    (K1pRawType.substitute_instantiate_after_weaken result predecessor)
    (K1pRawTerm.substitute_instantiate_after_weaken step predecessor)
    rfl

/-- The lifted top-instantiation following the two structural weakenings of a
branch is exactly the one weakening retained below the branch binder. -/
theorem K1pSubstitution.precompose_internalNaturalWeakenTwo_instantiateLift
    {signature : K1pBindingSignature} {scope : Nat}
    (layer : K1pRawTerm signature scope) (index : Fin scope) :
    K1pSubstitution.precomposeRenaming
        (internalNaturalWeakenTwo scope)
        (K1pSubstitution.instantiate layer).lift index =
      (K1pRenaming.weaken scope).toSubstitution index :=
  rfl

/-- Substituting the outer layer below a branch binder removes exactly the
outer weakening and retains the branch weakening. -/
theorem K1pRawTerm.substitute_lift_after_internalNaturalWeakenTwo
    {signature : K1pBindingSignature} {scope : Nat}
    (term layer : K1pRawTerm signature scope) :
    (term.rename (internalNaturalWeakenTwo scope)).substitute
        (K1pSubstitution.instantiate layer).lift =
      term.rename (K1pRenaming.weaken scope) :=
  (term.substitute_afterRenaming
    (internalNaturalWeakenTwo scope)
    (K1pSubstitution.instantiate layer).lift).trans
    ((term.substitute_congr
      (K1pSubstitution.precomposeRenaming
        (internalNaturalWeakenTwo scope)
        (K1pSubstitution.instantiate layer).lift)
      (K1pRenaming.weaken scope).toSubstitution
      (K1pSubstitution.precompose_internalNaturalWeakenTwo_instantiateLift
        layer)).trans
      (term.substitute_ofRenaming (K1pRenaming.weaken scope)))

/-- Instantiating the outer layer binder of the canonical step exposes the
exact non-dependent sum eliminator retained by that step. -/
theorem internalNaturalStepBody_instantiate
    {signature : K1pBindingSignature} {scope : Nat}
    (result : K1pRawType signature scope)
    (zeroCase successorCase layer : K1pRawTerm signature scope) :
    (internalNaturalStepBody result zeroCase successorCase).instantiate layer =
      .sumElim result layer
        (internalNaturalZeroBranch zeroCase)
        (internalNaturalSuccessorBranch successorCase) := by
  unfold internalNaturalStepBody internalNaturalZeroBranch
    internalNaturalSuccessorBranch K1pRawTerm.instantiate
  exact internalNaturalFourArgumentExact K1pRawTerm.sumElim
    (K1pRawType.substitute_instantiate_after_weaken result layer)
    rfl
    (K1pRawTerm.substitute_lift_after_internalNaturalWeakenTwo
      zeroCase layer)
    (internalNaturalTwoArgumentExact K1pRawTerm.application
      (K1pRawTerm.substitute_lift_after_internalNaturalWeakenTwo
        successorCase layer)
      rfl)

/-- The canonical zero branch returns the received zero case. -/
theorem internalNaturalZeroBranch_instantiate
    {signature : K1pBindingSignature} {scope : Nat}
    (zeroCase value : K1pRawTerm signature scope) :
    (internalNaturalZeroBranch zeroCase).instantiate value = zeroCase :=
  K1pRawTerm.substitute_instantiate_after_weaken zeroCase value

/-- The canonical successor branch applies the received successor case to the
recursive value produced for the predecessor. -/
theorem internalNaturalSuccessorBranch_instantiate
    {signature : K1pBindingSignature} {scope : Nat}
    (successorCase recursiveValue : K1pRawTerm signature scope) :
    (internalNaturalSuccessorBranch successorCase).instantiate recursiveValue =
      .application successorCase recursiveValue := by
  unfold internalNaturalSuccessorBranch K1pRawTerm.instantiate
  exact internalNaturalTwoArgumentExact K1pRawTerm.application
    (K1pRawTerm.substitute_instantiate_after_weaken
      successorCase recursiveValue)
    rfl

/-- The two reified beta steps that execute the canonical algebra on the zero
layer. -/
structure InternalNaturalStepZeroComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope)
    (zeroCase successorCase : K1pRawTerm theory.signature scope) : Type where
  applicationBeta : Derivation theory.signature
    (.equalTerm context
      (.application (internalNaturalStep result zeroCase successorCase)
        (.left result .unitIntro))
      (.sumElim result (.left result .unitIntro)
        (internalNaturalZeroBranch zeroCase)
        (internalNaturalSuccessorBranch successorCase))
      result)
  branchBeta : Derivation theory.signature
    (.equalTerm context
      (.sumElim result (.left result .unitIntro)
        (internalNaturalZeroBranch zeroCase)
        (internalNaturalSuccessorBranch successorCase))
      zeroCase result)
  normalized : Derivation theory.signature
    (.equalTerm context
      (.application (internalNaturalStep result zeroCase successorCase)
        (.left result .unitIntro))
      zeroCase result)

/-- Execute `betaPi`, then `betaSumLeft`, using only the exact endpoint and
branch typings received. -/
def produceInternalNaturalStepZeroComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    (resultFormation : Derivation theory.signature
      (.wellFormedType context result))
    (unitTyping : Derivation theory.signature
      (.hasType context .unitIntro .unit))
    (zeroLayerTyping : Derivation theory.signature
      (.hasType context (.left result .unitIntro) (.sum .unit result)))
    (bodyTyping : Derivation theory.signature
      (.hasType (context.append (.sum .unit result))
        (internalNaturalStepBody result zeroCase successorCase)
        (result.rename (K1pRenaming.weaken scope))))
    (applicationTyping : Derivation theory.signature
      (.hasType context
        (.application (internalNaturalStep result zeroCase successorCase)
          (.left result .unitIntro)) result))
    (sumElimTyping : Derivation theory.signature
      (.hasType context
        (.sumElim result (.left result .unitIntro)
          (internalNaturalZeroBranch zeroCase)
          (internalNaturalSuccessorBranch successorCase)) result))
    (zeroCaseTyping : Derivation theory.signature
      (.hasType context zeroCase result))
    (zeroBranchTyping : Derivation theory.signature
      (.hasType (context.append .unit)
        (internalNaturalZeroBranch zeroCase)
        (result.rename (K1pRenaming.weaken scope))))
    (successorBranchTyping : Derivation theory.signature
      (.hasType (context.append result)
        (internalNaturalSuccessorBranch successorCase)
        (result.rename (K1pRenaming.weaken scope)))) :
    InternalNaturalStepZeroComputation theory context result
      zeroCase successorCase := by
  let layer : K1pRawTerm theory.signature scope := .left result .unitIntro
  let body := internalNaturalStepBody result zeroCase successorCase
  have bodyExact :=
    internalNaturalStepBody_instantiate result zeroCase successorCase layer
  have typeExact :=
    K1pRawType.substitute_instantiate_after_weaken result layer
  let rawApplicationTyping : Derivation theory.signature
      (.hasType context
        (.application (internalNaturalStep result zeroCase successorCase) layer)
        ((result.rename (K1pRenaming.weaken scope)).instantiate layer)) :=
    transportK1pDerivation
      (congrArg
        (fun expected => K1pJudgment.hasType context
          (.application (internalNaturalStep result zeroCase successorCase)
            layer) expected)
        typeExact.symm)
      applicationTyping
  let rawBodyTyping : Derivation theory.signature
      (.hasType context (body.instantiate layer)
        ((result.rename (K1pRenaming.weaken scope)).instantiate layer)) :=
    transportK1pDerivation
      (internalNaturalThreeArgumentExact K1pJudgment.hasType
        rfl bodyExact.symm typeExact.symm)
      sumElimTyping
  let rawApplicationBeta := theory.applyRule
    (.betaPi context (.sum .unit result)
      (result.rename (K1pRenaming.weaken scope)) body layer)
    (.cons rawApplicationTyping
      (.cons rawBodyTyping
        (.cons bodyTyping (.cons zeroLayerTyping .nil))))
  let applicationBeta : Derivation theory.signature
      (.equalTerm context
        (.application (internalNaturalStep result zeroCase successorCase) layer)
        (.sumElim result layer
          (internalNaturalZeroBranch zeroCase)
          (internalNaturalSuccessorBranch successorCase)) result) :=
    transportK1pDerivation
      (internalNaturalFourArgumentExact K1pJudgment.equalTerm
        rfl rfl bodyExact typeExact)
      rawApplicationBeta
  have zeroExact :=
    internalNaturalZeroBranch_instantiate zeroCase K1pRawTerm.unitIntro
  let rawZeroTyping : Derivation theory.signature
      (.hasType context
        ((internalNaturalZeroBranch zeroCase).instantiate .unitIntro) result) :=
    transportK1pDerivation
      (internalNaturalThreeArgumentExact K1pJudgment.hasType
        rfl zeroExact.symm rfl)
      zeroCaseTyping
  let rawBranchBeta := theory.applyRule
    (.betaSumLeft context .unit result result
      (internalNaturalZeroBranch zeroCase)
      (internalNaturalSuccessorBranch successorCase) .unitIntro)
    (.cons sumElimTyping
      (.cons rawZeroTyping
        (.cons resultFormation
          (.cons unitTyping
            (.cons zeroBranchTyping
              (.cons successorBranchTyping .nil))))))
  let branchBeta : Derivation theory.signature
      (.equalTerm context
        (.sumElim result layer
          (internalNaturalZeroBranch zeroCase)
          (internalNaturalSuccessorBranch successorCase))
        zeroCase result) :=
    transportK1pDerivation
      (internalNaturalFourArgumentExact K1pJudgment.equalTerm
        rfl rfl zeroExact rfl)
      rawBranchBeta
  let normalized := theory.applyRule
    (.termTransitivity context
      (.application (internalNaturalStep result zeroCase successorCase) layer)
      (.sumElim result layer
        (internalNaturalZeroBranch zeroCase)
        (internalNaturalSuccessorBranch successorCase))
      zeroCase result)
    (.cons applicationTyping
      (.cons zeroCaseTyping
        (.cons applicationBeta (.cons branchBeta .nil))))
  exact
    { applicationBeta := applicationBeta
      branchBeta := branchBeta
      normalized := normalized }

/-- The two reified beta steps that execute the canonical algebra on a
successor layer carrying an already computed recursive value. -/
structure InternalNaturalStepSuccessorComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope)
    (zeroCase successorCase recursiveValue :
      K1pRawTerm theory.signature scope) : Type where
  applicationBeta : Derivation theory.signature
    (.equalTerm context
      (.application (internalNaturalStep result zeroCase successorCase)
        (.right .unit recursiveValue))
      (.sumElim result (.right .unit recursiveValue)
        (internalNaturalZeroBranch zeroCase)
        (internalNaturalSuccessorBranch successorCase))
      result)
  branchBeta : Derivation theory.signature
    (.equalTerm context
      (.sumElim result (.right .unit recursiveValue)
        (internalNaturalZeroBranch zeroCase)
        (internalNaturalSuccessorBranch successorCase))
      (.application successorCase recursiveValue) result)
  normalized : Derivation theory.signature
    (.equalTerm context
      (.application (internalNaturalStep result zeroCase successorCase)
        (.right .unit recursiveValue))
      (.application successorCase recursiveValue) result)

/-- Execute `betaPi`, then `betaSumRight`, on the exact recursive value
received from the predecessor computation. -/
def produceInternalNaturalStepSuccessorComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase recursiveValue :
      K1pRawTerm theory.signature scope}
    (resultFormation : Derivation theory.signature
      (.wellFormedType context result))
    (recursiveTyping : Derivation theory.signature
      (.hasType context recursiveValue result))
    (successorApplicationTyping : Derivation theory.signature
      (.hasType context (.application successorCase recursiveValue) result))
    (successorLayerTyping : Derivation theory.signature
      (.hasType context (.right .unit recursiveValue) (.sum .unit result)))
    (bodyTyping : Derivation theory.signature
      (.hasType (context.append (.sum .unit result))
        (internalNaturalStepBody result zeroCase successorCase)
        (result.rename (K1pRenaming.weaken scope))))
    (applicationTyping : Derivation theory.signature
      (.hasType context
        (.application (internalNaturalStep result zeroCase successorCase)
          (.right .unit recursiveValue)) result))
    (sumElimTyping : Derivation theory.signature
      (.hasType context
        (.sumElim result (.right .unit recursiveValue)
          (internalNaturalZeroBranch zeroCase)
          (internalNaturalSuccessorBranch successorCase)) result))
    (zeroBranchTyping : Derivation theory.signature
      (.hasType (context.append .unit)
        (internalNaturalZeroBranch zeroCase)
        (result.rename (K1pRenaming.weaken scope))))
    (successorBranchTyping : Derivation theory.signature
      (.hasType (context.append result)
        (internalNaturalSuccessorBranch successorCase)
        (result.rename (K1pRenaming.weaken scope)))) :
    InternalNaturalStepSuccessorComputation theory context result
      zeroCase successorCase recursiveValue := by
  let layer : K1pRawTerm theory.signature scope := .right .unit recursiveValue
  let body := internalNaturalStepBody result zeroCase successorCase
  have bodyExact :=
    internalNaturalStepBody_instantiate result zeroCase successorCase layer
  have typeExact :=
    K1pRawType.substitute_instantiate_after_weaken result layer
  let rawApplicationTyping : Derivation theory.signature
      (.hasType context
        (.application (internalNaturalStep result zeroCase successorCase) layer)
        ((result.rename (K1pRenaming.weaken scope)).instantiate layer)) :=
    transportK1pDerivation
      (congrArg
        (fun expected => K1pJudgment.hasType context
          (.application (internalNaturalStep result zeroCase successorCase)
            layer) expected)
        typeExact.symm)
      applicationTyping
  let rawBodyTyping : Derivation theory.signature
      (.hasType context (body.instantiate layer)
        ((result.rename (K1pRenaming.weaken scope)).instantiate layer)) :=
    transportK1pDerivation
      (internalNaturalThreeArgumentExact K1pJudgment.hasType
        rfl bodyExact.symm typeExact.symm)
      sumElimTyping
  let rawApplicationBeta := theory.applyRule
    (.betaPi context (.sum .unit result)
      (result.rename (K1pRenaming.weaken scope)) body layer)
    (.cons rawApplicationTyping
      (.cons rawBodyTyping
        (.cons bodyTyping (.cons successorLayerTyping .nil))))
  let applicationBeta : Derivation theory.signature
      (.equalTerm context
        (.application (internalNaturalStep result zeroCase successorCase) layer)
        (.sumElim result layer
          (internalNaturalZeroBranch zeroCase)
          (internalNaturalSuccessorBranch successorCase)) result) :=
    transportK1pDerivation
      (internalNaturalFourArgumentExact K1pJudgment.equalTerm
        rfl rfl bodyExact typeExact)
      rawApplicationBeta
  have successorExact :=
    internalNaturalSuccessorBranch_instantiate
      successorCase recursiveValue
  let rawSuccessorTyping : Derivation theory.signature
      (.hasType context
        ((internalNaturalSuccessorBranch successorCase).instantiate
          recursiveValue) result) :=
    transportK1pDerivation
      (internalNaturalThreeArgumentExact K1pJudgment.hasType
        rfl successorExact.symm rfl)
      successorApplicationTyping
  let rawBranchBeta := theory.applyRule
    (.betaSumRight context .unit result result
      (internalNaturalZeroBranch zeroCase)
      (internalNaturalSuccessorBranch successorCase) recursiveValue)
    (.cons sumElimTyping
      (.cons rawSuccessorTyping
        (.cons resultFormation
          (.cons recursiveTyping
            (.cons zeroBranchTyping
              (.cons successorBranchTyping .nil))))))
  let branchBeta : Derivation theory.signature
      (.equalTerm context
        (.sumElim result layer
          (internalNaturalZeroBranch zeroCase)
          (internalNaturalSuccessorBranch successorCase))
        (.application successorCase recursiveValue) result) :=
    transportK1pDerivation
      (internalNaturalFourArgumentExact K1pJudgment.equalTerm
        rfl rfl successorExact rfl)
      rawBranchBeta
  let normalized := theory.applyRule
    (.termTransitivity context
      (.application (internalNaturalStep result zeroCase successorCase) layer)
      (.sumElim result layer
        (internalNaturalZeroBranch zeroCase)
        (internalNaturalSuccessorBranch successorCase))
      (.application successorCase recursiveValue) result)
    (.cons applicationTyping
      (.cons successorApplicationTyping
        (.cons applicationBeta (.cons branchBeta .nil))))
  exact
    { applicationBeta := applicationBeta
      branchBeta := branchBeta
      normalized := normalized }

/-- The exact intermediate and final equalities for the left (`zero`) layer. -/
structure InternalNaturalZeroPolynomialComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (source target : K1pRawType theory.signature scope)
    (function : K1pRawTerm theory.signature scope) : Type where
  sumComputation : Derivation theory.signature
    (.equalTerm context
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        source target function (.left source .unitIntro))
      (.left target
        (.polynomialMap (.constant .unit) source target function .unitIntro))
      (.sum .unit target))
  constantComputation : Derivation theory.signature
    (.equalTerm context
      (.polynomialMap (.constant .unit) source target function .unitIntro)
      .unitIntro .unit)
  injectionCongruence : Derivation theory.signature
    (.equalTerm context
      (.left target
        (.polynomialMap (.constant .unit) source target function .unitIntro))
      (.left target .unitIntro) (.sum .unit target))
  normalized : Derivation theory.signature
    (.equalTerm context
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        source target function (.left source .unitIntro))
      (.left target .unitIntro) (.sum .unit target))

/-- Normalize `polynomialMap` on the zero layer by the exact chain
`sum-left → constant → injection congruence → transitivity`. -/
def produceInternalNaturalZeroPolynomialComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {source target : K1pRawType theory.signature scope}
    {function : K1pRawTerm theory.signature scope}
    (constantFormation : Derivation theory.signature
      (.wellFormedPolynomial context (.constant .unit)))
    (recursiveFormation : Derivation theory.signature
      (.wellFormedPolynomial context .recursive))
    (sourceFormation : Derivation theory.signature
      (.wellFormedType context source))
    (targetFormation : Derivation theory.signature
      (.wellFormedType context target))
    (functionTyping : Derivation theory.signature
      (.hasType context function
        (.pi source (target.rename (K1pRenaming.weaken scope)))))
    (unitTyping : Derivation theory.signature
      (.hasType context .unitIntro .unit))
    (wholeMapTyping : Derivation theory.signature
      (.hasType context
        (.polynomialMap (internalNaturalPolynomial theory.signature scope)
          source target function (.left source .unitIntro))
        (.sum .unit target)))
    (constantMapTyping : Derivation theory.signature
      (.hasType context
        (.polynomialMap (.constant .unit) source target function .unitIntro)
        .unit))
    (injectedConstantMapTyping : Derivation theory.signature
      (.hasType context
        (.left target
          (.polynomialMap (.constant .unit) source target function .unitIntro))
        (.sum .unit target)))
    (injectedUnitTyping : Derivation theory.signature
      (.hasType context (.left target .unitIntro) (.sum .unit target))) :
    InternalNaturalZeroPolynomialComputation theory context
      source target function :=
  let sumComputation := theory.applyRule
    (.betaPolynomialMapSumLeft context (.constant .unit) .recursive
      source target function .unitIntro)
    (.cons wholeMapTyping
      (.cons injectedConstantMapTyping
        (.cons constantFormation
          (.cons recursiveFormation
            (.cons sourceFormation
              (.cons targetFormation
                (.cons functionTyping (.cons unitTyping .nil))))))))
  let constantComputation := theory.applyRule
    (.betaPolynomialMapConstant context .unit source target function .unitIntro)
    (.cons constantMapTyping
      (.cons unitTyping
        (.cons constantFormation
          (.cons sourceFormation
            (.cons targetFormation
              (.cons functionTyping (.cons unitTyping .nil)))))))
  let injectionCongruence := theory.applyRule
    (.sumLeftCongruence context .unit target
      (.polynomialMap (.constant .unit) source target function .unitIntro)
      .unitIntro)
    (.cons injectedConstantMapTyping
      (.cons injectedUnitTyping (.cons constantComputation .nil)))
  let normalized := theory.applyRule
    (.termTransitivity context
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        source target function (.left source .unitIntro))
      (.left target
        (.polynomialMap (.constant .unit) source target function .unitIntro))
      (.left target .unitIntro) (.sum .unit target))
    (.cons wholeMapTyping
      (.cons injectedUnitTyping
        (.cons sumComputation (.cons injectionCongruence .nil))))
  { sumComputation := sumComputation
    constantComputation := constantComputation
    injectionCongruence := injectionCongruence
    normalized := normalized }

/-- The exact intermediate and final equalities for the right (`successor`)
layer. -/
structure InternalNaturalSuccessorPolynomialComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (source target : K1pRawType theory.signature scope)
    (function predecessor : K1pRawTerm theory.signature scope) : Type where
  sumComputation : Derivation theory.signature
    (.equalTerm context
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        source target function (.right .unit predecessor))
      (.right .unit
        (.polynomialMap .recursive source target function predecessor))
      (.sum .unit target))
  recursiveComputation : Derivation theory.signature
    (.equalTerm context
      (.polynomialMap .recursive source target function predecessor)
      (.application function predecessor) target)
  injectionCongruence : Derivation theory.signature
    (.equalTerm context
      (.right .unit
        (.polynomialMap .recursive source target function predecessor))
      (.right .unit (.application function predecessor))
      (.sum .unit target))
  normalized : Derivation theory.signature
    (.equalTerm context
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        source target function (.right .unit predecessor))
      (.right .unit (.application function predecessor))
      (.sum .unit target))

/-- Normalize `polynomialMap` on a successor layer by the exact chain
`sum-right → recursive → injection congruence → transitivity`. -/
def produceInternalNaturalSuccessorPolynomialComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {source target : K1pRawType theory.signature scope}
    {function predecessor : K1pRawTerm theory.signature scope}
    (constantFormation : Derivation theory.signature
      (.wellFormedPolynomial context (.constant .unit)))
    (recursiveFormation : Derivation theory.signature
      (.wellFormedPolynomial context .recursive))
    (sourceFormation : Derivation theory.signature
      (.wellFormedType context source))
    (targetFormation : Derivation theory.signature
      (.wellFormedType context target))
    (functionTyping : Derivation theory.signature
      (.hasType context function
        (.pi source (target.rename (K1pRenaming.weaken scope)))))
    (predecessorTyping : Derivation theory.signature
      (.hasType context predecessor source))
    (wholeMapTyping : Derivation theory.signature
      (.hasType context
        (.polynomialMap (internalNaturalPolynomial theory.signature scope)
          source target function (.right .unit predecessor))
        (.sum .unit target)))
    (recursiveMapTyping : Derivation theory.signature
      (.hasType context
        (.polynomialMap .recursive source target function predecessor)
        target))
    (applicationTyping : Derivation theory.signature
      (.hasType context (.application function predecessor) target))
    (injectedRecursiveMapTyping : Derivation theory.signature
      (.hasType context
        (.right .unit
          (.polynomialMap .recursive source target function predecessor))
        (.sum .unit target)))
    (injectedApplicationTyping : Derivation theory.signature
      (.hasType context
        (.right .unit (.application function predecessor))
        (.sum .unit target))) :
    InternalNaturalSuccessorPolynomialComputation theory context
      source target function predecessor :=
  let sumComputation := theory.applyRule
    (.betaPolynomialMapSumRight context (.constant .unit) .recursive
      source target function predecessor)
    (.cons wholeMapTyping
      (.cons injectedRecursiveMapTyping
        (.cons constantFormation
          (.cons recursiveFormation
            (.cons sourceFormation
              (.cons targetFormation
                (.cons functionTyping (.cons predecessorTyping .nil))))))))
  let recursiveComputation := theory.applyRule
    (.betaPolynomialMapRecursive context source target function predecessor)
    (.cons recursiveMapTyping
      (.cons applicationTyping
        (.cons recursiveFormation
          (.cons sourceFormation
            (.cons targetFormation
              (.cons functionTyping (.cons predecessorTyping .nil)))))))
  let injectionCongruence := theory.applyRule
    (.sumRightCongruence context .unit target
      (.polynomialMap .recursive source target function predecessor)
      (.application function predecessor))
    (.cons injectedRecursiveMapTyping
      (.cons injectedApplicationTyping
        (.cons recursiveComputation .nil)))
  let normalized := theory.applyRule
    (.termTransitivity context
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        source target function (.right .unit predecessor))
      (.right .unit
        (.polynomialMap .recursive source target function predecessor))
      (.right .unit (.application function predecessor))
      (.sum .unit target))
    (.cons wholeMapTyping
      (.cons injectedApplicationTyping
        (.cons sumComputation (.cons injectionCongruence .nil))))
  { sumComputation := sumComputation
    recursiveComputation := recursiveComputation
    injectionCongruence := injectionCongruence
    normalized := normalized }

/-- The common `betaW` prefix of the zero and successor recursor equations.
It records the local polynomial normalization, its transport into the
non-dependent step argument, and their two transitivity links. -/
structure InternalNaturalRecursorLayerComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope)
    (step layer normalizedLayer : K1pRawTerm theory.signature scope) : Type where
  betaW : Derivation theory.signature
    (.equalTerm context
      (.wRec (internalNaturalPolynomial theory.signature scope)
        result step
        (.wSup (internalNaturalPolynomial theory.signature scope) layer))
      (.application step
        (.polynomialMap (internalNaturalPolynomial theory.signature scope)
          (internalNaturalType theory.signature scope) result
          (K1pRuleSupport.wRecursiveFunction
            (internalNaturalPolynomial theory.signature scope) result step)
          layer))
      result)
  argumentCongruence : Derivation theory.signature
    (.equalTerm context
      (.application step
        (.polynomialMap (internalNaturalPolynomial theory.signature scope)
          (internalNaturalType theory.signature scope) result
          (K1pRuleSupport.wRecursiveFunction
            (internalNaturalPolynomial theory.signature scope) result step)
          layer))
      (.application step normalizedLayer) result)
  normalized : Derivation theory.signature
    (.equalTerm context
      (.wRec (internalNaturalPolynomial theory.signature scope)
        result step
        (.wSup (internalNaturalPolynomial theory.signature scope) layer))
      (.application step normalizedLayer) result)

/-- Compose `betaW`, the received polynomial normalization, and the reified
non-dependent application congruence. -/
def produceInternalNaturalRecursorLayerComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {step layer normalizedLayer : K1pRawTerm theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (resultFormation : Derivation theory.signature
      (.wellFormedType context result))
    (stepTyping : Derivation theory.signature
      (.hasType context step
        (.pi
          ((internalNaturalPolynomial theory.signature scope).action result)
          (result.rename (K1pRenaming.weaken scope)))))
    (layerTyping : Derivation theory.signature
      (.hasType context layer
        ((internalNaturalPolynomial theory.signature scope).action
          (internalNaturalType theory.signature scope))))
    (recursorTyping : Derivation theory.signature
      (.hasType context
        (.wRec (internalNaturalPolynomial theory.signature scope)
          result step
          (.wSup (internalNaturalPolynomial theory.signature scope) layer))
        result))
    (mappedApplicationTyping : Derivation theory.signature
      (.hasType context
        (.application step
          (.polynomialMap (internalNaturalPolynomial theory.signature scope)
            (internalNaturalType theory.signature scope) result
            (K1pRuleSupport.wRecursiveFunction
              (internalNaturalPolynomial theory.signature scope) result step)
            layer))
        result))
    (normalizedApplicationTyping : Derivation theory.signature
      (.hasType context (.application step normalizedLayer) result))
    (layerNormalization : Derivation theory.signature
      (.equalTerm context
        (.polynomialMap (internalNaturalPolynomial theory.signature scope)
          (internalNaturalType theory.signature scope) result
          (K1pRuleSupport.wRecursiveFunction
            (internalNaturalPolynomial theory.signature scope) result step)
          layer)
        normalizedLayer
        ((internalNaturalPolynomial theory.signature scope).action result))) :
    InternalNaturalRecursorLayerComputation theory context
      result step layer normalizedLayer :=
  let betaW := theory.applyRule
    (.betaW context (internalNaturalPolynomial theory.signature scope)
      result step layer)
    (.cons recursorTyping
      (.cons mappedApplicationTyping
        (.cons formation.polynomialFormation
          (.cons resultFormation
            (.cons stepTyping (.cons layerTyping .nil))))))
  let argumentCongruence := theory.applyRule
    (.nondependentApplicationArgumentCongruence context
      ((internalNaturalPolynomial theory.signature scope).action result)
      result step
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        (internalNaturalType theory.signature scope) result
        (K1pRuleSupport.wRecursiveFunction
          (internalNaturalPolynomial theory.signature scope) result step)
        layer)
      normalizedLayer)
    (.cons mappedApplicationTyping
      (.cons normalizedApplicationTyping
        (.cons stepTyping (.cons layerNormalization .nil))))
  let normalized := theory.applyRule
    (.termTransitivity context
      (.wRec (internalNaturalPolynomial theory.signature scope)
        result step
        (.wSup (internalNaturalPolynomial theory.signature scope) layer))
      (.application step
        (.polynomialMap (internalNaturalPolynomial theory.signature scope)
          (internalNaturalType theory.signature scope) result
          (K1pRuleSupport.wRecursiveFunction
            (internalNaturalPolynomial theory.signature scope) result step)
          layer))
      (.application step normalizedLayer) result)
    (.cons recursorTyping
      (.cons normalizedApplicationTyping
        (.cons betaW (.cons argumentCongruence .nil))))
  { betaW := betaW
    argumentCongruence := argumentCongruence
    normalized := normalized }

/-- Full normalization of the successor polynomial layer, including the
`betaPi` computation of the recursive function inserted by `betaW`. -/
structure InternalNaturalSuccessorRecursiveComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope)
    (step predecessor : K1pRawTerm theory.signature scope) : Type where
  polynomial : InternalNaturalSuccessorPolynomialComputation theory context
    (internalNaturalType theory.signature scope) result
    (K1pRuleSupport.wRecursiveFunction
      (internalNaturalPolynomial theory.signature scope) result step)
    predecessor
  recursiveApplication : Derivation theory.signature
    (.equalTerm context
      (.application
        (K1pRuleSupport.wRecursiveFunction
          (internalNaturalPolynomial theory.signature scope) result step)
        predecessor)
      (.wRec (internalNaturalPolynomial theory.signature scope)
        result step predecessor)
      result)
  injectionCongruence : Derivation theory.signature
    (.equalTerm context
      (.right .unit
        (.application
          (K1pRuleSupport.wRecursiveFunction
            (internalNaturalPolynomial theory.signature scope) result step)
          predecessor))
      (.right .unit
        (.wRec (internalNaturalPolynomial theory.signature scope)
          result step predecessor))
      (.sum .unit result))
  normalized : Derivation theory.signature
    (.equalTerm context
      (.polynomialMap (internalNaturalPolynomial theory.signature scope)
        (internalNaturalType theory.signature scope) result
        (K1pRuleSupport.wRecursiveFunction
          (internalNaturalPolynomial theory.signature scope) result step)
        (.right .unit predecessor))
      (.right .unit
        (.wRec (internalNaturalPolynomial theory.signature scope)
          result step predecessor))
      (.sum .unit result))

/-- Extend the sum/recursive normalization by the exact `betaPi` redex and a
second reified right-injection congruence. -/
def produceInternalNaturalSuccessorRecursiveComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {step predecessor : K1pRawTerm theory.signature scope}
    (polynomial : InternalNaturalSuccessorPolynomialComputation theory context
      (internalNaturalType theory.signature scope) result
      (K1pRuleSupport.wRecursiveFunction
        (internalNaturalPolynomial theory.signature scope) result step)
      predecessor)
    (bodyTyping : Derivation theory.signature
      (.hasType
        (context.append (internalNaturalType theory.signature scope))
        (.wRec
          ((internalNaturalPolynomial theory.signature scope).rename
            (K1pRenaming.weaken scope))
          (result.rename (K1pRenaming.weaken scope))
          (step.rename (K1pRenaming.weaken scope))
          (.variable ⟨0, Nat.zero_lt_succ _⟩))
        (result.rename (K1pRenaming.weaken scope))))
    (predecessorTyping : Derivation theory.signature
      (.hasType context predecessor
        (internalNaturalType theory.signature scope)))
    (applicationTyping : Derivation theory.signature
      (.hasType context
        (.application
          (K1pRuleSupport.wRecursiveFunction
            (internalNaturalPolynomial theory.signature scope) result step)
          predecessor)
        result))
    (recursiveTyping : Derivation theory.signature
      (.hasType context
        (.wRec (internalNaturalPolynomial theory.signature scope)
          result step predecessor)
        result))
    (injectedApplicationTyping : Derivation theory.signature
      (.hasType context
        (.right .unit
          (.application
            (K1pRuleSupport.wRecursiveFunction
              (internalNaturalPolynomial theory.signature scope) result step)
            predecessor))
        (.sum .unit result)))
    (injectedRecursiveTyping : Derivation theory.signature
      (.hasType context
        (.right .unit
          (.wRec (internalNaturalPolynomial theory.signature scope)
            result step predecessor))
        (.sum .unit result))) :
    InternalNaturalSuccessorRecursiveComputation theory context
      result step predecessor := by
  let code := internalNaturalPolynomial theory.signature scope
  let function := K1pRuleSupport.wRecursiveFunction code result step
  let body : K1pRawTerm theory.signature (scope + 1) :=
    .wRec (code.rename (K1pRenaming.weaken scope))
      (result.rename (K1pRenaming.weaken scope))
      (step.rename (K1pRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩)
  have bodyExact : body.instantiate predecessor =
      .wRec code result step predecessor :=
    internalNaturalRecursiveBody_instantiate result step predecessor
  have typeExact :
      (result.rename (K1pRenaming.weaken scope)).instantiate predecessor =
        result :=
    K1pRawType.substitute_instantiate_after_weaken result predecessor
  let rawApplicationTyping : Derivation theory.signature
      (.hasType context (.application function predecessor)
        ((result.rename (K1pRenaming.weaken scope)).instantiate predecessor)) :=
    transportK1pDerivation
      (congrArg
        (fun type => K1pJudgment.hasType context
          (.application function predecessor) type)
        typeExact.symm)
      applicationTyping
  let rawRecursiveTyping : Derivation theory.signature
      (.hasType context (body.instantiate predecessor)
        ((result.rename (K1pRenaming.weaken scope)).instantiate predecessor)) :=
    transportK1pDerivation
      (by rw [bodyExact, typeExact])
      recursiveTyping
  let rawBeta := theory.applyRule
    (.betaPi context (internalNaturalType theory.signature scope)
      (result.rename (K1pRenaming.weaken scope)) body predecessor)
    (.cons rawApplicationTyping
      (.cons rawRecursiveTyping
        (.cons bodyTyping (.cons predecessorTyping .nil))))
  let recursiveApplication : Derivation theory.signature
      (.equalTerm context (.application function predecessor)
        (.wRec code result step predecessor) result) :=
    transportK1pDerivation
      (by
        change K1pJudgment.equalTerm context
            (.application function predecessor)
            (body.instantiate predecessor)
            ((result.rename
              (K1pRenaming.weaken scope)).instantiate predecessor) =
          K1pJudgment.equalTerm context
            (.application function predecessor)
            (.wRec code result step predecessor) result
        exact internalNaturalFourArgumentExact K1pJudgment.equalTerm
          rfl rfl bodyExact typeExact)
      rawBeta
  let injectionCongruence := theory.applyRule
    (.sumRightCongruence context .unit result
      (.application function predecessor)
      (.wRec code result step predecessor))
    (.cons injectedApplicationTyping
      (.cons injectedRecursiveTyping
        (.cons recursiveApplication .nil)))
  let normalized := theory.applyRule
    (.termTransitivity context
      (.polynomialMap code (internalNaturalType theory.signature scope)
        result function (.right .unit predecessor))
      (.right .unit (.application function predecessor))
      (.right .unit (.wRec code result step predecessor))
      (.sum .unit result))
    (.cons
      ((k1pFormationInversion theory.signature).leftTypingOfEquality
        polynomial.normalized)
      (.cons injectedRecursiveTyping
        (.cons polynomial.normalized
          (.cons injectionCongruence .nil))))
  exact
    { polynomial := polynomial
      recursiveApplication := recursiveApplication
      injectionCongruence := injectionCongruence
      normalized := normalized }

/-- Fully normalized computation of the internal recursor on the canonical
zero term.  The stored chain exposes both the `betaW`/polynomial phase and the
`betaPi`/`betaSumLeft` phase. -/
structure InternalNaturalZeroRecursorComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope)
    (zeroCase successorCase : K1pRawTerm theory.signature scope) : Type where
  layer : InternalNaturalRecursorLayerComputation theory context result
    (internalNaturalStep result zeroCase successorCase)
    (internalNaturalZeroLayer theory.signature scope)
    (.left result .unitIntro)
  step : InternalNaturalStepZeroComputation theory context result
    zeroCase successorCase
  normalized : Derivation theory.signature
    (.equalTerm context
      (.wRec (internalNaturalPolynomial theory.signature scope) result
        (internalNaturalStep result zeroCase successorCase)
        (internalNaturalZero theory.signature scope))
      zeroCase result)

/-- Finish the zero equation by one reified transitivity step over the two
already produced computation receipts. -/
def produceInternalNaturalZeroRecursorComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    (layer : InternalNaturalRecursorLayerComputation theory context result
      (internalNaturalStep result zeroCase successorCase)
      (internalNaturalZeroLayer theory.signature scope)
      (.left result .unitIntro))
    (step : InternalNaturalStepZeroComputation theory context result
      zeroCase successorCase)
    (recursorTyping : Derivation theory.signature
      (.hasType context
        (.wRec (internalNaturalPolynomial theory.signature scope) result
          (internalNaturalStep result zeroCase successorCase)
          (internalNaturalZero theory.signature scope)) result))
    (zeroCaseTyping : Derivation theory.signature
      (.hasType context zeroCase result)) :
    InternalNaturalZeroRecursorComputation theory context result
      zeroCase successorCase :=
  let normalized := theory.applyRule
    (.termTransitivity context
      (.wRec (internalNaturalPolynomial theory.signature scope) result
        (internalNaturalStep result zeroCase successorCase)
        (internalNaturalZero theory.signature scope))
      (.application (internalNaturalStep result zeroCase successorCase)
        (.left result .unitIntro))
      zeroCase result)
    (.cons recursorTyping
      (.cons zeroCaseTyping
        (.cons layer.normalized (.cons step.normalized .nil))))
  { layer := layer
    step := step
    normalized := normalized }

/-- Fully normalized computation of the internal recursor on a canonical
successor.  The recursive value is the exact `wRec` term on the received
predecessor and is shared by every phase of the receipt. -/
structure InternalNaturalSuccessorRecursorComputation
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope)
    (zeroCase successorCase predecessor :
      K1pRawTerm theory.signature scope) : Type where
  polynomial : InternalNaturalSuccessorRecursiveComputation theory context
    result (internalNaturalStep result zeroCase successorCase) predecessor
  layer : InternalNaturalRecursorLayerComputation theory context result
    (internalNaturalStep result zeroCase successorCase)
    (internalNaturalSuccessorLayer predecessor)
    (.right .unit
      (.wRec (internalNaturalPolynomial theory.signature scope) result
        (internalNaturalStep result zeroCase successorCase) predecessor))
  step : InternalNaturalStepSuccessorComputation theory context result
    zeroCase successorCase
    (.wRec (internalNaturalPolynomial theory.signature scope) result
      (internalNaturalStep result zeroCase successorCase) predecessor)
  normalized : Derivation theory.signature
    (.equalTerm context
      (.wRec (internalNaturalPolynomial theory.signature scope) result
        (internalNaturalStep result zeroCase successorCase)
        (internalNaturalSuccessor predecessor))
      (.application successorCase
        (.wRec (internalNaturalPolynomial theory.signature scope) result
          (internalNaturalStep result zeroCase successorCase) predecessor))
      result)

/-- Finish the successor equation by composing the exact layer and branch
receipts; no host recursion computes the recursive value. -/
def produceInternalNaturalSuccessorRecursorComputation
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase predecessor :
      K1pRawTerm theory.signature scope}
    (polynomial : InternalNaturalSuccessorRecursiveComputation theory context
      result (internalNaturalStep result zeroCase successorCase) predecessor)
    (layer : InternalNaturalRecursorLayerComputation theory context result
      (internalNaturalStep result zeroCase successorCase)
      (internalNaturalSuccessorLayer predecessor)
      (.right .unit
        (.wRec (internalNaturalPolynomial theory.signature scope) result
          (internalNaturalStep result zeroCase successorCase) predecessor)))
    (step : InternalNaturalStepSuccessorComputation theory context result
      zeroCase successorCase
      (.wRec (internalNaturalPolynomial theory.signature scope) result
        (internalNaturalStep result zeroCase successorCase) predecessor))
    (recursorTyping : Derivation theory.signature
      (.hasType context
        (.wRec (internalNaturalPolynomial theory.signature scope) result
          (internalNaturalStep result zeroCase successorCase)
          (internalNaturalSuccessor predecessor)) result))
    (successorApplicationTyping : Derivation theory.signature
      (.hasType context
        (.application successorCase
          (.wRec (internalNaturalPolynomial theory.signature scope) result
            (internalNaturalStep result zeroCase successorCase) predecessor))
        result)) :
    InternalNaturalSuccessorRecursorComputation theory context result
      zeroCase successorCase predecessor :=
  let normalized := theory.applyRule
    (.termTransitivity context
      (.wRec (internalNaturalPolynomial theory.signature scope) result
        (internalNaturalStep result zeroCase successorCase)
        (internalNaturalSuccessor predecessor))
      (.application (internalNaturalStep result zeroCase successorCase)
        (.right .unit
          (.wRec (internalNaturalPolynomial theory.signature scope) result
            (internalNaturalStep result zeroCase successorCase) predecessor)))
      (.application successorCase
        (.wRec (internalNaturalPolynomial theory.signature scope) result
          (internalNaturalStep result zeroCase successorCase) predecessor))
      result)
    (.cons recursorTyping
      (.cons successorApplicationTyping
        (.cons layer.normalized (.cons step.normalized .nil))))
  { polynomial := polynomial
    layer := layer
    step := step
    normalized := normalized }

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalTwoArgumentExact
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalThreeArgumentExact
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalFourArgumentExact
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalZeroPolynomialComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalZeroPolynomialComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalSuccessorPolynomialComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalSuccessorPolynomialComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalRecursorLayerComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalRecursorLayerComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalRecursiveBody_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitution.precompose_internalNaturalWeakenTwo_instantiateLift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRawTerm.substitute_lift_after_internalNaturalWeakenTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalStepBody_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalZeroBranch_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.internalNaturalSuccessorBranch_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalSuccessorRecursiveComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalSuccessorRecursiveComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalStepZeroComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalStepZeroComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalStepSuccessorComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalStepSuccessorComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalZeroRecursorComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalZeroRecursorComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.InternalNaturalSuccessorRecursorComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.produceInternalNaturalSuccessorRecursorComputation
/- AXIOM_AUDIT_END -/
