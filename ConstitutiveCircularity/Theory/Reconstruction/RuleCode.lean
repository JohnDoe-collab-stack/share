import ConstitutiveCircularity.Theory.Reconstruction.Judgment

/-!
# Reified rules of `K1p`

Every accepted rule shape is an inhabitant of `K1pRuleCode`.  Premises and
conclusion are calculated from that code.  No rule carries an arbitrary list
of judgments and no host predicate may add a rule outside this enumeration.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

namespace K1pRelationArguments

/-- Formation premises calculated from the exact typed relation arguments. -/
def formationPremises
    {signature : K1pBindingSignature} {scope arity : Nat}
    (context : K1pContext signature scope) :
    K1pRelationArguments signature scope arity →
      List (K1pJudgment signature)
  | .nil => []
  | .cons domain term tail =>
      .wellFormedType context domain ::
      .hasType context term domain ::
      tail.formationPremises context

end K1pRelationArguments

namespace K1pRuleSupport

/-- Context in which the motive of identity elimination is formed.  The first
new variable is the right endpoint and the second is its identity witness. -/
def identityMotiveContext
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (domain : K1pRawType signature scope)
    (left : K1pRawTerm signature scope) :
    K1pContext signature (scope + 2) :=
  let endpointContext := context.append domain
  let liftedDomain := domain.rename (K1pRenaming.weaken scope)
  let liftedLeft := left.rename (K1pRenaming.weaken scope)
  let endpoint := K1pRawTerm.variable
    (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
  endpointContext.append (.identity liftedDomain liftedLeft endpoint)

/-- The based reflexive case expected by an identity motive. -/
def identityReflexiveType
    {signature : K1pBindingSignature} {scope : Nat}
    (motive : K1pRawType signature (scope + 2))
    (left : K1pRawTerm signature scope) :
    K1pRawType signature scope :=
  motive.instantiateTwo left (.refl left)

/-- The result of an identity motive at a received endpoint and witness. -/
def identityResultType
    {signature : K1pBindingSignature} {scope : Nat}
    (motive : K1pRawType signature (scope + 2))
    (right proof : K1pRawTerm signature scope) :
    K1pRawType signature scope :=
  motive.instantiateTwo right proof

/-- The recursive function passed through one polynomial layer in the `W`
computation rule. -/
def wRecursiveFunction
    {signature : K1pBindingSignature} {scope : Nat}
    (code : K1pPolynomialCode signature scope)
    (result : K1pRawType signature scope)
    (step : K1pRawTerm signature scope) : K1pRawTerm signature scope :=
  .abstraction (.w code)
    (.wRec (code.rename (K1pRenaming.weaken scope))
      (result.rename (K1pRenaming.weaken scope))
      (step.rename (K1pRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

/-- The pointwise result of mapping a function through a dependent-product
polynomial layer.  Every received component is weakened under the retained
domain binder before the body map is formed. -/
def polynomialProductMapResult
    {signature : K1pBindingSignature} {scope : Nat}
    (domain : K1pRawType signature scope)
    (body : K1pPolynomialCode signature (scope + 1))
    (source target : K1pRawType signature scope)
    (function layer : K1pRawTerm signature scope) :
    K1pRawTerm signature scope :=
  .abstraction domain
    (.polynomialMap body
      (source.rename (K1pRenaming.weaken scope))
      (target.rename (K1pRenaming.weaken scope))
      (function.rename (K1pRenaming.weaken scope))
      (.application (layer.rename (K1pRenaming.weaken scope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)))

end K1pRuleSupport

/-- Positively enumerated formation, introduction, elimination and computation
rules of the first reconstructible fragment. -/
inductive K1pRuleCode (signature : K1pBindingSignature) : Type
  | contextEmpty
  | contextExtend {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRuleCode signature
  | typeEmpty {scope} : K1pContext signature scope → K1pRuleCode signature
  | typeUnit {scope} : K1pContext signature scope → K1pRuleCode signature
  | typePi {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) → K1pRuleCode signature
  | typeSigma {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) → K1pRuleCode signature
  | typeSum {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRuleCode signature
  | typeIdentity {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | typeRelation {scope}
      (context : K1pContext signature scope)
      (symbol : Fin signature.relationCount) :
      K1pRelationArguments signature scope
        (signature.relationArity symbol) → K1pRuleCode signature
  | polynomialConstant {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRuleCode signature
  | polynomialRecursive {scope} :
      K1pContext signature scope → K1pRuleCode signature
  | polynomialSum {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope →
      K1pPolynomialCode signature scope → K1pRuleCode signature
  | polynomialProduct {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pPolynomialCode signature (scope + 1) → K1pRuleCode signature
  | typeW {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope → K1pRuleCode signature
  | variable {scope} :
      (context : K1pContext signature scope) → Fin scope →
      K1pRuleCode signature
  | emptyElim {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRuleCode signature
  | unitIntro {scope} : K1pContext signature scope → K1pRuleCode signature
  | unitElim {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | abstraction {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature (scope + 1) → K1pRuleCode signature
  | application {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | sigmaPair {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | sigmaFirst {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | sigmaSecond {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | sumLeft {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | sumRight {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | sumElim {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature (scope + 1) → K1pRuleCode signature
  | refl {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRuleCode signature
  | identityElim {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRawTerm signature scope →
      K1pRawType signature (scope + 2) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | wSup {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope →
      K1pRawTerm signature scope → K1pRuleCode signature
  | polynomialMap {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | wRec {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope →
      K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | typeReflexivity {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRuleCode signature
  | typeSymmetry {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRuleCode signature
  | typeTransitivity {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRuleCode signature
  | termReflexivity {scope} :
      K1pContext signature scope → K1pRawTerm signature scope →
      K1pRawType signature scope → K1pRuleCode signature
  | termSymmetry {scope} :
      K1pContext signature scope → K1pRawTerm signature scope →
      K1pRawTerm signature scope → K1pRawType signature scope →
      K1pRuleCode signature
  | termTransitivity {scope} :
      K1pContext signature scope → K1pRawTerm signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRawType signature scope → K1pRuleCode signature
  | conversion {scope} :
      K1pContext signature scope → K1pRawTerm signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRuleCode signature
  | typeSigmaCongruence {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawType signature (scope + 1) → K1pRuleCode signature
  | sigmaPairCongruence {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRawTerm signature scope → K1pRuleCode signature
  | typePiCongruence {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawType signature (scope + 1) → K1pRuleCode signature
  | piAbstractionCongruence {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature (scope + 1) →
      K1pRawType signature (scope + 1) → K1pRuleCode signature
  | piApplicationCongruence {scope} :
      K1pContext signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRawTerm signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) → K1pRuleCode signature
  | sumLeftCongruence {scope} :
      K1pContext signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | sumRightCongruence {scope} :
      K1pContext signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      K1pContext signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaUnit {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRuleCode signature
  | betaPi {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | betaPiTypedEndpoints {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | betaSigmaFirst {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaSigmaSecond {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature (scope + 1) →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaSumLeft {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | betaSumRight {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature (scope + 1) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | betaIdentity {scope} :
      K1pContext signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope →
      K1pRawType signature (scope + 2) →
      K1pRawTerm signature scope → K1pRuleCode signature
  | betaW {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope →
      K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaPolynomialMapConstant {scope} :
      K1pContext signature scope →
      K1pRawType signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      K1pContext signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope →
      K1pPolynomialCode signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      K1pContext signature scope →
      K1pPolynomialCode signature scope →
      K1pPolynomialCode signature scope →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature
  | betaPolynomialMapProduct {scope} :
      K1pContext signature scope →
      K1pRawType signature scope →
      K1pPolynomialCode signature (scope + 1) →
      K1pRawType signature scope → K1pRawType signature scope →
      K1pRawTerm signature scope → K1pRawTerm signature scope →
      K1pRuleCode signature

namespace K1pRuleCode

open K1pRuleSupport

/-- Formation authorities carried before the rule-specific premises.  They make
every inversion consume the received derivation rather than reconstructing a
parallel proof from its conclusion. -/
def formationPrefix {signature : K1pBindingSignature} :
    K1pRuleCode signature → List (K1pJudgment signature)
  | .contextEmpty | .contextExtend _ _ => []
  | .typeEmpty context | .typeUnit context =>
      [.wellFormedContext context]
  | .typePi context _ _ | .typeSigma context _ _ =>
      [.wellFormedContext context]
  | .typeSum context _ _ | .typeIdentity context _ _ _ =>
      [.wellFormedContext context]
  | .typeRelation context _ _ => [.wellFormedContext context]
  | .polynomialConstant context _ | .polynomialRecursive context =>
      [.wellFormedContext context]
  | .polynomialSum context _ _ | .polynomialProduct context _ _ =>
      [.wellFormedContext context]
  | .typeW context _ => [.wellFormedContext context]
  | .variable context index =>
      [.wellFormedContext context,
        .wellFormedType context (context.lookup index)]
  | .emptyElim context result _ =>
      [.wellFormedContext context, .wellFormedType context result]
  | .unitIntro context =>
      [.wellFormedContext context, .wellFormedType context .unit]
  | .unitElim context result _ _ =>
      [.wellFormedContext context, .wellFormedType context result]
  | .abstraction context domain codomain _ =>
      [.wellFormedContext context,
        .wellFormedType context (.pi domain codomain)]
  | .application context _ codomain _ argument =>
      [.wellFormedContext context,
        .wellFormedType context (codomain.instantiate argument)]
  | .sigmaPair context domain codomain _ _ =>
      [.wellFormedContext context,
        .wellFormedType context (.sigma domain codomain)]
  | .sigmaFirst context domain _ _ =>
      [.wellFormedContext context, .wellFormedType context domain]
  | .sigmaSecond context _ codomain pair =>
      [.wellFormedContext context,
        .wellFormedType context (codomain.instantiate (.first pair))]
  | .sumLeft context left right _ | .sumRight context left right _ =>
      [.wellFormedContext context,
        .wellFormedType context (.sum left right)]
  | .sumElim context _ _ result _ _ _ =>
      [.wellFormedContext context, .wellFormedType context result]
  | .refl context type value =>
      [.wellFormedContext context,
        .wellFormedType context (.identity type value value)]
  | .identityElim context _ _ right proof motive _ =>
      [.wellFormedContext context,
        .wellFormedType context (identityResultType motive right proof)]
  | .wSup context code _ =>
      [.wellFormedContext context, .wellFormedType context (.w code)]
  | .polynomialMap context code _ target _ _ =>
      [.wellFormedContext context,
        .wellFormedType context (code.action target)]
  | .wRec context _ result _ _ =>
      [.wellFormedContext context, .wellFormedType context result]
  | .typeReflexivity context type =>
      [.wellFormedType context type]
  | .typeSymmetry context left right =>
      [.wellFormedType context right, .wellFormedType context left]
  | .typeTransitivity context left _ right =>
      [.wellFormedType context left, .wellFormedType context right]
  | .termReflexivity context term type =>
      [.hasType context term type]
  | .termSymmetry context left right type =>
      [.hasType context right type, .hasType context left type]
  | .termTransitivity context left _ right type =>
      [.hasType context left type, .hasType context right type]
  | .conversion context _ _ target =>
      [.wellFormedContext context, .wellFormedType context target]
  | .typeSigmaCongruence context domain left right =>
      [.wellFormedType context (.sigma domain left),
        .wellFormedType context (.sigma domain right)]
  | .sigmaPairCongruence context domain codomain first left right =>
      [.hasType context (.pair first left) (.sigma domain codomain),
        .hasType context (.pair first right) (.sigma domain codomain)]
  | .typePiCongruence context domain left right =>
      [.wellFormedType context (.pi domain left),
        .wellFormedType context (.pi domain right)]
  | .piAbstractionCongruence context domain left right codomain =>
      [.hasType context (.abstraction domain left) (.pi domain codomain),
        .hasType context (.abstraction domain right) (.pi domain codomain)]
  | .piApplicationCongruence context left right argument _domain codomain =>
      [.hasType context (.application left argument)
          (codomain.instantiate argument),
        .hasType context (.application right argument)
          (codomain.instantiate argument)]
  | .sumLeftCongruence context left right first second =>
      [.hasType context (.left right first) (.sum left right),
        .hasType context (.left right second) (.sum left right)]
  | .sumRightCongruence context left right first second =>
      [.hasType context (.right left first) (.sum left right),
        .hasType context (.right left second) (.sum left right)]
  | .nondependentApplicationArgumentCongruence
      context _domain result function left right =>
      [.hasType context (.application function left) result,
        .hasType context (.application function right) result]
  | .betaUnit context result case =>
      [.hasType context (.unitElim result case .unitIntro) result,
        .hasType context case result]
  | .betaPi context domain codomain body argument =>
      [.hasType context
          (.application (.abstraction domain body) argument)
          (codomain.instantiate argument),
        .hasType context (body.instantiate argument)
          (codomain.instantiate argument)]
  | .betaPiTypedEndpoints context domain codomain body argument =>
      [.hasType context
          (.application (.abstraction domain body) argument)
          (codomain.instantiate argument),
        .hasType context (body.instantiate argument)
          (codomain.instantiate argument)]
  | .betaSigmaFirst context domain _ first second =>
      [.hasType context (.first (.pair first second)) domain,
        .hasType context first domain]
  | .betaSigmaSecond context _ codomain first second =>
      [.hasType context (.second (.pair first second))
          (codomain.instantiate first),
        .hasType context second (codomain.instantiate first)]
  | .betaSumLeft context _ right result leftCase rightCase value =>
      [.hasType context
          (.sumElim result (.left right value) leftCase rightCase) result,
        .hasType context (leftCase.instantiate value) result]
  | .betaSumRight context left _ result leftCase rightCase value =>
      [.hasType context
          (.sumElim result (.right left value) leftCase rightCase) result,
        .hasType context (rightCase.instantiate value) result]
  | .betaIdentity context _ value motive reflexiveCase =>
      [.hasType context
          (.identityElim motive reflexiveCase value value (.refl value))
          (identityResultType motive value (.refl value)),
        .hasType context reflexiveCase
          (identityResultType motive value (.refl value))]
  | .betaW context code result step layer =>
      [.hasType context (.wRec code result step (.wSup code layer)) result,
        .hasType context
          (.application step
            (.polynomialMap code (.w code) result
              (wRecursiveFunction code result step) layer)) result]
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      [.hasType context
          (.polynomialMap (.constant constant) source target function layer)
          constant,
        .hasType context layer constant]
  | .betaPolynomialMapRecursive context source target function layer =>
      [.hasType context
          (.polynomialMap .recursive source target function layer) target,
        .hasType context (.application function layer) target]
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      [.hasType context
          (.polynomialMap (.sum left right) source target function
            (.left (right.action source) layer))
          ((K1pPolynomialCode.sum left right).action target),
        .hasType context
          (.left (right.action target)
            (.polynomialMap left source target function layer))
          ((K1pPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.hasType context
          (.polynomialMap (.sum left right) source target function
            (.right (left.action source) layer))
          ((K1pPolynomialCode.sum left right).action target),
        .hasType context
          (.right (left.action target)
            (.polynomialMap right source target function layer))
          ((K1pPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.hasType context
          (.polynomialMap (.product domain body) source target function layer)
          ((K1pPolynomialCode.product domain body).action target),
        .hasType context
          (polynomialProductMapResult domain body source target function layer)
          ((K1pPolynomialCode.product domain body).action target)]

/-- Rule-specific premises calculated from a reified rule code. -/
def specificPremises {signature : K1pBindingSignature} :
    K1pRuleCode signature → List (K1pJudgment signature)
  | .contextEmpty => []
  | .contextExtend context type =>
      [.wellFormedContext context, .wellFormedType context type]
  | .typeEmpty _ | .typeUnit _ => []
  | .typePi context domain codomain
  | .typeSigma context domain codomain =>
      [.wellFormedType context domain,
        .wellFormedType (context.append domain) codomain]
  | .typeSum context left right =>
      [.wellFormedType context left, .wellFormedType context right]
  | .typeIdentity context type left right =>
      [.wellFormedType context type, .hasType context left type,
        .hasType context right type]
  | .typeRelation context _ arguments =>
      arguments.formationPremises context
  | .polynomialConstant context type => [.wellFormedType context type]
  | .polynomialRecursive _ => []
  | .polynomialSum context left right =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right]
  | .polynomialProduct context domain body =>
      [.wellFormedType context domain,
        .wellFormedPolynomial (context.append domain) body]
  | .typeW context code => [.wellFormedPolynomial context code]
  | .variable _ _ => []
  | .emptyElim context _result absurd =>
      [.hasType context absurd .empty]
  | .unitIntro _ => []
  | .unitElim context result case scrutinee =>
      [.hasType context case result,
        .hasType context scrutinee .unit]
  | .abstraction context domain codomain body =>
      [.wellFormedType context domain,
        .wellFormedType (context.append domain) codomain,
        .hasType (context.append domain) body codomain]
  | .application context domain codomain function argument =>
      [.hasType context function (.pi domain codomain),
        .hasType context argument domain]
  | .sigmaPair context domain codomain first second =>
      [.hasType context first domain,
        .hasType context second (codomain.instantiate first)]
  | .sigmaFirst context domain codomain pair =>
      [.hasType context pair (.sigma domain codomain)]
  | .sigmaSecond context domain codomain pair =>
      [.hasType context pair (.sigma domain codomain)]
  | .sumLeft context left right value =>
      [.wellFormedType context right, .hasType context value left]
  | .sumRight context left right value =>
      [.wellFormedType context left, .hasType context value right]
  | .sumElim context left right result scrutinee leftCase rightCase =>
      [.wellFormedType context result,
        .hasType context scrutinee (.sum left right),
        .hasType (context.append left) leftCase
          (result.rename (K1pRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1pRenaming.weaken _))]
  | .refl context type value =>
      [.wellFormedType context type, .hasType context value type]
  | .identityElim context domain left right proof motive reflexiveCase =>
      [.wellFormedType context domain,
        .hasType context left domain, .hasType context right domain,
        .hasType context proof (.identity domain left right),
        .wellFormedType (identityMotiveContext context domain left) motive,
        .hasType context reflexiveCase
          (identityReflexiveType motive left)]
  | .wSup context code layer =>
      [.wellFormedPolynomial context code,
        .hasType context layer (code.action (.w code))]
  | .polynomialMap context code source target function layer =>
      [.wellFormedPolynomial context code,
        .wellFormedType context source, .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1pRenaming.weaken _))),
        .hasType context layer (code.action source)]
  | .wRec context code result step tree =>
      [.wellFormedPolynomial context code,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1pRenaming.weaken _))),
        .hasType context tree (.w code)]
  | .typeReflexivity _ _ => []
  | .typeSymmetry context left right =>
      [.equalType context left right]
  | .typeTransitivity context left middle right =>
      [.equalType context left middle, .equalType context middle right]
  | .termReflexivity _ _ _ => []
  | .termSymmetry context left right type =>
      [.equalTerm context left right type]
  | .termTransitivity context left middle right type =>
      [.equalTerm context left middle type,
        .equalTerm context middle right type]
  | .conversion context term source target =>
      [.hasType context term source, .equalType context source target]
  | .typeSigmaCongruence context domain left right =>
      [.equalType (context.append domain) left right]
  | .sigmaPairCongruence context _domain codomain first left right =>
      [.equalTerm context left right (codomain.instantiate first)]
  | .typePiCongruence context domain left right =>
      [.wellFormedType context domain,
        .equalType (context.append domain) left right]
  | .piAbstractionCongruence context domain left right codomain =>
      [.equalTerm (context.append domain) left right codomain]
  | .piApplicationCongruence
      context left right argument domain codomain =>
      [.equalTerm context left right (.pi domain codomain),
        .hasType context argument domain]
  | .sumLeftCongruence context left _right first second =>
      [.equalTerm context first second left]
  | .sumRightCongruence context _left right first second =>
      [.equalTerm context first second right]
  | .nondependentApplicationArgumentCongruence
      context domain result function left right =>
      [.hasType context function
          (.pi domain (result.rename (K1pRenaming.weaken _))),
        .equalTerm context left right domain]
  | .betaUnit context result case =>
      [.wellFormedType context result,
        .hasType context case result]
  | .betaPi context domain codomain body argument =>
      [.hasType (context.append domain) body codomain,
        .hasType context argument domain]
  | .betaPiTypedEndpoints context _domain codomain _body argument =>
      [.wellFormedContext context,
        .wellFormedType context (codomain.instantiate argument)]
  | .betaSigmaFirst context domain codomain first second
  | .betaSigmaSecond context domain codomain first second =>
      [.hasType context first domain,
        .hasType context second (codomain.instantiate first)]
  | .betaSumLeft context left right result leftCase rightCase value =>
      [.wellFormedType context result, .hasType context value left,
        .hasType (context.append left) leftCase
          (result.rename (K1pRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1pRenaming.weaken _))]
  | .betaSumRight context left right result leftCase rightCase value =>
      [.wellFormedType context result, .hasType context value right,
        .hasType (context.append left) leftCase
          (result.rename (K1pRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1pRenaming.weaken _))]
  | .betaIdentity context domain value motive reflexiveCase =>
      [.wellFormedType context domain, .hasType context value domain,
        .wellFormedType (identityMotiveContext context domain value) motive,
        .hasType context reflexiveCase
          (identityReflexiveType motive value)]
  | .betaW context code result step layer =>
      [.wellFormedPolynomial context code, .wellFormedType context result,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1pRenaming.weaken _))),
        .hasType context layer (code.action (.w code))]
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      [.wellFormedPolynomial context (.constant constant),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1pRenaming.weaken _))),
        .hasType context layer constant]
  | .betaPolynomialMapRecursive context source target function layer =>
      [.wellFormedPolynomial context .recursive,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1pRenaming.weaken _))),
        .hasType context layer source]
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1pRenaming.weaken _))),
        .hasType context layer (left.action source)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1pRenaming.weaken _))),
        .hasType context layer (right.action source)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.wellFormedPolynomial context (.product domain body),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1pRenaming.weaken _))),
        .hasType context layer
          ((K1pPolynomialCode.product domain body).action source)]

/-- Exact ordered premises calculated from a reified rule code.  Formation
authorities always occur first, followed by the premises specific to the
former or computation rule. -/
def premises {signature : K1pBindingSignature}
    (code : K1pRuleCode signature) : List (K1pJudgment signature) :=
  code.formationPrefix ++ code.specificPremises

/-- Exact conclusion calculated from a reified rule code. -/
def conclusion {signature : K1pBindingSignature} :
    K1pRuleCode signature → K1pJudgment signature
  | .contextEmpty => .wellFormedContext .empty
  | .contextExtend context type =>
      .wellFormedContext (context.append type)
  | .typeEmpty context => .wellFormedType context .empty
  | .typeUnit context => .wellFormedType context .unit
  | .typePi context domain codomain =>
      .wellFormedType context (.pi domain codomain)
  | .typeSigma context domain codomain =>
      .wellFormedType context (.sigma domain codomain)
  | .typeSum context left right => .wellFormedType context (.sum left right)
  | .typeIdentity context type left right =>
      .wellFormedType context (.identity type left right)
  | .typeRelation context symbol arguments =>
      .wellFormedType context (.relation symbol arguments)
  | .polynomialConstant context type =>
      .wellFormedPolynomial context (.constant type)
  | .polynomialRecursive context =>
      .wellFormedPolynomial context .recursive
  | .polynomialSum context left right =>
      .wellFormedPolynomial context (.sum left right)
  | .polynomialProduct context domain body =>
      .wellFormedPolynomial context (.product domain body)
  | .typeW context code => .wellFormedType context (.w code)
  | .variable context index =>
      .hasType context (.variable index) (context.lookup index)
  | .emptyElim context result absurd =>
      .hasType context (.emptyElim result absurd) result
  | .unitIntro context => .hasType context .unitIntro .unit
  | .unitElim context result case scrutinee =>
      .hasType context (.unitElim result case scrutinee) result
  | .abstraction context domain codomain body =>
      .hasType context (.abstraction domain body) (.pi domain codomain)
  | .application context _domain codomain function argument =>
      .hasType context (.application function argument)
        (codomain.instantiate argument)
  | .sigmaPair context domain codomain first second =>
      .hasType context (.pair first second) (.sigma domain codomain)
  | .sigmaFirst context domain _codomain pair =>
      .hasType context (.first pair) domain
  | .sigmaSecond context _domain codomain pair =>
      .hasType context (.second pair)
        (codomain.instantiate (.first pair))
  | .sumLeft context left right value =>
      .hasType context (.left right value) (.sum left right)
  | .sumRight context left right value =>
      .hasType context (.right left value) (.sum left right)
  | .sumElim context _ _ result scrutinee leftCase rightCase =>
      .hasType context (.sumElim result scrutinee leftCase rightCase) result
  | .refl context type value =>
      .hasType context (.refl value) (.identity type value value)
  | .identityElim context _domain left right proof motive reflexiveCase =>
      .hasType context
        (.identityElim motive reflexiveCase left right proof)
        (identityResultType motive right proof)
  | .wSup context code layer =>
      .hasType context (.wSup code layer) (.w code)
  | .polynomialMap context code source target function layer =>
      .hasType context
        (.polynomialMap code source target function layer)
        (code.action target)
  | .wRec context code result step tree =>
      .hasType context (.wRec code result step tree) result
  | .typeReflexivity context type =>
      .equalType context type type
  | .typeSymmetry context left right =>
      .equalType context right left
  | .typeTransitivity context left _ right =>
      .equalType context left right
  | .termReflexivity context term type =>
      .equalTerm context term term type
  | .termSymmetry context left right type =>
      .equalTerm context right left type
  | .termTransitivity context left _ right type =>
      .equalTerm context left right type
  | .conversion context term _ target =>
      .hasType context term target
  | .typeSigmaCongruence context domain left right =>
      .equalType context (.sigma domain left) (.sigma domain right)
  | .sigmaPairCongruence context domain codomain first left right =>
      .equalTerm context (.pair first left) (.pair first right)
        (.sigma domain codomain)
  | .typePiCongruence context domain left right =>
      .equalType context (.pi domain left) (.pi domain right)
  | .piAbstractionCongruence context domain left right codomain =>
      .equalTerm context
        (.abstraction domain left) (.abstraction domain right)
        (.pi domain codomain)
  | .piApplicationCongruence
      context left right argument _domain codomain =>
      .equalTerm context
        (.application left argument) (.application right argument)
        (codomain.instantiate argument)
  | .sumLeftCongruence context left right first second =>
      .equalTerm context (.left right first) (.left right second)
        (.sum left right)
  | .sumRightCongruence context left right first second =>
      .equalTerm context (.right left first) (.right left second)
        (.sum left right)
  | .nondependentApplicationArgumentCongruence
      context _domain result function left right =>
      .equalTerm context
        (.application function left) (.application function right) result
  | .betaUnit context result case =>
      .equalTerm context (.unitElim result case .unitIntro) case result
  | .betaPi context domain codomain body argument =>
      .equalTerm context
        (.application (.abstraction domain body) argument)
        (body.instantiate argument) (codomain.instantiate argument)
  | .betaPiTypedEndpoints context domain codomain body argument =>
      .equalTerm context
        (.application (.abstraction domain body) argument)
        (body.instantiate argument) (codomain.instantiate argument)
  | .betaSigmaFirst context domain _codomain first second =>
      .equalTerm context (.first (.pair first second)) first domain
  | .betaSigmaSecond context _domain codomain first second =>
      .equalTerm context (.second (.pair first second)) second
        (codomain.instantiate first)
  | .betaSumLeft context _ right result leftCase rightCase value =>
      .equalTerm context
        (.sumElim result (.left right value) leftCase rightCase)
        (leftCase.instantiate value) result
  | .betaSumRight context left _ result leftCase rightCase value =>
      .equalTerm context
        (.sumElim result (.right left value) leftCase rightCase)
        (rightCase.instantiate value) result
  | .betaIdentity context _ value motive reflexiveCase =>
      .equalTerm context
        (.identityElim motive reflexiveCase value value (.refl value))
        reflexiveCase
        (identityResultType motive value (.refl value))
  | .betaW context code result step layer =>
      .equalTerm context
        (.wRec code result step (.wSup code layer))
        (.application step
          (.polynomialMap code (.w code) result
            (wRecursiveFunction code result step) layer))
        result
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      .equalTerm context
        (.polynomialMap (.constant constant) source target function layer)
        layer constant
  | .betaPolynomialMapRecursive context source target function layer =>
      .equalTerm context
        (.polynomialMap .recursive source target function layer)
        (.application function layer) target
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      .equalTerm context
        (.polynomialMap (.sum left right) source target function
          (.left (right.action source) layer))
        (.left (right.action target)
          (.polynomialMap left source target function layer))
        ((K1pPolynomialCode.sum left right).action target)
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      .equalTerm context
        (.polynomialMap (.sum left right) source target function
          (.right (left.action source) layer))
        (.right (left.action target)
          (.polynomialMap right source target function layer))
        ((K1pPolynomialCode.sum left right).action target)
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      .equalTerm context
        (.polynomialMap (.product domain body) source target function layer)
        (polynomialProductMapResult domain body source target function layer)
        ((K1pPolynomialCode.product domain body).action target)

theorem premises_contextEmpty
    {signature : K1pBindingSignature} :
    premises (.contextEmpty : K1pRuleCode signature) = [] :=
  rfl

theorem premises_contextExtend
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (type : K1pRawType signature scope) :
    premises (.contextExtend context type) =
      [.wellFormedContext context, .wellFormedType context type] :=
  rfl

end K1pRuleCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.formationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleSupport.identityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleSupport.identityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleSupport.identityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleSupport.wRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleSupport.polynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.premises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.premises_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.premises_contextExtend
/- AXIOM_AUDIT_END -/
