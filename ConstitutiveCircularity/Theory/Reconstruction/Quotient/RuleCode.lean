import ConstitutiveCircularity.Theory.Reconstruction.Quotient.RuleSupport

/-!
# Reified rules of `K1q`

Every accepted rule shape is an inhabitant of `K1qRuleCode`.  Premises and
conclusion are calculated from that code.  No rule carries an arbitrary list
of judgments and no host predicate may add a rule outside this enumeration.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

namespace K1qRelationArguments

/-- Formation premises calculated from the exact typed relation arguments. -/
def formationPremises
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope arity : Nat}
    (context : K1qContext signature scope) :
    K1qRelationArguments signature scope arity →
      List (K1qJudgment signature)
  | .nil => []
  | .cons domain term tail =>
      .wellFormedType context domain ::
      .hasType context term domain ::
      tail.formationPremises context

end K1qRelationArguments

namespace K1qRuleSupport

/-- Context in which the motive of identity elimination is formed.  The first
new variable is the right endpoint and the second is its identity witness. -/
def identityMotiveContext
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (context : K1qContext signature scope)
    (domain : K1qRawType signature scope)
    (left : K1qRawTerm signature scope) :
    K1qContext signature (scope + 2) :=
  let endpointContext := context.append domain
  let liftedDomain := domain.rename (K1qRenaming.weaken scope)
  let liftedLeft := left.rename (K1qRenaming.weaken scope)
  let endpoint := K1qRawTerm.variable
    (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
  endpointContext.append (.identity liftedDomain liftedLeft endpoint)

/-- The based reflexive case expected by an identity motive. -/
def identityReflexiveType
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (motive : K1qRawType signature (scope + 2))
    (left : K1qRawTerm signature scope) :
    K1qRawType signature scope :=
  motive.instantiateTwo left (.refl left)

/-- The result of an identity motive at a received endpoint and witness. -/
def identityResultType
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (motive : K1qRawType signature (scope + 2))
    (right proof : K1qRawTerm signature scope) :
    K1qRawType signature scope :=
  motive.instantiateTwo right proof

/-- The recursive function passed through one polynomial layer in the `W`
computation rule. -/
def wRecursiveFunction
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (code : K1qPolynomialCode signature scope)
    (result : K1qRawType signature scope)
    (step : K1qRawTerm signature scope) : K1qRawTerm signature scope :=
  .abstraction (.w code)
    (.wRec (code.rename (K1qRenaming.weaken scope))
      (result.rename (K1qRenaming.weaken scope))
      (step.rename (K1qRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

def polynomialProductMapResult
    {base : ReconstructibleTheory} {signature : K1qSignature base}
    {scope : Nat}
    (domain : K1qRawType signature scope)
    (body : K1qPolynomialCode signature (scope + 1))
    (source target : K1qRawType signature scope)
    (function layer : K1qRawTerm signature scope) :
    K1qRawTerm signature scope :=
  .abstraction domain
    (.polynomialMap body
      (source.rename (K1qRenaming.weaken scope))
      (target.rename (K1qRenaming.weaken scope))
      (function.rename (K1qRenaming.weaken scope))
      (.application (layer.rename (K1qRenaming.weaken scope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)))

end K1qRuleSupport

/-- Positively enumerated formation, introduction, elimination and computation
rules of the first reconstructible fragment. -/
inductive K1qRuleCode
    {base : ReconstructibleTheory}
    (signature : K1qSignature base) : Type
  | contextEmpty
  | contextExtend {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRuleCode signature
  | typeEmpty {scope} : K1qContext signature scope → K1qRuleCode signature
  | typeUnit {scope} : K1qContext signature scope → K1qRuleCode signature
  | typePi {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) → K1qRuleCode signature
  | typeSigma {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) → K1qRuleCode signature
  | typeSum {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRuleCode signature
  | typeIdentity {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | typeRelation {scope}
      (context : K1qContext signature scope)
      (symbol : Fin base.signature.relationCount) :
      K1qRelationArguments signature scope
        (base.signature.relationArity symbol) → K1qRuleCode signature
  | polynomialConstant {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRuleCode signature
  | polynomialRecursive {scope} :
      K1qContext signature scope → K1qRuleCode signature
  | polynomialSum {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope →
      K1qPolynomialCode signature scope → K1qRuleCode signature
  | polynomialProduct {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qPolynomialCode signature (scope + 1) → K1qRuleCode signature
  | typeW {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope → K1qRuleCode signature
  | variable {scope} :
      (context : K1qContext signature scope) → Fin scope →
      K1qRuleCode signature
  | emptyElim {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | unitIntro {scope} : K1qContext signature scope → K1qRuleCode signature
  | unitElim {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | abstraction {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature (scope + 1) → K1qRuleCode signature
  | application {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | sigmaPair {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | sigmaFirst {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | sigmaSecond {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | sumLeft {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | sumRight {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | sumElim {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature (scope + 1) → K1qRuleCode signature
  | refl {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | identityElim {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawType signature (scope + 2) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | wSup {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | polynomialMap {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | wRec {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope →
      K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | typeReflexivity {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRuleCode signature
  | typeSymmetry {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRuleCode signature
  | typeTransitivity {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRuleCode signature
  | termReflexivity {scope} :
      K1qContext signature scope → K1qRawTerm signature scope →
      K1qRawType signature scope → K1qRuleCode signature
  | termSymmetry {scope} :
      K1qContext signature scope → K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRawType signature scope →
      K1qRuleCode signature
  | termTransitivity {scope} :
      K1qContext signature scope → K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRawType signature scope → K1qRuleCode signature
  | conversion {scope} :
      K1qContext signature scope → K1qRawTerm signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRuleCode signature
  | typeSigmaCongruence {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawType signature (scope + 1) → K1qRuleCode signature
  | sigmaPairCongruence {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | typePiCongruence {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawType signature (scope + 1) → K1qRuleCode signature
  | piAbstractionCongruence {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature (scope + 1) →
      K1qRawType signature (scope + 1) → K1qRuleCode signature
  | piApplicationCongruence {scope} :
      K1qContext signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) → K1qRuleCode signature
  | sumLeftCongruence {scope} :
      K1qContext signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | sumRightCongruence {scope} :
      K1qContext signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      K1qContext signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaUnit {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | betaPi {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | betaPiTypedEndpoints {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | betaSigmaFirst {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaSigmaSecond {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature (scope + 1) →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaSumLeft {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | betaSumRight {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature (scope + 1) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | betaIdentity {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawType signature (scope + 2) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | betaW {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope →
      K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaPolynomialMapConstant {scope} :
      K1qContext signature scope →
      K1qRawType signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      K1qContext signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope →
      K1qPolynomialCode signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      K1qContext signature scope →
      K1qPolynomialCode signature scope →
      K1qPolynomialCode signature scope →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | betaPolynomialMapProduct {scope} :
      K1qContext signature scope → K1qRawType signature scope →
      K1qPolynomialCode signature (scope + 1) →
      K1qRawType signature scope → K1qRawType signature scope →
      K1qRawTerm signature scope → K1qRawTerm signature scope →
      K1qRuleCode signature
  | typeQuotient {scope} :
      K1qContext signature scope →
      Fin signature.presentationCount → K1qRuleCode signature
  | quotientClass {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientLift {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientRead {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientElim {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientReadLift {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientLiftRead {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientClassNormalize {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientRelated {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientElimCompute {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientClassCongruence {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientLiftCongruence {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientReadCongruence {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientElimArgumentCongruence {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientClassBetaIdentity {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature
  | quotientFactorizationUnique {scope} :
      K1qContext signature scope →
      (symbol : Fin signature.presentationCount) →
      K1qRawType signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope →
      K1qRawTerm signature scope → K1qRuleCode signature

namespace K1qRuleCode

open K1qRuleSupport

/-- Formation authorities carried before the rule-specific premises.  They make
every inversion consume the received derivation rather than reconstructing a
parallel proof from its conclusion. -/
def formationPrefix {base : ReconstructibleTheory} {signature : K1qSignature base} :
    K1qRuleCode signature → List (K1qJudgment signature)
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
          ((K1qPolynomialCode.sum left right).action target),
        .hasType context
          (.left (right.action target)
            (.polynomialMap left source target function layer))
          ((K1qPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.hasType context
          (.polynomialMap (.sum left right) source target function
            (.right (left.action source) layer))
          ((K1qPolynomialCode.sum left right).action target),
        .hasType context
          (.right (left.action target)
            (.polynomialMap right source target function layer))
          ((K1qPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.hasType context
          (.polynomialMap (.product domain body) source target function layer)
          ((K1qPolynomialCode.product domain body).action target),
        .hasType context
          (polynomialProductMapResult domain body source target function layer)
          ((K1qPolynomialCode.product domain body).action target)]
  | .typeQuotient context _ =>
      [.wellFormedContext context]
  | .quotientClass context symbol _source =>
      [.wellFormedContext context,
        .wellFormedType context (.quotient symbol)]
  | .quotientLift context symbol _normal =>
      [.wellFormedContext context,
        .wellFormedType context (.quotient symbol)]
  | .quotientRead context symbol _quotient =>
      [.wellFormedContext context,
        .wellFormedType context
          (k1qPresentationNormal signature symbol _)]
  | .quotientElim context _symbol result _map _respects _quotient =>
      [.wellFormedContext context, .wellFormedType context result]
  | .quotientReadLift context symbol normal =>
      [.hasType context (.quotientRead symbol (.quotientLift symbol normal))
          (k1qPresentationNormal signature symbol _),
        .hasType context normal (k1qPresentationNormal signature symbol _)]
  | .quotientLiftRead context symbol quotient =>
      [.hasType context (.quotientLift symbol (.quotientRead symbol quotient))
          (.quotient symbol),
        .hasType context quotient (.quotient symbol)]
  | .quotientClassNormalize context symbol source =>
      [.hasType context (.quotientClass symbol source) (.quotient symbol),
        .hasType context
          (.quotientLift symbol
            (.application (k1qPresentationNormalize signature symbol _)
              source))
          (.quotient symbol)]
  | .quotientRelated context symbol left right _witness =>
      [.wellFormedContext context,
        .wellFormedType context
          (.identity (.quotient symbol)
            (.quotientClass symbol left) (.quotientClass symbol right))]
  | .quotientElimCompute context symbol result map respects quotient =>
      [.hasType context (.quotientElim symbol result map respects quotient)
          result,
        .hasType context
          (.application map
            (.application (k1qPresentationRepresentative signature symbol _)
              (.quotientRead symbol quotient))) result]
  | .quotientClassCongruence context symbol left right =>
      [.hasType context (.quotientClass symbol left) (.quotient symbol),
        .hasType context (.quotientClass symbol right) (.quotient symbol)]
  | .quotientLiftCongruence context symbol left right =>
      [.hasType context (.quotientLift symbol left) (.quotient symbol),
        .hasType context (.quotientLift symbol right) (.quotient symbol)]
  | .quotientReadCongruence context symbol left right =>
      [.hasType context (.quotientRead symbol left)
          (k1qPresentationNormal signature symbol _),
        .hasType context (.quotientRead symbol right)
          (k1qPresentationNormal signature symbol _)]
  | .quotientElimArgumentCongruence
      context symbol result map respects left right =>
      [.hasType context (.quotientElim symbol result map respects left) result,
        .hasType context (.quotientElim symbol result map respects right) result]
  | .quotientClassBetaIdentity
      context symbol result map respects source =>
      [.wellFormedContext context,
        .wellFormedType context
          (.identity result
            (.quotientElim symbol result map respects
              (.quotientClass symbol source))
            (.application map source))]
  | .quotientFactorizationUnique
      context symbol result map candidate _commutes normal =>
      [.wellFormedContext context,
        .wellFormedType context
          (.identity result (.application candidate normal)
            (quotientCanonicalFactorizationValue signature symbol map normal))]

/-- Rule-specific premises calculated from a reified rule code. -/
def specificPremises {base : ReconstructibleTheory} {signature : K1qSignature base} :
    K1qRuleCode signature → List (K1qJudgment signature)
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
      [.hasType context case result, .hasType context scrutinee .unit]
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
          (result.rename (K1qRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1qRenaming.weaken _))]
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
          (.pi source (target.rename (K1qRenaming.weaken _))),
        .hasType context layer (code.action source)]
  | .wRec context code result step tree =>
      [.wellFormedPolynomial context code,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1qRenaming.weaken _))),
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
          (.pi domain (result.rename (K1qRenaming.weaken _))),
        .equalTerm context left right domain]
  | .betaUnit context result case =>
      [.wellFormedType context result, .hasType context case result]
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
          (result.rename (K1qRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1qRenaming.weaken _))]
  | .betaSumRight context left right result leftCase rightCase value =>
      [.wellFormedType context result, .hasType context value right,
        .hasType (context.append left) leftCase
          (result.rename (K1qRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1qRenaming.weaken _))]
  | .betaIdentity context domain value motive reflexiveCase =>
      [.wellFormedType context domain, .hasType context value domain,
        .wellFormedType (identityMotiveContext context domain value) motive,
        .hasType context reflexiveCase
          (identityReflexiveType motive value)]
  | .betaW context code result step layer =>
      [.wellFormedPolynomial context code, .wellFormedType context result,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1qRenaming.weaken _))),
        .hasType context layer (code.action (.w code))]
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      [.wellFormedPolynomial context (.constant constant),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1qRenaming.weaken _))),
        .hasType context layer constant]
  | .betaPolynomialMapRecursive context source target function layer =>
      [.wellFormedPolynomial context .recursive,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1qRenaming.weaken _))),
        .hasType context layer source]
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1qRenaming.weaken _))),
        .hasType context layer (left.action source)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1qRenaming.weaken _))),
        .hasType context layer (right.action source)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.wellFormedPolynomial context (.product domain body),
        .wellFormedType context source, .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1qRenaming.weaken _))),
        .hasType context layer
          ((K1qPolynomialCode.product domain body).action source)]
  | .typeQuotient _ _ => []
  | .quotientClass context symbol source =>
      [.hasType context source (k1qPresentationSource signature symbol _)]
  | .quotientLift context symbol normal =>
      [.hasType context normal (k1qPresentationNormal signature symbol _)]
  | .quotientRead context symbol quotient =>
      [.hasType context quotient (.quotient symbol)]
  | .quotientElim context symbol result map respects quotient =>
      [.wellFormedType context result,
        .hasType context map (quotientMapType signature symbol result),
        .hasType context respects
          (quotientRespectsType signature symbol result map),
        .hasType context quotient (.quotient symbol)]
  | .quotientReadLift context symbol normal =>
      [.hasType context normal (k1qPresentationNormal signature symbol _)]
  | .quotientLiftRead context symbol quotient =>
      [.hasType context quotient (.quotient symbol)]
  | .quotientClassNormalize context symbol source =>
      [.hasType context source (k1qPresentationSource signature symbol _)]
  | .quotientRelated context symbol left right witness =>
      [.hasType context left (k1qPresentationSource signature symbol _),
        .hasType context right (k1qPresentationSource signature symbol _),
        .hasType context witness
          ((k1qPresentationRelated signature symbol _).instantiateTwo
            left right)]
  | .quotientElimCompute context symbol result map respects quotient =>
      [.wellFormedType context result,
        .hasType context map (quotientMapType signature symbol result),
        .hasType context respects
          (quotientRespectsType signature symbol result map),
        .hasType context quotient (.quotient symbol)]
  | .quotientClassCongruence context symbol left right =>
      [.equalTerm context left right
        (k1qPresentationSource signature symbol _)]
  | .quotientLiftCongruence context symbol left right =>
      [.equalTerm context left right
        (k1qPresentationNormal signature symbol _)]
  | .quotientReadCongruence context symbol left right =>
      [.equalTerm context left right (.quotient symbol)]
  | .quotientElimArgumentCongruence
      context symbol result map respects left right =>
      [.wellFormedType context result,
        .hasType context map (quotientMapType signature symbol result),
        .hasType context respects
          (quotientRespectsType signature symbol result map),
        .equalTerm context left right (.quotient symbol)]
  | .quotientClassBetaIdentity
      context symbol result map respects source =>
      [.wellFormedType context result,
        .hasType context map (quotientMapType signature symbol result),
        .hasType context respects
          (quotientRespectsType signature symbol result map),
        .hasType context source (k1qPresentationSource signature symbol _)]
  | .quotientFactorizationUnique
      context symbol result map candidate commutes normal =>
      [.wellFormedType context result,
        .hasType context map (quotientMapType signature symbol result),
        .hasType context candidate
          (quotientFactorizationCandidateType signature symbol result),
        .hasType context commutes
          (quotientFactorizationCommutesType signature symbol result map candidate),
        .hasType context normal (k1qPresentationNormal signature symbol _)]

/-- Exact ordered premises calculated from a reified rule code.  Formation
authorities always occur first, followed by the premises specific to the
former or computation rule. -/
def premises {base : ReconstructibleTheory} {signature : K1qSignature base}
    (code : K1qRuleCode signature) : List (K1qJudgment signature) :=
  code.formationPrefix ++ code.specificPremises

/-- Exact conclusion calculated from a reified rule code. -/
def conclusion {base : ReconstructibleTheory} {signature : K1qSignature base} :
    K1qRuleCode signature → K1qJudgment signature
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
        ((K1qPolynomialCode.sum left right).action target)
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      .equalTerm context
        (.polynomialMap (.sum left right) source target function
          (.right (left.action source) layer))
        (.right (left.action target)
          (.polynomialMap right source target function layer))
        ((K1qPolynomialCode.sum left right).action target)
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      .equalTerm context
        (.polynomialMap (.product domain body) source target function layer)
        (polynomialProductMapResult domain body source target function layer)
        ((K1qPolynomialCode.product domain body).action target)
  | .typeQuotient context symbol =>
      .wellFormedType context (.quotient symbol)
  | .quotientClass context symbol source =>
      .hasType context (.quotientClass symbol source) (.quotient symbol)
  | .quotientLift context symbol normal =>
      .hasType context (.quotientLift symbol normal) (.quotient symbol)
  | .quotientRead context symbol quotient =>
      .hasType context (.quotientRead symbol quotient)
        (k1qPresentationNormal signature symbol _)
  | .quotientElim context symbol result map respects quotient =>
      .hasType context (.quotientElim symbol result map respects quotient)
        (quotientEliminatorResultType signature symbol result map quotient)
  | .quotientReadLift context symbol normal =>
      .equalTerm context
        (.quotientRead symbol (.quotientLift symbol normal)) normal
        (k1qPresentationNormal signature symbol _)
  | .quotientLiftRead context symbol quotient =>
      .equalTerm context
        (.quotientLift symbol (.quotientRead symbol quotient)) quotient
        (.quotient symbol)
  | .quotientClassNormalize context symbol source =>
      .equalTerm context (.quotientClass symbol source)
        (.quotientLift symbol
          (.application (k1qPresentationNormalize signature symbol _) source))
        (.quotient symbol)
  | .quotientRelated context symbol left right witness =>
      .hasType context (.quotientRelated symbol left right witness)
        (.identity (.quotient symbol)
          (.quotientClass symbol left) (.quotientClass symbol right))
  | .quotientElimCompute context symbol result map respects quotient =>
      .equalTerm context (.quotientElim symbol result map respects quotient)
        (.application map
          (.application (k1qPresentationRepresentative signature symbol _)
            (.quotientRead symbol quotient))) result
  | .quotientClassCongruence context symbol left right =>
      .equalTerm context (.quotientClass symbol left)
        (.quotientClass symbol right) (.quotient symbol)
  | .quotientLiftCongruence context symbol left right =>
      .equalTerm context (.quotientLift symbol left)
        (.quotientLift symbol right) (.quotient symbol)
  | .quotientReadCongruence context symbol left right =>
      .equalTerm context (.quotientRead symbol left)
        (.quotientRead symbol right)
        (k1qPresentationNormal signature symbol _)
  | .quotientElimArgumentCongruence
      context symbol result map respects left right =>
      .equalTerm context (.quotientElim symbol result map respects left)
        (.quotientElim symbol result map respects right) result
  | .quotientClassBetaIdentity
      context symbol result map respects source =>
      .hasType context
        (quotientClassBetaProof signature symbol respects source)
        (.identity result
          (.quotientElim symbol result map respects
            (.quotientClass symbol source))
          (.application map source))
  | .quotientFactorizationUnique
      context symbol result map candidate commutes normal =>
      .hasType context
        (quotientFactorizationUniqueProof signature symbol result map
          candidate commutes normal)
        (.identity result (.application candidate normal)
          (quotientCanonicalFactorizationValue signature symbol map normal))

theorem premises_contextEmpty
    {base : ReconstructibleTheory} {signature : K1qSignature base} :
    premises (.contextEmpty : K1qRuleCode signature) = [] :=
  rfl

theorem premises_contextExtend
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (context : K1qContext signature scope)
    (type : K1qRawType signature scope) :
    premises (.contextExtend context type) =
      [.wellFormedContext context, .wellFormedType context type] :=
  rfl

end K1qRuleCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.formationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleSupport.identityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleSupport.identityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleSupport.identityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleSupport.wRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleSupport.polynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleCode.premises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleCode.conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleCode.premises_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRuleCode.premises_contextExtend
/- AXIOM_AUDIT_END -/
