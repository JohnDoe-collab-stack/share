import ConstitutiveCircularity.Theory.Reconstruction.Universe.RuleSupport

/-!
# Reified rules of `K1u`

Every accepted rule shape is an inhabitant of `K1uRuleCode`.  Premises and
conclusion are calculated from that code.  No rule carries an arbitrary list
of judgments and no host predicate may add a rule outside this enumeration.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

namespace K1uRelationArguments

/-- Formation premises calculated from the exact typed relation arguments. -/
def formationPremises
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope arity : Nat}
    (context : K1uContext signature scope) :
    K1uRelationArguments signature scope arity →
      List (K1uJudgment signature)
  | .nil => []
  | .cons domain term tail =>
      .wellFormedType context domain ::
      .hasType context term domain ::
      tail.formationPremises context

end K1uRelationArguments

namespace K1uRuleSupport

/-- Context in which the motive of identity elimination is formed.  The first
new variable is the right endpoint and the second is its identity witness. -/
def identityMotiveContext
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (context : K1uContext signature scope)
    (domain : K1uRawType signature scope)
    (left : K1uRawTerm signature scope) :
    K1uContext signature (scope + 2) :=
  let endpointContext := context.append domain
  let liftedDomain := domain.rename (K1uRenaming.weaken scope)
  let liftedLeft := left.rename (K1uRenaming.weaken scope)
  let endpoint := K1uRawTerm.variable
    (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
  endpointContext.append (.identity liftedDomain liftedLeft endpoint)

/-- The based reflexive case expected by an identity motive. -/
def identityReflexiveType
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (motive : K1uRawType signature (scope + 2))
    (left : K1uRawTerm signature scope) :
    K1uRawType signature scope :=
  motive.instantiateTwo left (.refl left)

/-- The result of an identity motive at a received endpoint and witness. -/
def identityResultType
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (motive : K1uRawType signature (scope + 2))
    (right proof : K1uRawTerm signature scope) :
    K1uRawType signature scope :=
  motive.instantiateTwo right proof

/-- The recursive function passed through one polynomial layer in the `W`
computation rule. -/
def wRecursiveFunction
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (code : K1uPolynomialCode signature scope)
    (result : K1uRawType signature scope)
    (step : K1uRawTerm signature scope) : K1uRawTerm signature scope :=
  .abstraction (.w code)
    (.wRec (code.rename (K1uRenaming.weaken scope))
      (result.rename (K1uRenaming.weaken scope))
      (step.rename (K1uRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

def polynomialProductMapResult
    {base : ReconstructibleTheory} {signature : K1uSignature base}
    {scope : Nat}
    (domain : K1uRawType signature scope)
    (body : K1uPolynomialCode signature (scope + 1))
    (source target : K1uRawType signature scope)
    (function layer : K1uRawTerm signature scope) : K1uRawTerm signature scope :=
  .abstraction domain
    (.polynomialMap body
      (source.rename (K1uRenaming.weaken scope))
      (target.rename (K1uRenaming.weaken scope))
      (function.rename (K1uRenaming.weaken scope))
      (.application (layer.rename (K1uRenaming.weaken scope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)))

end K1uRuleSupport

/-- Positively enumerated formation, introduction, elimination and computation
rules of the first reconstructible fragment. -/
inductive K1uRuleCode
    {base : ReconstructibleTheory}
    (signature : K1uSignature base) : Type
  | contextEmpty
  | contextExtend {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRuleCode signature
  | typeEmpty {scope} : K1uContext signature scope → K1uRuleCode signature
  | typeUnit {scope} : K1uContext signature scope → K1uRuleCode signature
  | typePi {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) → K1uRuleCode signature
  | typeSigma {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) → K1uRuleCode signature
  | typeSum {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRuleCode signature
  | typeIdentity {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | typeRelation {scope}
      (context : K1uContext signature scope)
      (symbol : Fin base.signature.relationCount) :
      K1uRelationArguments signature scope
        (base.signature.relationArity symbol) → K1uRuleCode signature
  | polynomialConstant {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRuleCode signature
  | polynomialRecursive {scope} :
      K1uContext signature scope → K1uRuleCode signature
  | polynomialSum {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope →
      K1uPolynomialCode signature scope → K1uRuleCode signature
  | polynomialProduct {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uPolynomialCode signature (scope + 1) → K1uRuleCode signature
  | typeW {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope → K1uRuleCode signature
  | variable {scope} :
      (context : K1uContext signature scope) → Fin scope →
      K1uRuleCode signature
  | emptyElim {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRuleCode signature
  | unitIntro {scope} : K1uContext signature scope → K1uRuleCode signature
  | unitElim {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | abstraction {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature (scope + 1) → K1uRuleCode signature
  | application {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | sigmaPair {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | sigmaFirst {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | sigmaSecond {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | sumLeft {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | sumRight {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | sumElim {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature (scope + 1) → K1uRuleCode signature
  | refl {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRuleCode signature
  | identityElim {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRawTerm signature scope →
      K1uRawType signature (scope + 2) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | wSup {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope →
      K1uRawTerm signature scope → K1uRuleCode signature
  | polynomialMap {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | wRec {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope →
      K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | typeReflexivity {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRuleCode signature
  | typeSymmetry {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRuleCode signature
  | typeTransitivity {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRuleCode signature
  | termReflexivity {scope} :
      K1uContext signature scope → K1uRawTerm signature scope →
      K1uRawType signature scope → K1uRuleCode signature
  | termSymmetry {scope} :
      K1uContext signature scope → K1uRawTerm signature scope →
      K1uRawTerm signature scope → K1uRawType signature scope →
      K1uRuleCode signature
  | termTransitivity {scope} :
      K1uContext signature scope → K1uRawTerm signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRawType signature scope → K1uRuleCode signature
  | conversion {scope} :
      K1uContext signature scope → K1uRawTerm signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRuleCode signature
  | typeSigmaCongruence {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawType signature (scope + 1) → K1uRuleCode signature
  | sigmaPairCongruence {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRawTerm signature scope → K1uRuleCode signature
  | typePiCongruence {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawType signature (scope + 1) → K1uRuleCode signature
  | piAbstractionCongruence {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature (scope + 1) →
      K1uRawType signature (scope + 1) → K1uRuleCode signature
  | piApplicationCongruence {scope} :
      K1uContext signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRawTerm signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) → K1uRuleCode signature
  | sumLeftCongruence {scope} :
      K1uContext signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | sumRightCongruence {scope} :
      K1uContext signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      K1uContext signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaUnit {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRuleCode signature
  | betaPi {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | betaPiTypedEndpoints {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | betaSigmaFirst {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaSigmaSecond {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature (scope + 1) →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaSumLeft {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | betaSumRight {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature (scope + 1) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | betaIdentity {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope →
      K1uRawType signature (scope + 2) →
      K1uRawTerm signature scope → K1uRuleCode signature
  | betaW {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope →
      K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaPolynomialMapConstant {scope} :
      K1uContext signature scope →
      K1uRawType signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      K1uContext signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope →
      K1uPolynomialCode signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      K1uContext signature scope →
      K1uPolynomialCode signature scope →
      K1uPolynomialCode signature scope →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | betaPolynomialMapProduct {scope} :
      K1uContext signature scope → K1uRawType signature scope →
      K1uPolynomialCode signature (scope + 1) →
      K1uRawType signature scope → K1uRawType signature scope →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | typeUniverse {scope} : K1uContext signature scope →
      TowerLevel → K1uRuleCode signature
  | typeEl {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uRuleCode signature
  | codeEmpty {scope} : K1uContext signature scope →
      TowerLevel → K1uRuleCode signature
  | codeUnit {scope} : K1uContext signature scope →
      TowerLevel → K1uRuleCode signature
  | codeSum {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uCanonicalCode signature scope level → K1uRuleCode signature
  | codePi {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uCanonicalCode signature (scope + 1) level → K1uRuleCode signature
  | codeSigma {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uCanonicalCode signature (scope + 1) level → K1uRuleCode signature
  | codeIdentity {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | codeLift {scope} : K1uContext signature scope →
      (lower : TowerLevel) → K1uCanonicalCode signature scope lower →
      K1uRuleCode signature
  | codeLowerUniverse {scope} : K1uContext signature scope →
      TowerLevel → K1uRuleCode signature
  | quote {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uRuleCode signature
  | elEmptyCompute {scope} : K1uContext signature scope →
      TowerLevel → K1uRuleCode signature
  | elUnitCompute {scope} : K1uContext signature scope →
      TowerLevel → K1uRuleCode signature
  | elSumCompute {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uCanonicalCode signature scope level → K1uRuleCode signature
  | elPiCompute {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uCanonicalCode signature (scope + 1) level → K1uRuleCode signature
  | elSigmaCompute {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uCanonicalCode signature (scope + 1) level → K1uRuleCode signature
  | elIdentityCompute {scope} : K1uContext signature scope →
      (level : TowerLevel) → K1uCanonicalCode signature scope level →
      K1uRawTerm signature scope → K1uRawTerm signature scope →
      K1uRuleCode signature
  | elLiftCompute {scope} : K1uContext signature scope →
      (lower : TowerLevel) → K1uCanonicalCode signature scope lower →
      K1uRuleCode signature
  | elLowerUniverseCompute {scope} : K1uContext signature scope →
      TowerLevel → K1uRuleCode signature

namespace K1uRuleCode

open K1uRuleSupport

/-- Formation authorities carried before the rule-specific premises.  They make
every inversion consume the received derivation rather than reconstructing a
parallel proof from its conclusion. -/
def formationPrefix {base : ReconstructibleTheory} {signature : K1uSignature base} :
    K1uRuleCode signature → List (K1uJudgment signature)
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
          ((K1uPolynomialCode.sum left right).action target),
        .hasType context
          (.left (right.action target)
            (.polynomialMap left source target function layer))
          ((K1uPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.hasType context
          (.polynomialMap (.sum left right) source target function
            (.right (left.action source) layer))
          ((K1uPolynomialCode.sum left right).action target),
        .hasType context
          (.right (left.action target)
            (.polynomialMap right source target function layer))
          ((K1uPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.hasType context
          (.polynomialMap (.product domain body) source target function layer)
          ((K1uPolynomialCode.product domain body).action target),
        .hasType context
          (polynomialProductMapResult domain body source target function layer)
          ((K1uPolynomialCode.product domain body).action target)]
  | .typeUniverse context _ | .typeEl context _ _
  | .codeEmpty context _ | .codeUnit context _
  | .codeSum context _ _ _ | .codePi context _ _ _
  | .codeSigma context _ _ _ | .codeIdentity context _ _ _ _
  | .codeLift context _ _ | .codeLowerUniverse context _ =>
      [.wellFormedContext context]
  | .quote context level _ =>
      [.wellFormedContext context, .wellFormedType context (.universe level)]
  | .elEmptyCompute context level =>
      [.wellFormedType context (.el (.empty (level := level))),
        .wellFormedType context .empty]
  | .elUnitCompute context level =>
      [.wellFormedType context (.el (.unit (level := level))),
        .wellFormedType context .unit]
  | .elSumCompute context _ left right =>
      [.wellFormedType context (.el (.sum left right)),
        .wellFormedType context (k1uElSum left right)]
  | .elPiCompute context _ domain codomain =>
      [.wellFormedType context (.el (.pi domain codomain)),
        .wellFormedType context (k1uElPi domain codomain)]
  | .elSigmaCompute context _ domain codomain =>
      [.wellFormedType context (.el (.sigma domain codomain)),
        .wellFormedType context (k1uElSigma domain codomain)]
  | .elIdentityCompute context _ domain left right =>
      [.wellFormedType context (.el (.identity domain left right)),
        .wellFormedType context (k1uElIdentity domain left right)]
  | .elLiftCompute context lower code =>
      [.wellFormedType context (.el (.lift lower code)),
        .wellFormedType context (.el code)]
  | .elLowerUniverseCompute context lower =>
      [.wellFormedType context (.el (.lowerUniverse lower)),
        .wellFormedType context (.universe lower)]

/-- Rule-specific premises calculated from a reified rule code. -/
def specificPremises {base : ReconstructibleTheory} {signature : K1uSignature base} :
    K1uRuleCode signature → List (K1uJudgment signature)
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
          (result.rename (K1uRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1uRenaming.weaken _))]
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
          (.pi source (target.rename (K1uRenaming.weaken _))),
        .hasType context layer (code.action source)]
  | .wRec context code result step tree =>
      [.wellFormedPolynomial context code,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1uRenaming.weaken _))),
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
          (.pi domain (result.rename (K1uRenaming.weaken _))),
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
          (result.rename (K1uRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1uRenaming.weaken _))]
  | .betaSumRight context left right result leftCase rightCase value =>
      [.wellFormedType context result, .hasType context value right,
        .hasType (context.append left) leftCase
          (result.rename (K1uRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1uRenaming.weaken _))]
  | .betaIdentity context domain value motive reflexiveCase =>
      [.wellFormedType context domain, .hasType context value domain,
        .wellFormedType (identityMotiveContext context domain value) motive,
        .hasType context reflexiveCase
          (identityReflexiveType motive value)]
  | .betaW context code result step layer =>
      [.wellFormedPolynomial context code, .wellFormedType context result,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1uRenaming.weaken _))),
        .hasType context layer (code.action (.w code))]
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      [.wellFormedPolynomial context (.constant constant),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1uRenaming.weaken _))),
        .hasType context layer constant]
  | .betaPolynomialMapRecursive context source target function layer =>
      [.wellFormedPolynomial context .recursive,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1uRenaming.weaken _))),
        .hasType context layer source]
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1uRenaming.weaken _))),
        .hasType context layer (left.action source)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1uRenaming.weaken _))),
        .hasType context layer (right.action source)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.wellFormedPolynomial context (.product domain body),
        .wellFormedType context source, .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1uRenaming.weaken _))),
        .hasType context layer
          ((K1uPolynomialCode.product domain body).action source)]
  | .typeUniverse _ _ | .codeEmpty _ _ | .codeUnit _ _
  | .codeLowerUniverse _ _ | .elEmptyCompute _ _
  | .elUnitCompute _ _ | .elLowerUniverseCompute _ _ => []
  | .typeEl context _ code | .quote context _ code =>
      [.wellFormedCode context code]
  | .codeSum context _ left right
  | .elSumCompute context _ left right =>
      [.wellFormedCode context left, .wellFormedCode context right]
  | .codePi context _ domain codomain
  | .codeSigma context _ domain codomain
  | .elPiCompute context _ domain codomain
  | .elSigmaCompute context _ domain codomain =>
      [.wellFormedCode context domain,
        .wellFormedCode (k1uCodeBodyContext context domain) codomain]
  | .codeIdentity context _ domain left right
  | .elIdentityCompute context _ domain left right =>
      [.wellFormedCode context domain,
        .hasType context left (.el domain),
        .hasType context right (.el domain)]
  | .codeLift context _ code | .elLiftCompute context _ code =>
      [.wellFormedCode context code]

/-- Exact ordered premises calculated from a reified rule code.  Formation
authorities always occur first, followed by the premises specific to the
former or computation rule. -/
def premises {base : ReconstructibleTheory} {signature : K1uSignature base}
    (code : K1uRuleCode signature) : List (K1uJudgment signature) :=
  code.formationPrefix ++ code.specificPremises

/-- Exact conclusion calculated from a reified rule code. -/
def conclusion {base : ReconstructibleTheory} {signature : K1uSignature base} :
    K1uRuleCode signature → K1uJudgment signature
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
        ((K1uPolynomialCode.sum left right).action target)
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      .equalTerm context
        (.polynomialMap (.sum left right) source target function
          (.right (left.action source) layer))
        (.right (left.action target)
          (.polynomialMap right source target function layer))
        ((K1uPolynomialCode.sum left right).action target)
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      .equalTerm context
        (.polynomialMap (.product domain body) source target function layer)
        (polynomialProductMapResult domain body source target function layer)
        ((K1uPolynomialCode.product domain body).action target)
  | .typeUniverse context level =>
      .wellFormedType context (.universe level)
  | .typeEl context _ code => .wellFormedType context (.el code)
  | .codeEmpty context level =>
      .wellFormedCode context (.empty (level := level))
  | .codeUnit context level =>
      .wellFormedCode context (.unit (level := level))
  | .codeSum context _ left right =>
      .wellFormedCode context (.sum left right)
  | .codePi context _ domain codomain =>
      .wellFormedCode context (.pi domain codomain)
  | .codeSigma context _ domain codomain =>
      .wellFormedCode context (.sigma domain codomain)
  | .codeIdentity context _ domain left right =>
      .wellFormedCode context (.identity domain left right)
  | .codeLift context lower code =>
      .wellFormedCode context (.lift lower code)
  | .codeLowerUniverse context lower =>
      .wellFormedCode context (.lowerUniverse lower)
  | .quote context level code =>
      .hasType context (.quote code) (.universe level)
  | .elEmptyCompute context level =>
      .equalType context (.el (.empty (level := level))) .empty
  | .elUnitCompute context level =>
      .equalType context (.el (.unit (level := level))) .unit
  | .elSumCompute context _ left right =>
      .equalType context (.el (.sum left right)) (k1uElSum left right)
  | .elPiCompute context _ domain codomain =>
      .equalType context (.el (.pi domain codomain)) (k1uElPi domain codomain)
  | .elSigmaCompute context _ domain codomain =>
      .equalType context (.el (.sigma domain codomain))
        (k1uElSigma domain codomain)
  | .elIdentityCompute context _ domain left right =>
      .equalType context (.el (.identity domain left right))
        (k1uElIdentity domain left right)
  | .elLiftCompute context lower code =>
      .equalType context (.el (.lift lower code)) (.el code)
  | .elLowerUniverseCompute context lower =>
      .equalType context (.el (.lowerUniverse lower)) (.universe lower)

theorem premises_contextEmpty
    {base : ReconstructibleTheory} {signature : K1uSignature base} :
    premises (.contextEmpty : K1uRuleCode signature) = [] :=
  rfl

theorem premises_contextExtend
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (context : K1uContext signature scope)
    (type : K1uRawType signature scope) :
    premises (.contextExtend context type) =
      [.wellFormedContext context, .wellFormedType context type] :=
  rfl

end K1uRuleCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRelationArguments.formationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleSupport.identityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleSupport.identityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleSupport.identityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleSupport.wRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleSupport.polynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleCode.premises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleCode.conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleCode.premises_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uRuleCode.premises_contextExtend
/- AXIOM_AUDIT_END -/
