import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.RawJudgment

/-!
# Reified rules of `K₁∞`

The 60 base rule schemes are re-instantiated over the whole extended syntax,
so they apply in contexts containing `ν`, `out`, and `coiter`. Seven additional
constructors enumerate precisely the coinductive extension. Premises and
conclusions are calculated from the positive code.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ReconstructiveDependent

namespace ReferenceCoinductiveRelationArguments

/-- Formation premises calculated from the exact typed relation arguments. -/
def formationPremises
        {signature : ReferenceCoinductiveSignature} {scope arity : Nat}
    (context : ReferenceCoinductiveContext signature scope) :
    ReferenceCoinductiveRelationArguments signature scope arity →
      List (ReferenceCoinductiveJudgment signature)
  | .nil => []
  | .cons domain term tail =>
      .wellFormedType context domain ::
      .hasType context term domain ::
      tail.formationPremises context

end ReferenceCoinductiveRelationArguments

namespace ReferenceCoinductiveRuleSupport

/-- Context in which the motive of identity elimination is formed.  The first
new variable is the right endpoint and the second is its identity witness. -/
def identityMotiveContext
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (domain : ReferenceCoinductiveType signature scope)
    (left : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveContext signature (scope + 2) :=
  let endpointContext := context.append domain
  let liftedDomain := domain.rename (ReferenceCoinductiveRenaming.weaken scope)
  let liftedLeft := left.rename (ReferenceCoinductiveRenaming.weaken scope)
  let endpoint := ReferenceCoinductiveTerm.variable
    (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
  endpointContext.append (.identity liftedDomain liftedLeft endpoint)

/-- The based reflexive case expected by an identity motive. -/
def identityReflexiveType
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (motive : ReferenceCoinductiveType signature (scope + 2))
    (left : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveType signature scope :=
  motive.instantiateTwo left (.refl left)

/-- The result of an identity motive at a received endpoint and witness. -/
def identityResultType
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (motive : ReferenceCoinductiveType signature (scope + 2))
    (right proof : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveType signature scope :=
  motive.instantiateTwo right proof

/-- The recursive function passed through one polynomial layer in the `W`
computation rule. -/
def wRecursiveFunction
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (code : ReferenceCoinductivePolynomial signature scope)
    (result : ReferenceCoinductiveType signature scope)
    (step : ReferenceCoinductiveTerm signature scope) : ReferenceCoinductiveTerm signature scope :=
  .abstraction (.w code)
    (.wRec (code.rename (ReferenceCoinductiveRenaming.weaken scope))
      (result.rename (ReferenceCoinductiveRenaming.weaken scope))
      (step.rename (ReferenceCoinductiveRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

/-- Pointwise result of mapping through a dependent-product polynomial. -/
def polynomialProductMapResult
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (domain : ReferenceCoinductiveType signature scope)
    (body : ReferenceCoinductivePolynomial signature (scope + 1))
    (source target : ReferenceCoinductiveType signature scope)
    (function layer : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveTerm signature scope :=
  .abstraction domain
    (.polynomialMap body
      (source.rename (ReferenceCoinductiveRenaming.weaken scope))
      (target.rename (ReferenceCoinductiveRenaming.weaken scope))
      (function.rename (ReferenceCoinductiveRenaming.weaken scope))
      (.application (layer.rename (ReferenceCoinductiveRenaming.weaken scope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)))


/-- The received closed base polynomial transported to the exact scope. -/
def basePolynomialAt
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (_context : ReferenceCoinductiveContext signature scope)
    (symbol : Fin signature.coalgebraCount) :
    ReferencePolynomial signature.base scope :=
  (signature.polynomial symbol).rename (fun index => Fin.elim0 index)

/-- The transported base polynomial embedded into the extended syntax. -/
def coinductivePolynomialAt
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (symbol : Fin signature.coalgebraCount) :
    ReferenceCoinductivePolynomial signature scope :=
  embedBasePolynomial signature (basePolynomialAt context symbol)

/-- Exact internal type of a coiteration step. -/
def stepType
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : ReferenceCoinductiveType signature scope) :
    ReferenceCoinductiveType signature scope :=
  .pi carrier
    ((coinductivePolynomialAt (context.append carrier) symbol).action
      (carrier.rename (ReferenceCoinductiveRenaming.weaken scope)))

/-- Canonical internal function recursively applying the coiterator. -/
def coiterFunction
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (symbol : Fin signature.coalgebraCount)
    (carrier : ReferenceCoinductiveType signature scope)
    (step : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveTerm signature scope :=
  .abstraction carrier
    (.coiter symbol
      (carrier.rename (ReferenceCoinductiveRenaming.weaken scope))
      (step.rename (ReferenceCoinductiveRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

/-- Right endpoint of destructor-after-coiteration. -/
def betaRight
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : ReferenceCoinductiveType signature scope)
    (step seed : ReferenceCoinductiveTerm signature scope) :
    ReferenceCoinductiveTerm signature scope :=
  .polynomialMap (coinductivePolynomialAt context symbol)
    carrier (.nu symbol) (coiterFunction symbol carrier step)
    (.application step seed)

end ReferenceCoinductiveRuleSupport

/-- Positively enumerated formation, introduction, elimination and computation
rules of the first reconstructible fragment. -/
inductive ReferenceCoinductiveRuleCode     (signature : ReferenceCoinductiveSignature) : Type
  | contextEmpty
  | contextExtend {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveRuleCode signature
  | typeEmpty {scope} : ReferenceCoinductiveContext signature scope → ReferenceCoinductiveRuleCode signature
  | typeUnit {scope} : ReferenceCoinductiveContext signature scope → ReferenceCoinductiveRuleCode signature
  | typePi {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | typeSigma {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | typeSum {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveRuleCode signature
  | typeIdentity {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | typeRelation {scope}
      (context : ReferenceCoinductiveContext signature scope)
      (symbol : Fin signature.base.relationCount) :
      ReferenceCoinductiveRelationArguments signature scope
        (signature.base.relationArity symbol) → ReferenceCoinductiveRuleCode signature
  | polynomialConstant {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveRuleCode signature
  | polynomialRecursive {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveRuleCode signature
  | polynomialSum {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductivePolynomial signature scope → ReferenceCoinductiveRuleCode signature
  | polynomialProduct {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductivePolynomial signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | typeW {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope → ReferenceCoinductiveRuleCode signature
  | variable {scope} :
      (context : ReferenceCoinductiveContext signature scope) → Fin scope →
      ReferenceCoinductiveRuleCode signature
  | emptyElim {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | unitIntro {scope} : ReferenceCoinductiveContext signature scope → ReferenceCoinductiveRuleCode signature
  | unitElim {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | abstraction {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | application {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | sigmaPair {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | sigmaFirst {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | sigmaSecond {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | sumLeft {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | sumRight {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | sumElim {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | refl {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | identityElim {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveType signature (scope + 2) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | wSup {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | polynomialMap {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | wRec {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | typeReflexivity {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveRuleCode signature
  | typeSymmetry {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveRuleCode signature
  | typeTransitivity {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveRuleCode signature
  | termReflexivity {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveRuleCode signature
  | termSymmetry {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveRuleCode signature
  | termTransitivity {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveRuleCode signature
  | conversion {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveRuleCode signature
  | typeSigmaCongruence {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveType signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | sigmaPairCongruence {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | typePiCongruence {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveType signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | piAbstractionCongruence {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveType signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | piApplicationCongruence {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) → ReferenceCoinductiveRuleCode signature
  | sumLeftCongruence {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | sumRightCongruence {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaUnit {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaPi {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | betaPiTypedEndpoints {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | betaSigmaFirst {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaSigmaSecond {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaSumLeft {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | betaSumRight {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature (scope + 1) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | betaIdentity {scope} :
      ReferenceCoinductiveContext signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveType signature (scope + 2) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | betaW {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaPolynomialMapConstant {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductivePolynomial signature scope →
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature
  | betaPolynomialMapProduct {scope} :
      ReferenceCoinductiveContext signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductivePolynomial signature (scope + 1) →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveRuleCode signature

  | typeNu {scope} :
      ReferenceCoinductiveContext signature scope →
      Fin signature.coalgebraCount → ReferenceCoinductiveRuleCode signature
  | out {scope} :
      ReferenceCoinductiveContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | coiter {scope} :
      ReferenceCoinductiveContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | betaOutCoiter {scope} :
      ReferenceCoinductiveContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | outCongruence {scope} :
      ReferenceCoinductiveContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | coiterStepCongruence {scope} :
      ReferenceCoinductiveContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature
  | coiterSeedCongruence {scope} :
      ReferenceCoinductiveContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      ReferenceCoinductiveType signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope →
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveRuleCode signature

namespace ReferenceCoinductiveRuleCode

open ReferenceCoinductiveRuleSupport

/-- Formation authorities carried before the rule-specific premises.  They make
every inversion consume the received derivation rather than reconstructing a
parallel proof from its conclusion. -/
def formationPrefix     {signature : ReferenceCoinductiveSignature} :
    ReferenceCoinductiveRuleCode signature → List (ReferenceCoinductiveJudgment signature)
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
          ((ReferenceCoinductivePolynomial.sum left right).action target),
        .hasType context
          (.left (right.action target)
            (.polynomialMap left source target function layer))
          ((ReferenceCoinductivePolynomial.sum left right).action target)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.hasType context
          (.polynomialMap (.sum left right) source target function
            (.right (left.action source) layer))
          ((ReferenceCoinductivePolynomial.sum left right).action target),
        .hasType context
          (.right (left.action target)
            (.polynomialMap right source target function layer))
          ((ReferenceCoinductivePolynomial.sum left right).action target)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.hasType context
          (.polynomialMap (.product domain body) source target function layer)
          ((ReferenceCoinductivePolynomial.product domain body).action target),
        .hasType context
          (polynomialProductMapResult domain body source target function layer)
          ((ReferenceCoinductivePolynomial.product domain body).action target)]

  | .typeNu context _ => [.wellFormedContext context]
  | .out context symbol _ =>
      [.wellFormedContext context,
        .wellFormedType context
          ((coinductivePolynomialAt context symbol).action (.nu symbol))]
  | .coiter context symbol _ _ _ =>
      [.wellFormedContext context, .wellFormedType context (.nu symbol)]
  | .betaOutCoiter context symbol carrier step seed =>
      [.hasType context (.out symbol (.coiter symbol carrier step seed))
          ((coinductivePolynomialAt context symbol).action (.nu symbol)),
        .hasType context (betaRight context symbol carrier step seed)
          ((coinductivePolynomialAt context symbol).action (.nu symbol))]
  | .outCongruence context symbol left right =>
      [.hasType context (.out symbol left)
          ((coinductivePolynomialAt context symbol).action (.nu symbol)),
        .hasType context (.out symbol right)
          ((coinductivePolynomialAt context symbol).action (.nu symbol))]
  | .coiterStepCongruence context symbol carrier left right seed =>
      [.hasType context (.coiter symbol carrier left seed) (.nu symbol),
        .hasType context (.coiter symbol carrier right seed) (.nu symbol)]
  | .coiterSeedCongruence context symbol carrier step left right =>
      [.hasType context (.coiter symbol carrier step left) (.nu symbol),
        .hasType context (.coiter symbol carrier step right) (.nu symbol)]

/-- Rule-specific premises calculated from a reified rule code. -/
def specificPremises     {signature : ReferenceCoinductiveSignature} :
    ReferenceCoinductiveRuleCode signature → List (ReferenceCoinductiveJudgment signature)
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
          (result.rename (ReferenceCoinductiveRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (ReferenceCoinductiveRenaming.weaken _))]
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
          (.pi source (target.rename (ReferenceCoinductiveRenaming.weaken _))),
        .hasType context layer (code.action source)]
  | .wRec context code result step tree =>
      [.wellFormedPolynomial context code,
        .hasType context step
          (.pi (code.action result)
            (result.rename (ReferenceCoinductiveRenaming.weaken _))),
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
          (.pi domain (result.rename (ReferenceCoinductiveRenaming.weaken _))),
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
          (result.rename (ReferenceCoinductiveRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (ReferenceCoinductiveRenaming.weaken _))]
  | .betaSumRight context left right result leftCase rightCase value =>
      [.wellFormedType context result, .hasType context value right,
        .hasType (context.append left) leftCase
          (result.rename (ReferenceCoinductiveRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (ReferenceCoinductiveRenaming.weaken _))]
  | .betaIdentity context domain value motive reflexiveCase =>
      [.wellFormedType context domain, .hasType context value domain,
        .wellFormedType (identityMotiveContext context domain value) motive,
        .hasType context reflexiveCase
          (identityReflexiveType motive value)]
  | .betaW context code result step layer =>
      [.wellFormedPolynomial context code, .wellFormedType context result,
        .hasType context step
          (.pi (code.action result)
            (result.rename (ReferenceCoinductiveRenaming.weaken _))),
        .hasType context layer (code.action (.w code))]
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      [.wellFormedPolynomial context (.constant constant),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (ReferenceCoinductiveRenaming.weaken _))),
        .hasType context layer constant]
  | .betaPolynomialMapRecursive context source target function layer =>
      [.wellFormedPolynomial context .recursive,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (ReferenceCoinductiveRenaming.weaken _))),
        .hasType context layer source]
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (ReferenceCoinductiveRenaming.weaken _))),
        .hasType context layer (left.action source)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (ReferenceCoinductiveRenaming.weaken _))),
        .hasType context layer (right.action source)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.wellFormedPolynomial context (.product domain body),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (ReferenceCoinductiveRenaming.weaken _))),
        .hasType context layer
          ((ReferenceCoinductivePolynomial.product domain body).action source)]

  | .typeNu context symbol =>
      [.wellFormedPolynomial context (coinductivePolynomialAt context symbol)]
  | .out context symbol value => [.hasType context value (.nu symbol)]
  | .coiter context symbol carrier step seed
  | .betaOutCoiter context symbol carrier step seed =>
      [.wellFormedType context carrier,
        .hasType context step (stepType context symbol carrier),
        .hasType context seed carrier]
  | .outCongruence context symbol left right =>
      [.equalTerm context left right (.nu symbol)]
  | .coiterStepCongruence context symbol carrier left right seed =>
      [.equalTerm context left right (stepType context symbol carrier),
        .hasType context seed carrier]
  | .coiterSeedCongruence context symbol carrier step left right =>
      [.hasType context step (stepType context symbol carrier),
        .equalTerm context left right carrier]

/-- Exact ordered premises calculated from a reified rule code.  Formation
authorities always occur first, followed by the premises specific to the
former or computation rule. -/
def premises     {signature : ReferenceCoinductiveSignature}
    (code : ReferenceCoinductiveRuleCode signature) : List (ReferenceCoinductiveJudgment signature) :=
  code.formationPrefix ++ code.specificPremises

/-- Exact conclusion calculated from a reified rule code. -/
def conclusion     {signature : ReferenceCoinductiveSignature} :
    ReferenceCoinductiveRuleCode signature → ReferenceCoinductiveJudgment signature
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
        ((ReferenceCoinductivePolynomial.sum left right).action target)
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      .equalTerm context
        (.polynomialMap (.sum left right) source target function
          (.right (left.action source) layer))
        (.right (left.action target)
          (.polynomialMap right source target function layer))
        ((ReferenceCoinductivePolynomial.sum left right).action target)
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      .equalTerm context
        (.polynomialMap (.product domain body) source target function layer)
        (polynomialProductMapResult domain body source target function layer)
        ((ReferenceCoinductivePolynomial.product domain body).action target)

  | .typeNu context symbol => .wellFormedType context (.nu symbol)
  | .out context symbol value =>
      .hasType context (.out symbol value)
        ((coinductivePolynomialAt context symbol).action (.nu symbol))
  | .coiter context symbol carrier step seed =>
      .hasType context (.coiter symbol carrier step seed) (.nu symbol)
  | .betaOutCoiter context symbol carrier step seed =>
      .equalTerm context
        (.out symbol (.coiter symbol carrier step seed))
        (betaRight context symbol carrier step seed)
        ((coinductivePolynomialAt context symbol).action (.nu symbol))
  | .outCongruence context symbol left right =>
      .equalTerm context (.out symbol left) (.out symbol right)
        ((coinductivePolynomialAt context symbol).action (.nu symbol))
  | .coiterStepCongruence context symbol carrier left right seed =>
      .equalTerm context (.coiter symbol carrier left seed)
        (.coiter symbol carrier right seed) (.nu symbol)
  | .coiterSeedCongruence context symbol carrier step left right =>
      .equalTerm context (.coiter symbol carrier step left)
        (.coiter symbol carrier step right) (.nu symbol)

theorem premises_contextEmpty
        {signature : ReferenceCoinductiveSignature} :
    premises (.contextEmpty : ReferenceCoinductiveRuleCode signature) = [] :=
  rfl

theorem premises_contextExtend
        {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope)
    (type : ReferenceCoinductiveType signature scope) :
    premises (.contextExtend context type) =
      [.wellFormedContext context, .wellFormedType context type] :=
  rfl

end ReferenceCoinductiveRuleCode
end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRelationArguments.formationPremises
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.identityMotiveContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.identityReflexiveType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.identityResultType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.wRecursiveFunction
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.basePolynomialAt
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.coinductivePolynomialAt
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.stepType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.coiterFunction
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleSupport.betaRight
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleCode.formationPrefix
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleCode.specificPremises
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleCode.premises
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleCode.conclusion
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleCode.premises_contextEmpty
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveRuleCode.premises_contextExtend
/- AXIOM_AUDIT_END -/
