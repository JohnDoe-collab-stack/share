import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Judgment

/-!
# Reified rules of `K₁∞`

The 60 base rule schemes are re-instantiated over the whole extended syntax,
so they apply in contexts containing `ν`, `out`, and `coiter`. Seven additional
constructors enumerate precisely the coinductive extension. Premises and
conclusions are calculated from the positive code.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

namespace K1InfinityRelationArguments

/-- Formation premises calculated from the exact typed relation arguments. -/
def formationPremises
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope arity : Nat}
    (context : K1InfinityContext signature scope) :
    K1InfinityRelationArguments signature scope arity →
      List (K1InfinityJudgment signature)
  | .nil => []
  | .cons domain term tail =>
      .wellFormedType context domain ::
      .hasType context term domain ::
      tail.formationPremises context

end K1InfinityRelationArguments

namespace K1InfinityRuleSupport

/-- Context in which the motive of identity elimination is formed.  The first
new variable is the right endpoint and the second is its identity witness. -/
def identityMotiveContext
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    (domain : K1InfinityRawType signature scope)
    (left : K1InfinityRawTerm signature scope) :
    K1InfinityContext signature (scope + 2) :=
  let endpointContext := context.append domain
  let liftedDomain := domain.rename (K1InfinityRenaming.weaken scope)
  let liftedLeft := left.rename (K1InfinityRenaming.weaken scope)
  let endpoint := K1InfinityRawTerm.variable
    (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
  endpointContext.append (.identity liftedDomain liftedLeft endpoint)

/-- The based reflexive case expected by an identity motive. -/
def identityReflexiveType
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (motive : K1InfinityRawType signature (scope + 2))
    (left : K1InfinityRawTerm signature scope) :
    K1InfinityRawType signature scope :=
  motive.instantiateTwo left (.refl left)

/-- The result of an identity motive at a received endpoint and witness. -/
def identityResultType
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (motive : K1InfinityRawType signature (scope + 2))
    (right proof : K1InfinityRawTerm signature scope) :
    K1InfinityRawType signature scope :=
  motive.instantiateTwo right proof

/-- The recursive function passed through one polynomial layer in the `W`
computation rule. -/
def wRecursiveFunction
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (code : K1InfinityPolynomialCode signature scope)
    (result : K1InfinityRawType signature scope)
    (step : K1InfinityRawTerm signature scope) : K1InfinityRawTerm signature scope :=
  .abstraction (.w code)
    (.wRec (code.rename (K1InfinityRenaming.weaken scope))
      (result.rename (K1InfinityRenaming.weaken scope))
      (step.rename (K1InfinityRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

/-- Pointwise result of mapping through a dependent-product polynomial in the
extended coinductive syntax. -/
def polynomialProductMapResult
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (domain : K1InfinityRawType signature scope)
    (body : K1InfinityPolynomialCode signature (scope + 1))
    (source target : K1InfinityRawType signature scope)
    (function layer : K1InfinityRawTerm signature scope) :
    K1InfinityRawTerm signature scope :=
  .abstraction domain
    (.polynomialMap body
      (source.rename (K1InfinityRenaming.weaken scope))
      (target.rename (K1InfinityRenaming.weaken scope))
      (function.rename (K1InfinityRenaming.weaken scope))
      (.application (layer.rename (K1InfinityRenaming.weaken scope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)))


/-- The received closed base polynomial transported to the exact scope. -/
def basePolynomialAt
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (_context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount) :
    K1pPolynomialCode base.signature scope :=
  (signature.polynomial symbol).rename (fun index => Fin.elim0 index)

/-- The transported base polynomial embedded into the extended syntax. -/
def coinductivePolynomialAt
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount) :
    K1InfinityPolynomialCode signature scope :=
  embedK1pInK1InfinityPolynomial signature (basePolynomialAt context symbol)

/-- Exact internal type of a coiteration step. -/
def stepType
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope) :
    K1InfinityRawType signature scope :=
  .pi carrier
    ((coinductivePolynomialAt (context.append carrier) symbol).action
      (carrier.rename (K1InfinityRenaming.weaken scope)))

/-- Canonical internal function recursively applying the coiterator. -/
def coiterFunction
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step : K1InfinityRawTerm signature scope) :
    K1InfinityRawTerm signature scope :=
  .abstraction carrier
    (.coiter symbol
      (carrier.rename (K1InfinityRenaming.weaken scope))
      (step.rename (K1InfinityRenaming.weaken scope))
      (.variable ⟨0, Nat.zero_lt_succ _⟩))

/-- Right endpoint of destructor-after-coiteration. -/
def betaRight
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope) :
    K1InfinityRawTerm signature scope :=
  .polynomialMap (coinductivePolynomialAt context symbol)
    carrier (.nu symbol) (coiterFunction symbol carrier step)
    (.application step seed)

end K1InfinityRuleSupport

/-- Positively enumerated formation, introduction, elimination and computation
rules of the first reconstructible fragment. -/
inductive K1InfinityRuleCode {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) : Type
  | contextEmpty
  | contextExtend {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRuleCode signature
  | typeEmpty {scope} : K1InfinityContext signature scope → K1InfinityRuleCode signature
  | typeUnit {scope} : K1InfinityContext signature scope → K1InfinityRuleCode signature
  | typePi {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) → K1InfinityRuleCode signature
  | typeSigma {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) → K1InfinityRuleCode signature
  | typeSum {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRuleCode signature
  | typeIdentity {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | typeRelation {scope}
      (context : K1InfinityContext signature scope)
      (symbol : Fin base.signature.relationCount) :
      K1InfinityRelationArguments signature scope
        (base.signature.relationArity symbol) → K1InfinityRuleCode signature
  | polynomialConstant {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRuleCode signature
  | polynomialRecursive {scope} :
      K1InfinityContext signature scope → K1InfinityRuleCode signature
  | polynomialSum {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityPolynomialCode signature scope → K1InfinityRuleCode signature
  | polynomialProduct {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityPolynomialCode signature (scope + 1) → K1InfinityRuleCode signature
  | typeW {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope → K1InfinityRuleCode signature
  | variable {scope} :
      (context : K1InfinityContext signature scope) → Fin scope →
      K1InfinityRuleCode signature
  | emptyElim {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | unitIntro {scope} : K1InfinityContext signature scope → K1InfinityRuleCode signature
  | unitElim {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | abstraction {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature (scope + 1) → K1InfinityRuleCode signature
  | application {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | sigmaPair {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | sigmaFirst {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | sigmaSecond {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | sumLeft {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | sumRight {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | sumElim {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature (scope + 1) → K1InfinityRuleCode signature
  | refl {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | identityElim {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawType signature (scope + 2) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | wSup {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | polynomialMap {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | wRec {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | typeReflexivity {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRuleCode signature
  | typeSymmetry {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRuleCode signature
  | typeTransitivity {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRuleCode signature
  | termReflexivity {scope} :
      K1InfinityContext signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawType signature scope → K1InfinityRuleCode signature
  | termSymmetry {scope} :
      K1InfinityContext signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawType signature scope →
      K1InfinityRuleCode signature
  | termTransitivity {scope} :
      K1InfinityContext signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawType signature scope → K1InfinityRuleCode signature
  | conversion {scope} :
      K1InfinityContext signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRuleCode signature
  | typeSigmaCongruence {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawType signature (scope + 1) → K1InfinityRuleCode signature
  | sigmaPairCongruence {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | typePiCongruence {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawType signature (scope + 1) → K1InfinityRuleCode signature
  | piAbstractionCongruence {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawType signature (scope + 1) → K1InfinityRuleCode signature
  | piApplicationCongruence {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) → K1InfinityRuleCode signature
  | sumLeftCongruence {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | sumRightCongruence {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | nondependentApplicationArgumentCongruence {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaUnit {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | betaPi {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | betaPiTypedEndpoints {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | betaSigmaFirst {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaSigmaSecond {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaSumLeft {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | betaSumRight {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature (scope + 1) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | betaIdentity {scope} :
      K1InfinityContext signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawType signature (scope + 2) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | betaW {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaPolynomialMapConstant {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaPolynomialMapRecursive {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaPolynomialMapSumLeft {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaPolynomialMapSumRight {scope} :
      K1InfinityContext signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityPolynomialCode signature scope →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature
  | betaPolynomialMapProduct {scope} :
      K1InfinityContext signature scope →
      K1InfinityRawType signature scope →
      K1InfinityPolynomialCode signature (scope + 1) →
      K1InfinityRawType signature scope → K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRawTerm signature scope →
      K1InfinityRuleCode signature

  | typeNu {scope} :
      K1InfinityContext signature scope →
      Fin signature.coalgebraCount → K1InfinityRuleCode signature
  | out {scope} :
      K1InfinityContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | coiter {scope} :
      K1InfinityContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | betaOutCoiter {scope} :
      K1InfinityContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | outCongruence {scope} :
      K1InfinityContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | coiterStepCongruence {scope} :
      K1InfinityContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature
  | coiterSeedCongruence {scope} :
      K1InfinityContext signature scope →
      (symbol : Fin signature.coalgebraCount) →
      K1InfinityRawType signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope →
      K1InfinityRawTerm signature scope → K1InfinityRuleCode signature

namespace K1InfinityRuleCode

open K1InfinityRuleSupport

/-- Formation authorities carried before the rule-specific premises.  They make
every inversion consume the received derivation rather than reconstructing a
parallel proof from its conclusion. -/
def formationPrefix {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} :
    K1InfinityRuleCode signature → List (K1InfinityJudgment signature)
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
          ((K1InfinityPolynomialCode.sum left right).action target),
        .hasType context
          (.left (right.action target)
            (.polynomialMap left source target function layer))
          ((K1InfinityPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.hasType context
          (.polynomialMap (.sum left right) source target function
            (.right (left.action source) layer))
          ((K1InfinityPolynomialCode.sum left right).action target),
        .hasType context
          (.right (left.action target)
            (.polynomialMap right source target function layer))
          ((K1InfinityPolynomialCode.sum left right).action target)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.hasType context
          (.polynomialMap (.product domain body) source target function layer)
          ((K1InfinityPolynomialCode.product domain body).action target),
        .hasType context
          (polynomialProductMapResult domain body source target function layer)
          ((K1InfinityPolynomialCode.product domain body).action target)]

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
def specificPremises {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} :
    K1InfinityRuleCode signature → List (K1InfinityJudgment signature)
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
          (result.rename (K1InfinityRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1InfinityRenaming.weaken _))]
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
          (.pi source (target.rename (K1InfinityRenaming.weaken _))),
        .hasType context layer (code.action source)]
  | .wRec context code result step tree =>
      [.wellFormedPolynomial context code,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1InfinityRenaming.weaken _))),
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
          (.pi domain (result.rename (K1InfinityRenaming.weaken _))),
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
          (result.rename (K1InfinityRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1InfinityRenaming.weaken _))]
  | .betaSumRight context left right result leftCase rightCase value =>
      [.wellFormedType context result, .hasType context value right,
        .hasType (context.append left) leftCase
          (result.rename (K1InfinityRenaming.weaken _)),
        .hasType (context.append right) rightCase
          (result.rename (K1InfinityRenaming.weaken _))]
  | .betaIdentity context domain value motive reflexiveCase =>
      [.wellFormedType context domain, .hasType context value domain,
        .wellFormedType (identityMotiveContext context domain value) motive,
        .hasType context reflexiveCase
          (identityReflexiveType motive value)]
  | .betaW context code result step layer =>
      [.wellFormedPolynomial context code, .wellFormedType context result,
        .hasType context step
          (.pi (code.action result)
            (result.rename (K1InfinityRenaming.weaken _))),
        .hasType context layer (code.action (.w code))]
  | .betaPolynomialMapConstant
      context constant source target function layer =>
      [.wellFormedPolynomial context (.constant constant),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1InfinityRenaming.weaken _))),
        .hasType context layer constant]
  | .betaPolynomialMapRecursive context source target function layer =>
      [.wellFormedPolynomial context .recursive,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1InfinityRenaming.weaken _))),
        .hasType context layer source]
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1InfinityRenaming.weaken _))),
        .hasType context layer (left.action source)]
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      [.wellFormedPolynomial context left,
        .wellFormedPolynomial context right,
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1InfinityRenaming.weaken _))),
        .hasType context layer (right.action source)]
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      [.wellFormedPolynomial context (.product domain body),
        .wellFormedType context source,
        .wellFormedType context target,
        .hasType context function
          (.pi source (target.rename (K1InfinityRenaming.weaken _))),
        .hasType context layer
          ((K1InfinityPolynomialCode.product domain body).action source)]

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
def premises {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature) : List (K1InfinityJudgment signature) :=
  code.formationPrefix ++ code.specificPremises

/-- Exact conclusion calculated from a reified rule code. -/
def conclusion {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} :
    K1InfinityRuleCode signature → K1InfinityJudgment signature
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
        ((K1InfinityPolynomialCode.sum left right).action target)
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      .equalTerm context
        (.polynomialMap (.sum left right) source target function
          (.right (left.action source) layer))
        (.right (left.action target)
          (.polynomialMap right source target function layer))
        ((K1InfinityPolynomialCode.sum left right).action target)
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      .equalTerm context
        (.polynomialMap (.product domain body) source target function layer)
        (polynomialProductMapResult domain body source target function layer)
        ((K1InfinityPolynomialCode.product domain body).action target)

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
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} :
    premises (.contextEmpty : K1InfinityRuleCode signature) = [] :=
  rfl

theorem premises_contextExtend
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    (type : K1InfinityRawType signature scope) :
    premises (.contextExtend context type) =
      [.wellFormedContext context, .wellFormedType context type] :=
  rfl

end K1InfinityRuleCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArguments.formationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.wRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.polynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.basePolynomialAt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.coinductivePolynomialAt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.stepType
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.coiterFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.betaRight
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.formationPrefix
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.specificPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.premises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.premises_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.premises_contextExtend
/- AXIOM_AUDIT_END -/
