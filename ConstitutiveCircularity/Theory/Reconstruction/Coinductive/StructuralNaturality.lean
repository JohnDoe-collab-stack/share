import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Checking

/-!
# Structural naturality for the reified K1Infinity syntax

This common layer contains only indexed judgment actions, generalized context
insertion data and the exact raw equalities used by weakening, substitution
and renaming admissibility.  It does not transport arbitrary derivations.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

variable {base : ReconstructibleTheory}

open K1InfinityChecking

private instance (priority := 2000) explicitFinZero {scope : Nat} :
    OfNat (Fin (scope + 1)) 0 where
  ofNat := ⟨0, Nat.zero_lt_succ scope⟩

/-- A suffix records the exact sequence of declarations formed after a fixed
base context.  It is the proof-relevant context decomposition needed to insert
one declaration below an arbitrary number of later binders. -/
inductive K1InfinityContextSuffix
    (signature : K1InfinitySignature base) {baseScope : Nat}
    (base : K1InfinityContext signature baseScope) :
    {scope : Nat} → K1InfinityContext signature scope → Type
  | nil : K1InfinityContextSuffix signature base base
  | append {scope : Nat} {context : K1InfinityContext signature scope}
      (initial : K1InfinityContextSuffix signature base context)
      (type : K1InfinityRawType signature scope) :
      K1InfinityContextSuffix signature base (context.append type)

/-- Result of inserting one fresh declaration at the base of a retained
suffix.  The target context and variable action are calculated together. -/
structure K1InfinityInsertedContext
    (signature : K1InfinitySignature base) {sourceScope : Nat}
    (source : K1InfinityContext signature sourceScope) : Type where
  targetScope : Nat
  target : K1InfinityContext signature targetScope
  map : K1InfinityRenaming sourceScope targetScope

/-- The six judgment forms indexed by their exact context.  This view makes a
context action explicit instead of attempting to cast an arbitrary existential
`K1InfinityJudgment` to a chosen scope. -/
inductive K1InfinityJudgmentAt
    (signature : K1InfinitySignature base) {scope : Nat}
    (context : K1InfinityContext signature scope) : Type
  | contextFormation
  | typeFormation (type : K1InfinityRawType signature scope)
  | polynomialFormation (code : K1InfinityPolynomialCode signature scope)
  | typing (term : K1InfinityRawTerm signature scope)
      (type : K1InfinityRawType signature scope)
  | typeEquality (left right : K1InfinityRawType signature scope)
  | termEquality (left right : K1InfinityRawTerm signature scope)
      (type : K1InfinityRawType signature scope)

/-- Read an indexed judgment as the closed public judgment enumeration. -/
@[reducible] def K1InfinityJudgmentAt.judgment
    {signature : K1InfinitySignature base} {scope : Nat}
    {context : K1InfinityContext signature scope} :
    K1InfinityJudgmentAt signature context → K1InfinityJudgment signature
  | .contextFormation => .wellFormedContext context
  | .typeFormation type => .wellFormedType context type
  | .polynomialFormation code => .wellFormedPolynomial context code
  | .typing term type => .hasType context term type
  | .typeEquality left right => .equalType context left right
  | .termEquality left right type => .equalTerm context left right type

/-- Scope intrinsically carried by a closed `K1Infinity` judgment. -/
def K1InfinityJudgment.scope {signature : K1InfinitySignature base} :
    K1InfinityJudgment signature → Nat
  | @K1InfinityJudgment.wellFormedContext _ _ scope _ => scope
  | @K1InfinityJudgment.wellFormedType _ _ scope _ _ => scope
  | @K1InfinityJudgment.wellFormedPolynomial _ _ scope _ _ => scope
  | @K1InfinityJudgment.hasType _ _ scope _ _ _ => scope
  | @K1InfinityJudgment.equalType _ _ scope _ _ _ => scope
  | @K1InfinityJudgment.equalTerm _ _ scope _ _ _ _ => scope

/-- Context intrinsically carried by a closed `K1Infinity` judgment. -/
def K1InfinityJudgment.context {signature : K1InfinitySignature base}
    (judgment : K1InfinityJudgment signature) :
    K1InfinityContext signature judgment.scope :=
  match judgment with
  | .wellFormedContext context
  | .wellFormedType context _
  | .wellFormedPolynomial context _
  | .hasType context _ _
  | .equalType context _ _
  | .equalTerm context _ _ _ => context

/-- Canonical indexed view of a closed judgment. -/
def K1InfinityJudgment.view {signature : K1InfinitySignature base}
    (judgment : K1InfinityJudgment signature) :
    K1InfinityJudgmentAt signature judgment.context :=
  match judgment with
  | .wellFormedContext _ => .contextFormation
  | .wellFormedType _ type => .typeFormation type
  | .wellFormedPolynomial _ code => .polynomialFormation code
  | .hasType _ term type => .typing term type
  | .equalType _ left right => .typeEquality left right
  | .equalTerm _ left right type => .termEquality left right type

theorem K1InfinityJudgment.view_judgment
    {signature : K1InfinitySignature base}
    (judgment : K1InfinityJudgment signature) :
    judgment.view.judgment = judgment := by
  cases judgment <;> rfl

/-- Rename an indexed judgment into the exact target context. -/
def K1InfinityJudgmentAt.rename
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    (targetContext : K1InfinityContext signature targetScope)
    (rho : K1InfinityRenaming sourceScope targetScope) :
    K1InfinityJudgmentAt signature sourceContext →
      K1InfinityJudgmentAt signature targetContext
  | .contextFormation => .contextFormation
  | .typeFormation type => .typeFormation (type.rename rho)
  | .polynomialFormation code => .polynomialFormation (code.rename rho)
  | .typing term type => .typing (term.rename rho) (type.rename rho)
  | .typeEquality left right =>
      .typeEquality (left.rename rho) (right.rename rho)
  | .termEquality left right type =>
      .termEquality (left.rename rho) (right.rename rho) (type.rename rho)

/-- The unique rule code whose conclusion forms a received context. -/
def K1InfinityRuleCode.contextFormationCode
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope) : K1InfinityRuleCode signature :=
  match context with
  | .empty => .contextEmpty
  | .extend initial type => .contextExtend initial type

/-- Rename all data carried by a rule into one explicitly supplied target
context.  Context-formation rules are recovered from that target context
itself; every other rule retains its constructor and renames its data. -/
def K1InfinityRuleCode.renameAt
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    {targetScope : Nat}
    (target : K1InfinityContext signature targetScope)
    (rho : K1InfinityRenaming code.conclusion.scope targetScope) :
    K1InfinityRuleCode signature :=
  match code with
  | .contextEmpty => K1InfinityRuleCode.contextFormationCode target
  | .contextExtend _ _ => K1InfinityRuleCode.contextFormationCode target
  | .typeEmpty _ => .typeEmpty target
  | .typeUnit _ => .typeUnit target
  | .typePi _ domain codomain =>
      .typePi target (domain.rename rho) (codomain.rename rho.lift)
  | .typeSigma _ domain codomain =>
      .typeSigma target (domain.rename rho) (codomain.rename rho.lift)
  | .typeSum _ left right =>
      .typeSum target (left.rename rho) (right.rename rho)
  | .typeIdentity _ type left right =>
      .typeIdentity target (type.rename rho) (left.rename rho)
        (right.rename rho)
  | .typeRelation _ symbol arguments =>
      .typeRelation target symbol (arguments.rename rho)
  | .polynomialConstant _ type =>
      .polynomialConstant target (type.rename rho)
  | .polynomialRecursive _ => .polynomialRecursive target
  | .polynomialSum _ left right =>
      .polynomialSum target (left.rename rho) (right.rename rho)
  | .polynomialProduct _ domain body =>
      .polynomialProduct target (domain.rename rho) (body.rename rho.lift)
  | .typeW _ polynomial => .typeW target (polynomial.rename rho)
  | .variable _ index => .variable target (rho index)
  | .emptyElim _ result absurd =>
      .emptyElim target (result.rename rho) (absurd.rename rho)
  | .unitIntro _ => .unitIntro target
  | .unitElim _ result case scrutinee =>
      .unitElim target (result.rename rho) (case.rename rho)
        (scrutinee.rename rho)
  | .abstraction _ domain codomain body =>
      .abstraction target (domain.rename rho) (codomain.rename rho.lift)
        (body.rename rho.lift)
  | .application _ domain codomain function argument =>
      .application target (domain.rename rho) (codomain.rename rho.lift)
        (function.rename rho) (argument.rename rho)
  | .sigmaPair _ domain codomain first second =>
      .sigmaPair target (domain.rename rho) (codomain.rename rho.lift)
        (first.rename rho) (second.rename rho)
  | .sigmaFirst _ domain codomain pair =>
      .sigmaFirst target (domain.rename rho) (codomain.rename rho.lift)
        (pair.rename rho)
  | .sigmaSecond _ domain codomain pair =>
      .sigmaSecond target (domain.rename rho) (codomain.rename rho.lift)
        (pair.rename rho)
  | .sumLeft _ left right value =>
      .sumLeft target (left.rename rho) (right.rename rho) (value.rename rho)
  | .sumRight _ left right value =>
      .sumRight target (left.rename rho) (right.rename rho) (value.rename rho)
  | .sumElim _ left right result scrutinee leftCase rightCase =>
      .sumElim target (left.rename rho) (right.rename rho)
        (result.rename rho) (scrutinee.rename rho) (leftCase.rename rho.lift)
        (rightCase.rename rho.lift)
  | .refl _ type value =>
      .refl target (type.rename rho) (value.rename rho)
  | .identityElim _ domain left right proof motive reflexiveCase =>
      .identityElim target (domain.rename rho) (left.rename rho)
        (right.rename rho) (proof.rename rho) (motive.rename rho.lift.lift)
        (reflexiveCase.rename rho)
  | .wSup _ polynomial layer =>
      .wSup target (polynomial.rename rho) (layer.rename rho)
  | .polynomialMap _ polynomial source result function layer =>
      .polynomialMap target (polynomial.rename rho) (source.rename rho)
        (result.rename rho) (function.rename rho) (layer.rename rho)
  | .wRec _ polynomial result step tree =>
      .wRec target (polynomial.rename rho) (result.rename rho)
        (step.rename rho) (tree.rename rho)
  | .typeReflexivity _ type => .typeReflexivity target (type.rename rho)
  | .typeSymmetry _ left right =>
      .typeSymmetry target (left.rename rho) (right.rename rho)
  | .typeTransitivity _ left middle right =>
      .typeTransitivity target (left.rename rho) (middle.rename rho)
        (right.rename rho)
  | .termReflexivity _ term type =>
      .termReflexivity target (term.rename rho) (type.rename rho)
  | .termSymmetry _ left right type =>
      .termSymmetry target (left.rename rho) (right.rename rho)
        (type.rename rho)
  | .termTransitivity _ left middle right type =>
      .termTransitivity target (left.rename rho) (middle.rename rho)
        (right.rename rho) (type.rename rho)
  | .conversion _ term source result =>
      .conversion target (term.rename rho) (source.rename rho)
        (result.rename rho)
  | .typeSigmaCongruence _ domain left right =>
      .typeSigmaCongruence target (domain.rename rho) (left.rename rho.lift)
        (right.rename rho.lift)
  | .sigmaPairCongruence _ domain codomain first left right =>
      .sigmaPairCongruence target (domain.rename rho)
        (codomain.rename rho.lift) (first.rename rho) (left.rename rho)
        (right.rename rho)
  | .typePiCongruence _ domain left right =>
      .typePiCongruence target (domain.rename rho) (left.rename rho.lift)
        (right.rename rho.lift)
  | .piAbstractionCongruence _ domain left right codomain =>
      .piAbstractionCongruence target (domain.rename rho)
        (left.rename rho.lift) (right.rename rho.lift)
        (codomain.rename rho.lift)
  | .piApplicationCongruence _ left right argument domain codomain =>
      .piApplicationCongruence target (left.rename rho) (right.rename rho)
        (argument.rename rho) (domain.rename rho) (codomain.rename rho.lift)
  | .sumLeftCongruence _ left right first second =>
      .sumLeftCongruence target (left.rename rho) (right.rename rho)
        (first.rename rho) (second.rename rho)
  | .sumRightCongruence _ left right first second =>
      .sumRightCongruence target (left.rename rho) (right.rename rho)
        (first.rename rho) (second.rename rho)
  | .nondependentApplicationArgumentCongruence
      _ domain result function left right =>
      .nondependentApplicationArgumentCongruence target (domain.rename rho)
        (result.rename rho) (function.rename rho) (left.rename rho)
        (right.rename rho)
  | .betaUnit _ result case =>
      .betaUnit target (result.rename rho) (case.rename rho)
  | .betaPi _ domain codomain body argument =>
      .betaPi target (domain.rename rho) (codomain.rename rho.lift)
        (body.rename rho.lift) (argument.rename rho)
  | .betaPiTypedEndpoints _ domain codomain body argument =>
      .betaPiTypedEndpoints target (domain.rename rho)
        (codomain.rename rho.lift) (body.rename rho.lift)
        (argument.rename rho)
  | .betaSigmaFirst _ domain codomain first second =>
      .betaSigmaFirst target (domain.rename rho) (codomain.rename rho.lift)
        (first.rename rho) (second.rename rho)
  | .betaSigmaSecond _ domain codomain first second =>
      .betaSigmaSecond target (domain.rename rho) (codomain.rename rho.lift)
        (first.rename rho) (second.rename rho)
  | .betaSumLeft _ left right result leftCase rightCase value =>
      .betaSumLeft target (left.rename rho) (right.rename rho)
        (result.rename rho) (leftCase.rename rho.lift)
        (rightCase.rename rho.lift) (value.rename rho)
  | .betaSumRight _ left right result leftCase rightCase value =>
      .betaSumRight target (left.rename rho) (right.rename rho)
        (result.rename rho) (leftCase.rename rho.lift)
        (rightCase.rename rho.lift) (value.rename rho)
  | .betaIdentity _ domain value motive reflexiveCase =>
      .betaIdentity target (domain.rename rho) (value.rename rho)
        (motive.rename rho.lift.lift) (reflexiveCase.rename rho)
  | .betaW _ polynomial result step layer =>
      .betaW target (polynomial.rename rho) (result.rename rho)
        (step.rename rho) (layer.rename rho)
  | .betaPolynomialMapConstant
      _ constant source result function layer =>
      .betaPolynomialMapConstant target (constant.rename rho)
        (source.rename rho) (result.rename rho) (function.rename rho)
        (layer.rename rho)
  | .betaPolynomialMapRecursive _ source result function layer =>
      .betaPolynomialMapRecursive target (source.rename rho)
        (result.rename rho) (function.rename rho) (layer.rename rho)
  | .betaPolynomialMapSumLeft
      _ left right source result function layer =>
      .betaPolynomialMapSumLeft target (left.rename rho) (right.rename rho)
        (source.rename rho) (result.rename rho) (function.rename rho)
        (layer.rename rho)
  | .betaPolynomialMapSumRight
      _ left right source result function layer =>
      .betaPolynomialMapSumRight target (left.rename rho) (right.rename rho)
        (source.rename rho) (result.rename rho) (function.rename rho)
        (layer.rename rho)
  | .betaPolynomialMapProduct
      _ domain body source result function layer =>
      .betaPolynomialMapProduct target (domain.rename rho)
        (body.rename rho.lift) (source.rename rho) (result.rename rho)
        (function.rename rho) (layer.rename rho)
  | .typeNu _ symbol => .typeNu target symbol
  | .out _ symbol value => .out target symbol (value.rename rho)
  | .coiter _ symbol carrier step seed =>
      .coiter target symbol (carrier.rename rho) (step.rename rho)
        (seed.rename rho)
  | .betaOutCoiter _ symbol carrier step seed =>
      .betaOutCoiter target symbol (carrier.rename rho) (step.rename rho)
        (seed.rename rho)
  | .outCongruence _ symbol left right =>
      .outCongruence target symbol (left.rename rho) (right.rename rho)
  | .coiterStepCongruence _ symbol carrier left right seed =>
      .coiterStepCongruence target symbol (carrier.rename rho)
        (left.rename rho) (right.rename rho) (seed.rename rho)
  | .coiterSeedCongruence _ symbol carrier step left right =>
      .coiterSeedCongruence target symbol (carrier.rename rho)
        (step.rename rho) (left.rename rho) (right.rename rho)

/-- Substitute every datum carried by a rule into an explicitly supplied
target context.  Context and variable codes are placeholders for a total
structural function; substitution admissibility handles those two rules
directly from their proof-relevant authorities. -/
def K1InfinityRuleCode.substituteAt
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    {targetScope : Nat}
    (target : K1InfinityContext signature targetScope)
    (sigma : K1InfinitySubstitution signature code.conclusion.scope targetScope) :
    K1InfinityRuleCode signature :=
  match code with
  | .contextEmpty => K1InfinityRuleCode.contextFormationCode target
  | .contextExtend _ _ => K1InfinityRuleCode.contextFormationCode target
  | .typeEmpty _ => .typeEmpty target
  | .typeUnit _ => .typeUnit target
  | .typePi _ domain codomain =>
      .typePi target (domain.substitute sigma) (codomain.substitute sigma.lift)
  | .typeSigma _ domain codomain =>
      .typeSigma target (domain.substitute sigma)
        (codomain.substitute sigma.lift)
  | .typeSum _ left right =>
      .typeSum target (left.substitute sigma) (right.substitute sigma)
  | .typeIdentity _ type left right =>
      .typeIdentity target (type.substitute sigma) (left.substitute sigma)
        (right.substitute sigma)
  | .typeRelation _ symbol arguments =>
      .typeRelation target symbol (arguments.substitute sigma)
  | .polynomialConstant _ type =>
      .polynomialConstant target (type.substitute sigma)
  | .polynomialRecursive _ => .polynomialRecursive target
  | .polynomialSum _ left right =>
      .polynomialSum target (left.substitute sigma) (right.substitute sigma)
  | .polynomialProduct _ domain body =>
      .polynomialProduct target (domain.substitute sigma)
        (body.substitute sigma.lift)
  | .typeW _ polynomial => .typeW target (polynomial.substitute sigma)
  | .variable _ _ => .typeEmpty target
  | .emptyElim _ result absurd =>
      .emptyElim target (result.substitute sigma) (absurd.substitute sigma)
  | .unitIntro _ => .unitIntro target
  | .unitElim _ result case scrutinee =>
      .unitElim target (result.substitute sigma) (case.substitute sigma)
        (scrutinee.substitute sigma)
  | .abstraction _ domain codomain body =>
      .abstraction target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (body.substitute sigma.lift)
  | .application _ domain codomain function argument =>
      .application target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (function.substitute sigma)
        (argument.substitute sigma)
  | .sigmaPair _ domain codomain first second =>
      .sigmaPair target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (first.substitute sigma)
        (second.substitute sigma)
  | .sigmaFirst _ domain codomain pair =>
      .sigmaFirst target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (pair.substitute sigma)
  | .sigmaSecond _ domain codomain pair =>
      .sigmaSecond target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (pair.substitute sigma)
  | .sumLeft _ left right value =>
      .sumLeft target (left.substitute sigma) (right.substitute sigma)
        (value.substitute sigma)
  | .sumRight _ left right value =>
      .sumRight target (left.substitute sigma) (right.substitute sigma)
        (value.substitute sigma)
  | .sumElim _ left right result scrutinee leftCase rightCase =>
      .sumElim target (left.substitute sigma) (right.substitute sigma)
        (result.substitute sigma) (scrutinee.substitute sigma)
        (leftCase.substitute sigma.lift) (rightCase.substitute sigma.lift)
  | .refl _ type value =>
      .refl target (type.substitute sigma) (value.substitute sigma)
  | .identityElim _ domain left right proof motive reflexiveCase =>
      .identityElim target (domain.substitute sigma) (left.substitute sigma)
        (right.substitute sigma) (proof.substitute sigma)
        (motive.substitute sigma.lift.lift)
        (reflexiveCase.substitute sigma)
  | .wSup _ polynomial layer =>
      .wSup target (polynomial.substitute sigma) (layer.substitute sigma)
  | .polynomialMap _ polynomial source result function layer =>
      .polynomialMap target (polynomial.substitute sigma)
        (source.substitute sigma) (result.substitute sigma)
        (function.substitute sigma) (layer.substitute sigma)
  | .wRec _ polynomial result step tree =>
      .wRec target (polynomial.substitute sigma) (result.substitute sigma)
        (step.substitute sigma) (tree.substitute sigma)
  | .typeReflexivity _ type =>
      .typeReflexivity target (type.substitute sigma)
  | .typeSymmetry _ left right =>
      .typeSymmetry target (left.substitute sigma) (right.substitute sigma)
  | .typeTransitivity _ left middle right =>
      .typeTransitivity target (left.substitute sigma)
        (middle.substitute sigma) (right.substitute sigma)
  | .termReflexivity _ term type =>
      .termReflexivity target (term.substitute sigma) (type.substitute sigma)
  | .termSymmetry _ left right type =>
      .termSymmetry target (left.substitute sigma) (right.substitute sigma)
        (type.substitute sigma)
  | .termTransitivity _ left middle right type =>
      .termTransitivity target (left.substitute sigma)
        (middle.substitute sigma) (right.substitute sigma)
        (type.substitute sigma)
  | .conversion _ term source result =>
      .conversion target (term.substitute sigma) (source.substitute sigma)
        (result.substitute sigma)
  | .typeSigmaCongruence _ domain left right =>
      .typeSigmaCongruence target (domain.substitute sigma)
        (left.substitute sigma.lift) (right.substitute sigma.lift)
  | .sigmaPairCongruence _ domain codomain first left right =>
      .sigmaPairCongruence target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (first.substitute sigma)
        (left.substitute sigma) (right.substitute sigma)
  | .typePiCongruence _ domain left right =>
      .typePiCongruence target (domain.substitute sigma)
        (left.substitute sigma.lift) (right.substitute sigma.lift)
  | .piAbstractionCongruence _ domain left right codomain =>
      .piAbstractionCongruence target (domain.substitute sigma)
        (left.substitute sigma.lift) (right.substitute sigma.lift)
        (codomain.substitute sigma.lift)
  | .piApplicationCongruence _ left right argument domain codomain =>
      .piApplicationCongruence target (left.substitute sigma)
        (right.substitute sigma) (argument.substitute sigma)
        (domain.substitute sigma) (codomain.substitute sigma.lift)
  | .sumLeftCongruence _ left right first second =>
      .sumLeftCongruence target (left.substitute sigma)
        (right.substitute sigma) (first.substitute sigma)
        (second.substitute sigma)
  | .sumRightCongruence _ left right first second =>
      .sumRightCongruence target (left.substitute sigma)
        (right.substitute sigma) (first.substitute sigma)
        (second.substitute sigma)
  | .nondependentApplicationArgumentCongruence
      _ domain result function left right =>
      .nondependentApplicationArgumentCongruence target
        (domain.substitute sigma) (result.substitute sigma)
        (function.substitute sigma) (left.substitute sigma)
        (right.substitute sigma)
  | .betaUnit _ result case =>
      .betaUnit target (result.substitute sigma) (case.substitute sigma)
  | .betaPi _ domain codomain body argument =>
      .betaPi target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (body.substitute sigma.lift)
        (argument.substitute sigma)
  | .betaPiTypedEndpoints _ domain codomain body argument =>
      .betaPiTypedEndpoints target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (body.substitute sigma.lift)
        (argument.substitute sigma)
  | .betaSigmaFirst _ domain codomain first second =>
      .betaSigmaFirst target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (first.substitute sigma)
        (second.substitute sigma)
  | .betaSigmaSecond _ domain codomain first second =>
      .betaSigmaSecond target (domain.substitute sigma)
        (codomain.substitute sigma.lift) (first.substitute sigma)
        (second.substitute sigma)
  | .betaSumLeft _ left right result leftCase rightCase value =>
      .betaSumLeft target (left.substitute sigma) (right.substitute sigma)
        (result.substitute sigma) (leftCase.substitute sigma.lift)
        (rightCase.substitute sigma.lift) (value.substitute sigma)
  | .betaSumRight _ left right result leftCase rightCase value =>
      .betaSumRight target (left.substitute sigma) (right.substitute sigma)
        (result.substitute sigma) (leftCase.substitute sigma.lift)
        (rightCase.substitute sigma.lift) (value.substitute sigma)
  | .betaIdentity _ domain value motive reflexiveCase =>
      .betaIdentity target (domain.substitute sigma) (value.substitute sigma)
        (motive.substitute sigma.lift.lift)
        (reflexiveCase.substitute sigma)
  | .betaW _ polynomial result step layer =>
      .betaW target (polynomial.substitute sigma) (result.substitute sigma)
        (step.substitute sigma) (layer.substitute sigma)
  | .betaPolynomialMapConstant
      _ constant source result function layer =>
      .betaPolynomialMapConstant target (constant.substitute sigma)
        (source.substitute sigma) (result.substitute sigma)
        (function.substitute sigma) (layer.substitute sigma)
  | .betaPolynomialMapRecursive _ source result function layer =>
      .betaPolynomialMapRecursive target (source.substitute sigma)
        (result.substitute sigma) (function.substitute sigma)
        (layer.substitute sigma)
  | .betaPolynomialMapSumLeft
      _ left right source result function layer =>
      .betaPolynomialMapSumLeft target (left.substitute sigma)
        (right.substitute sigma) (source.substitute sigma)
        (result.substitute sigma) (function.substitute sigma)
        (layer.substitute sigma)
  | .betaPolynomialMapSumRight
      _ left right source result function layer =>
      .betaPolynomialMapSumRight target (left.substitute sigma)
        (right.substitute sigma) (source.substitute sigma)
        (result.substitute sigma) (function.substitute sigma)
        (layer.substitute sigma)
  | .betaPolynomialMapProduct
      _ domain body source result function layer =>
      .betaPolynomialMapProduct target (domain.substitute sigma)
        (body.substitute sigma.lift) (source.substitute sigma)
        (result.substitute sigma) (function.substitute sigma)
        (layer.substitute sigma)
  | .typeNu _ symbol => .typeNu target symbol
  | .out _ symbol value => .out target symbol (value.substitute sigma)
  | .coiter _ symbol carrier step seed =>
      .coiter target symbol (carrier.substitute sigma) (step.substitute sigma)
        (seed.substitute sigma)
  | .betaOutCoiter _ symbol carrier step seed =>
      .betaOutCoiter target symbol (carrier.substitute sigma)
        (step.substitute sigma) (seed.substitute sigma)
  | .outCongruence _ symbol left right =>
      .outCongruence target symbol (left.substitute sigma)
        (right.substitute sigma)
  | .coiterStepCongruence _ symbol carrier left right seed =>
      .coiterStepCongruence target symbol (carrier.substitute sigma)
        (left.substitute sigma) (right.substitute sigma)
        (seed.substitute sigma)
  | .coiterSeedCongruence _ symbol carrier step left right =>
      .coiterSeedCongruence target symbol (carrier.substitute sigma)
        (step.substitute sigma) (left.substitute sigma)
        (right.substitute sigma)

/-- Exactly the rules whose substituted application is rebuilt structurally.
Context formation and variables consume dedicated proof-relevant authorities. -/
def K1InfinityRuleCode.structurallySubstitutable
    {signature : K1InfinitySignature base} : K1InfinityRuleCode signature → Bool
  | .contextEmpty | .contextExtend _ _ | .variable _ _ => false
  | .typeEmpty _ | .typeUnit _ | .typePi _ _ _ | .typeSigma _ _ _
  | .typeSum _ _ _ | .typeIdentity _ _ _ _ | .typeRelation _ _ _
  | .polynomialConstant _ _ | .polynomialRecursive _
  | .polynomialSum _ _ _ | .polynomialProduct _ _ _ | .typeW _ _
  | .emptyElim _ _ _ | .unitIntro _ | .unitElim _ _ _ _
  | .abstraction _ _ _ _
  | .application _ _ _ _ _ | .sigmaPair _ _ _ _ _
  | .sigmaFirst _ _ _ _ | .sigmaSecond _ _ _ _
  | .sumLeft _ _ _ _ | .sumRight _ _ _ _ | .sumElim _ _ _ _ _ _ _
  | .refl _ _ _ | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
  | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
  | .typeReflexivity _ _ | .typeSymmetry _ _ _
  | .typeTransitivity _ _ _ _ | .termReflexivity _ _ _
  | .termSymmetry _ _ _ _ | .termTransitivity _ _ _ _ _
  | .conversion _ _ _ _ | .typeSigmaCongruence _ _ _ _
  | .sigmaPairCongruence _ _ _ _ _ _ | .typePiCongruence _ _ _ _
  | .piAbstractionCongruence _ _ _ _ _
  | .piApplicationCongruence _ _ _ _ _ _
  | .sumLeftCongruence _ _ _ _ _ | .sumRightCongruence _ _ _ _ _
  | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
  | .betaUnit _ _ _ | .betaPi _ _ _ _ _ | .betaPiTypedEndpoints _ _ _ _ _
  | .betaSigmaFirst _ _ _ _ _ | .betaSigmaSecond _ _ _ _ _
  | .betaSumLeft _ _ _ _ _ _ _ | .betaSumRight _ _ _ _ _ _ _
  | .betaIdentity _ _ _ _ _ | .betaW _ _ _ _ _
  | .betaPolynomialMapConstant _ _ _ _ _ _
  | .betaPolynomialMapRecursive _ _ _ _ _
  | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | .betaPolynomialMapSumRight _ _ _ _ _ _ _
  | .betaPolynomialMapProduct _ _ _ _ _ _ _
  | .typeNu _ _ | .out _ _ _ | .coiter _ _ _ _ _
  | .betaOutCoiter _ _ _ _ _ | .outCongruence _ _ _ _
  | .coiterStepCongruence _ _ _ _ _ _
  | .coiterSeedCongruence _ _ _ _ _ _ => true

theorem K1InfinityRuleCode.contextFormationCode_conclusion
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope) :
    (K1InfinityRuleCode.contextFormationCode context).conclusion =
      .wellFormedContext context := by
  cases context <;> rfl

/-- Insert a declaration below the whole suffix.  Every suffix declaration is
renamed by the insertion already calculated before it. -/
def K1InfinityContextSuffix.insert
    {signature : K1InfinitySignature base} {baseScope sourceScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {source : K1InfinityContext signature sourceScope}
    (suffix : K1InfinityContextSuffix signature base source)
    (inserted : K1InfinityRawType signature baseScope) :
    K1InfinityInsertedContext signature source :=
  match suffix with
  | .nil =>
      { targetScope := baseScope + 1
        target := base.append inserted
        map := K1InfinityRenaming.weaken baseScope }
  | .append initial type =>
      let previous := initial.insert inserted
      { targetScope := previous.targetScope + 1
        target := previous.target.append (type.rename previous.map)
        map := previous.map.lift }

private theorem twoArgumentExact
    {First Second Result : Type}
    (function : First → Second → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond) :
    function leftFirst leftSecond = function rightFirst rightSecond := by
  cases firstExact
  cases secondExact
  rfl

private theorem fourArgumentExact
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

private theorem fiveArgumentExact
    {First Second Third Fourth Fifth Result : Type}
    (function : First → Second → Third → Fourth → Fifth → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    {leftThird rightThird : Third} {leftFourth rightFourth : Fourth}
    {leftFifth rightFifth : Fifth}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond)
    (thirdExact : leftThird = rightThird)
    (fourthExact : leftFourth = rightFourth)
    (fifthExact : leftFifth = rightFifth) :
    function leftFirst leftSecond leftThird leftFourth leftFifth =
      function rightFirst rightSecond rightThird rightFourth rightFifth := by
  cases firstExact
  cases secondExact
  cases thirdExact
  cases fourthExact
  cases fifthExact
  rfl

/-- Weakening after a received renaming is pointwise the same as lifting the
renaming after source weakening. -/
theorem K1InfinityRenaming.weaken_naturality
    {source target : Nat}
    (rho : K1InfinityRenaming source target)
    (index : Fin source) :
    (K1InfinityRenaming.weaken source).compose rho.lift index =
      rho.compose (K1InfinityRenaming.weaken target) index :=
  rfl

/-- A lifted renaming retains the freshly bound variable exactly. -/
theorem K1InfinityRenaming.lift_zero
    {source target : Nat}
    (rho : K1InfinityRenaming source target) :
    rho.lift (0 : Fin (source + 1)) = (0 : Fin (target + 1)) :=
  rfl

/-- A lifted substitution maps the freshly bound variable to itself. -/
theorem K1InfinitySubstitution.lift_zero
    {signature : K1InfinitySignature base} {source target : Nat}
    (sigma : K1InfinitySubstitution signature source target) :
    sigma.lift (0 : Fin (source + 1)) =
      K1InfinityRawTerm.variable (0 : Fin (target + 1)) :=
  rfl

/-- The numeral notation and the explicit proof-relevant presentation of the
fresh de Bruijn variable denote the same raw term. -/
theorem K1InfinityRawTerm.variable_zero
    {signature : K1InfinitySignature base} {scope : Nat} :
    (K1InfinityRawTerm.variable (signature := signature)
      (0 : Fin (scope + 1))) =
      K1InfinityRawTerm.variable ⟨0, Nat.zero_lt_succ scope⟩ := by
  rfl

/-- Renaming a weakened type commutes with weakening. -/
theorem K1InfinityRawType.rename_weaken_naturality
    {signature : K1InfinitySignature base} {source target : Nat}
    (type : K1InfinityRawType signature source)
    (rho : K1InfinityRenaming source target) :
    (type.rename (K1InfinityRenaming.weaken source)).rename rho.lift =
      (type.rename rho).rename (K1InfinityRenaming.weaken target) :=
  (type.rename_composition (K1InfinityRenaming.weaken source) rho.lift).trans
    ((type.rename_congr
      ((K1InfinityRenaming.weaken source).compose rho.lift)
      (rho.compose (K1InfinityRenaming.weaken target))
      (K1InfinityRenaming.weaken_naturality rho)).trans
      (type.rename_composition rho (K1InfinityRenaming.weaken target)).symm)

/-- The analogous weakening square for terms. -/
theorem K1InfinityRawTerm.rename_weaken_naturality
    {signature : K1InfinitySignature base} {source target : Nat}
    (term : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (term.rename (K1InfinityRenaming.weaken source)).rename rho.lift =
      (term.rename rho).rename (K1InfinityRenaming.weaken target) :=
  (term.rename_composition (K1InfinityRenaming.weaken source) rho.lift).trans
    ((term.rename_congr
      ((K1InfinityRenaming.weaken source).compose rho.lift)
      (rho.compose (K1InfinityRenaming.weaken target))
      (K1InfinityRenaming.weaken_naturality rho)).trans
      (term.rename_composition rho (K1InfinityRenaming.weaken target)).symm)

/-- The weakening square for polynomial codes. -/
theorem K1InfinityPolynomialCode.rename_weaken_naturality
    {signature : K1InfinitySignature base} {source target : Nat}
    (code : K1InfinityPolynomialCode signature source)
    (rho : K1InfinityRenaming source target) :
    (code.rename (K1InfinityRenaming.weaken source)).rename rho.lift =
      (code.rename rho).rename (K1InfinityRenaming.weaken target) :=
  (code.rename_composition (K1InfinityRenaming.weaken source) rho.lift).trans
    ((code.rename_congr
      ((K1InfinityRenaming.weaken source).compose rho.lift)
      (rho.compose (K1InfinityRenaming.weaken target))
      (K1InfinityRenaming.weaken_naturality rho)).trans
      (code.rename_composition rho (K1InfinityRenaming.weaken target)).symm)

/-- Lookup through a generalized insertion is exact.  This is the variable
case needed by weakening below binders; the target type is read from the
calculated target context rather than reconstructed independently. -/
theorem K1InfinityContextSuffix.lookup_insert
    {signature : K1InfinitySignature base} {baseScope sourceScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {source : K1InfinityContext signature sourceScope}
    (suffix : K1InfinityContextSuffix signature base source)
    (inserted : K1InfinityRawType signature baseScope)
    (index : Fin sourceScope) :
    (source.lookup index).rename (suffix.insert inserted).map =
      (suffix.insert inserted).target.lookup
        ((suffix.insert inserted).map index) := by
  induction suffix with
  | nil => rfl
  | @append scope context initial type inductionHypothesis =>
      rcases index with ⟨position, bound⟩
      cases position with
      | zero =>
          exact type.rename_weaken_naturality
            (initial.insert inserted).map
      | succ position =>
          let oldIndex : Fin scope :=
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          exact
            ((context.lookup oldIndex).rename_weaken_naturality
              (initial.insert inserted).map).trans
              (congrArg
                (fun oldType =>
                  oldType.rename
                    (K1InfinityRenaming.weaken
                      (initial.insert inserted).targetScope))
                (inductionHypothesis oldIndex))

/-- Transport a `K1Infinity` derivation only along an exact judgment equality. -/
def transportK1InfinityDerivation
    {signature : K1InfinitySignature base}
    {left right : K1InfinityJudgment signature}
    (exact : left = right) :
    Derivation signature left → Derivation signature right :=
  exact ▸ id

/-- Reified context extension consuming the two formation authorities that
justify it. -/
def extendK1InfinityContextFormation
    {signature : K1InfinitySignature base} {scope : Nat}
    {context : K1InfinityContext signature scope}
    {type : K1InfinityRawType signature scope}
    (contextFormation :
      Derivation signature (.wellFormedContext context))
    (typeFormation :
      Derivation signature (.wellFormedType context type)) :
    Derivation signature (.wellFormedContext (context.append type)) :=
  .apply (K1InfinityChecking.acceptedRule signature (.contextExtend context type))
    (.cons contextFormation (.cons typeFormation .nil))

theorem K1InfinitySubstitution.rename_instantiate
    {signature : K1InfinitySignature base} {source target : Nat}
    (value : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target)
    (index : Fin (source + 1)) :
    K1InfinitySubstitution.renameImages
        (K1InfinitySubstitution.instantiate value) rho index =
      K1InfinitySubstitution.instantiate (value.rename rho) (rho.lift index) := by
  rcases index with ⟨position, bound⟩
  cases position <;> rfl

/-- Renaming commutes with one-variable instantiation of a type. -/
theorem K1InfinityRawType.rename_instantiate
    {signature : K1InfinitySignature base} {source target : Nat}
    (body : K1InfinityRawType signature (source + 1))
    (value : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (body.instantiate value).rename rho =
      (body.rename rho.lift).instantiate (value.rename rho) :=
  (body.rename_afterSubstitution (K1InfinitySubstitution.instantiate value) rho).trans
    ((body.substitute_congr
      (K1InfinitySubstitution.renameImages
        (K1InfinitySubstitution.instantiate value) rho)
      (K1InfinitySubstitution.precomposeRenaming rho.lift
        (K1InfinitySubstitution.instantiate (value.rename rho)))
      (K1InfinitySubstitution.rename_instantiate value rho)).trans
      (body.substitute_afterRenaming rho.lift
        (K1InfinitySubstitution.instantiate (value.rename rho))).symm)

/-- Renaming commutes with one-variable instantiation of a term. -/
theorem K1InfinityRawTerm.rename_instantiate
    {signature : K1InfinitySignature base} {source target : Nat}
    (body : K1InfinityRawTerm signature (source + 1))
    (value : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (body.instantiate value).rename rho =
      (body.rename rho.lift).instantiate (value.rename rho) :=
  (body.rename_afterSubstitution (K1InfinitySubstitution.instantiate value) rho).trans
    ((body.substitute_congr
      (K1InfinitySubstitution.renameImages
        (K1InfinitySubstitution.instantiate value) rho)
      (K1InfinitySubstitution.precomposeRenaming rho.lift
        (K1InfinitySubstitution.instantiate (value.rename rho)))
      (K1InfinitySubstitution.rename_instantiate value rho)).trans
      (body.substitute_afterRenaming rho.lift
        (K1InfinitySubstitution.instantiate (value.rename rho))).symm)

/-- Renaming the two-place instantiation map is exact pointwise. -/
theorem K1InfinitySubstitution.rename_instantiateTwo
    {signature : K1InfinitySignature base} {source target : Nat}
    (previous newest : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target)
    (index : Fin (source + 2)) :
    K1InfinitySubstitution.renameImages
        (K1InfinitySubstitution.instantiateTwo previous newest) rho index =
      K1InfinitySubstitution.instantiateTwo
        (previous.rename rho) (newest.rename rho) (rho.lift.lift index) := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      cases position <;> rfl

/-- Renaming commutes with two-variable instantiation. -/
theorem K1InfinityRawType.rename_instantiateTwo
    {signature : K1InfinitySignature base} {source target : Nat}
    (body : K1InfinityRawType signature (source + 2))
    (previous newest : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (body.instantiateTwo previous newest).rename rho =
      (body.rename rho.lift.lift).instantiateTwo
        (previous.rename rho) (newest.rename rho) :=
  (body.rename_afterSubstitution
    (K1InfinitySubstitution.instantiateTwo previous newest) rho).trans
    ((body.substitute_congr
      (K1InfinitySubstitution.renameImages
        (K1InfinitySubstitution.instantiateTwo previous newest) rho)
      (K1InfinitySubstitution.precomposeRenaming rho.lift.lift
        (K1InfinitySubstitution.instantiateTwo
          (previous.rename rho) (newest.rename rho)))
      (K1InfinitySubstitution.rename_instantiateTwo previous newest rho)).trans
      (body.substitute_afterRenaming rho.lift.lift
        (K1InfinitySubstitution.instantiateTwo
          (previous.rename rho) (newest.rename rho))).symm)

set_option linter.defProp false in
/-- Polynomial action is natural under renaming. -/
def K1InfinityPolynomialCode.action_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (code : K1InfinityPolynomialCode signature source)
    (carrier : K1InfinityRawType signature source)
    (rho : K1InfinityRenaming source target) :
    (code.action carrier).rename rho =
      (code.rename rho).action (carrier.rename rho) :=
  match code with
  | .constant _type => rfl
  | .recursive => rfl
  | .sum left right =>
      twoArgumentExact K1InfinityRawType.sum
        (left.action_rename carrier rho)
        (right.action_rename carrier rho)
  | .product _domain body =>
      twoArgumentExact K1InfinityRawType.pi rfl
        ((body.action_rename
          (carrier.rename (K1InfinityRenaming.weaken source)) rho.lift).trans
          (congrArg (fun recursive =>
            (body.rename rho.lift).action recursive)
            (carrier.rename_weaken_naturality rho)))

/-- The reflexive identity motive is natural under renaming. -/
theorem K1InfinityRuleSupport.identityReflexiveType_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (motive : K1InfinityRawType signature (source + 2))
    (left : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (K1InfinityRuleSupport.identityReflexiveType motive left).rename rho =
      K1InfinityRuleSupport.identityReflexiveType
        (motive.rename rho.lift.lift) (left.rename rho) := by
  unfold K1InfinityRuleSupport.identityReflexiveType
  exact motive.rename_instantiateTwo left (.refl left) rho

/-- The instantiated identity result is natural under renaming. -/
theorem K1InfinityRuleSupport.identityResultType_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (motive : K1InfinityRawType signature (source + 2))
    (right proof : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (K1InfinityRuleSupport.identityResultType motive right proof).rename rho =
      K1InfinityRuleSupport.identityResultType (motive.rename rho.lift.lift)
        (right.rename rho) (proof.rename rho) :=
  motive.rename_instantiateTwo right proof rho

/-- The two-binder context of identity elimination is preserved by the
lifted renaming calculated from the outer context action. -/
theorem K1InfinityRuleSupport.identityMotiveContext_rename
    {signature : K1InfinitySignature base} {source targetScope : Nat}
    (target : K1InfinityContext signature targetScope)
    (domain : K1InfinityRawType signature source)
    (left : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source targetScope) :
    (target.append (domain.rename rho)).append
        ((K1InfinityRawType.identity
          (domain.rename (K1InfinityRenaming.weaken source))
          (left.rename (K1InfinityRenaming.weaken source))
          (.variable ⟨0, Nat.zero_lt_succ _⟩)).rename rho.lift) =
      K1InfinityRuleSupport.identityMotiveContext target
        (domain.rename rho) (left.rename rho) := by
  unfold K1InfinityRuleSupport.identityMotiveContext
  rw [K1InfinityRawType.rename]
  rw [domain.rename_weaken_naturality rho]
  rw [left.rename_weaken_naturality rho]
  rfl

/-- The recursive function inserted by the `W` computation rule is natural
under renaming. -/
theorem K1InfinityRuleSupport.wRecursiveFunction_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (code : K1InfinityPolynomialCode signature source)
    (result : K1InfinityRawType signature source)
    (step : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (K1InfinityRuleSupport.wRecursiveFunction code result step).rename rho =
      K1InfinityRuleSupport.wRecursiveFunction
        (code.rename rho) (result.rename rho) (step.rename rho) := by
  unfold K1InfinityRuleSupport.wRecursiveFunction
  apply twoArgumentExact K1InfinityRawTerm.abstraction
  · rfl
  · exact fourArgumentExact K1InfinityRawTerm.wRec
      (code.rename_weaken_naturality rho)
      (result.rename_weaken_naturality rho)
      (step.rename_weaken_naturality rho)
      rfl

/-- The pointwise dependent-product map result is natural under renaming. -/
theorem K1InfinityRuleSupport.polynomialProductMapResult_rename
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    (domain : K1InfinityRawType signature sourceScope)
    (body : K1InfinityPolynomialCode signature (sourceScope + 1))
    (source target : K1InfinityRawType signature sourceScope)
    (function layer : K1InfinityRawTerm signature sourceScope)
    (rho : K1InfinityRenaming sourceScope targetScope) :
    (K1InfinityRuleSupport.polynomialProductMapResult
      domain body source target function layer).rename rho =
      K1InfinityRuleSupport.polynomialProductMapResult
        (domain.rename rho) (body.rename rho.lift)
        (source.rename rho) (target.rename rho)
        (function.rename rho) (layer.rename rho) := by
  unfold K1InfinityRuleSupport.polynomialProductMapResult
  apply twoArgumentExact K1InfinityRawTerm.abstraction rfl
  exact fiveArgumentExact K1InfinityRawTerm.polynomialMap rfl
    (source.rename_weaken_naturality rho)
    (target.rename_weaken_naturality rho)
    (function.rename_weaken_naturality rho)
    (twoArgumentExact K1InfinityRawTerm.application
      (layer.rename_weaken_naturality rho) rfl)

/-- The received base polynomial is closed, hence its transport is natural
under every renaming between target scopes. -/
theorem K1InfinityRuleSupport.basePolynomialAt_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature target)
    (symbol : Fin signature.coalgebraCount)
    (rho : K1pRenaming source target) :
    (K1InfinityRuleSupport.basePolynomialAt sourceContext symbol).rename rho =
      K1InfinityRuleSupport.basePolynomialAt targetContext symbol := by
  unfold K1InfinityRuleSupport.basePolynomialAt
  rw [K1pPolynomialCode.rename_composition]
  exact K1pPolynomialCode.rename_congr _ _
    (fun index => Fin.elim0 index) _

/-- A received closed signature polynomial is independent of the chosen
context presentation and is natural under every scope renaming. -/
theorem K1InfinityRuleSupport.coinductivePolynomialAt_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature target)
    (symbol : Fin signature.coalgebraCount)
    (rho : K1InfinityRenaming source target) :
    (K1InfinityRuleSupport.coinductivePolynomialAt sourceContext symbol).rename rho =
      K1InfinityRuleSupport.coinductivePolynomialAt targetContext symbol := by
  unfold K1InfinityRuleSupport.coinductivePolynomialAt
    K1InfinityRuleSupport.basePolynomialAt
  rw [embedK1pInK1InfinityPolynomial_rename]
  rw [embedK1pInK1InfinityPolynomial_rename]
  rw [K1InfinityPolynomialCode.rename_composition]
  exact K1InfinityPolynomialCode.rename_congr _ _
    (fun index => Fin.elim0 index) _

/-- The step type calculated from a signature polynomial commutes with
renaming of its context and carrier. -/
theorem K1InfinityRuleSupport.stepType_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature target)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature source)
    (rho : K1InfinityRenaming source target) :
    (K1InfinityRuleSupport.stepType sourceContext symbol carrier).rename rho =
      K1InfinityRuleSupport.stepType targetContext symbol
        (carrier.rename rho) := by
  unfold K1InfinityRuleSupport.stepType
  rw [K1InfinityRawType.rename]
  rw [K1InfinityPolynomialCode.action_rename]
  rw [K1InfinityRuleSupport.coinductivePolynomialAt_rename
    (sourceContext.append carrier)
    (targetContext.append (carrier.rename rho)) symbol rho.lift]
  rw [carrier.rename_weaken_naturality rho]

/-- The internally generated recursive coiterator function is natural under
renaming of the received carrier and step. -/
theorem K1InfinityRuleSupport.coiterFunction_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature source)
    (step : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (K1InfinityRuleSupport.coiterFunction symbol carrier step).rename rho =
      K1InfinityRuleSupport.coiterFunction symbol (carrier.rename rho)
        (step.rename rho) := by
  unfold K1InfinityRuleSupport.coiterFunction
  simp only [K1InfinityRawTerm.rename]
  rw [carrier.rename_weaken_naturality rho]
  rw [step.rename_weaken_naturality rho]
  exact congrArg
    (fun index => K1InfinityRawTerm.abstraction (carrier.rename rho)
      (.coiter symbol
        ((carrier.rename rho).rename (K1InfinityRenaming.weaken target))
        ((step.rename rho).rename (K1InfinityRenaming.weaken target))
        (.variable index)))
    (K1InfinityRenaming.lift_zero rho)

/-- The calculated right endpoint of destructor-after-coiteration is natural
under renaming. -/
theorem K1InfinityRuleSupport.betaRight_rename
    {signature : K1InfinitySignature base} {source target : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature target)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature source)
    (step seed : K1InfinityRawTerm signature source)
    (rho : K1InfinityRenaming source target) :
    (K1InfinityRuleSupport.betaRight sourceContext symbol carrier step seed).rename rho =
      K1InfinityRuleSupport.betaRight targetContext symbol (carrier.rename rho)
        (step.rename rho) (seed.rename rho) := by
  unfold K1InfinityRuleSupport.betaRight
  simp only [K1InfinityRawTerm.rename]
  rw [K1InfinityRuleSupport.coinductivePolynomialAt_rename
    sourceContext targetContext symbol rho]
  rw [K1InfinityRuleSupport.coiterFunction_rename symbol carrier step rho]
  rw [K1InfinityRawType.rename]

/-- The target code calculated from an insertion has exactly the renamed
conclusion of the source code. -/
theorem K1InfinityRuleCode.renameAt_conclusion_insert
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    {baseScope : Nat}
    {base : K1InfinityContext signature baseScope}
    (suffix : K1InfinityContextSuffix signature base code.conclusion.context)
    (inserted : K1InfinityRawType signature baseScope) :
    (code.conclusion.view.rename (suffix.insert inserted).target
        (suffix.insert inserted).map).judgment =
      (code.renameAt (suffix.insert inserted).target
        (suffix.insert inserted).map).conclusion := by
  cases code
  case contextEmpty =>
    exact (K1InfinityRuleCode.contextFormationCode_conclusion
      (suffix.insert inserted).target).symm
  case contextExtend =>
    exact (K1InfinityRuleCode.contextFormationCode_conclusion
      (suffix.insert inserted).target).symm
  case «variable» context index =>
    exact congrArg
      (fun expected =>
        K1InfinityJudgment.hasType (suffix.insert inserted).target
          (.variable ((suffix.insert inserted).map index)) expected)
      (K1InfinityContextSuffix.lookup_insert suffix inserted index)
  all_goals
    dsimp [K1InfinityRuleCode.conclusion, K1InfinityJudgment.context,
      K1InfinityJudgment.scope, K1InfinityJudgment.view, K1InfinityJudgmentAt.rename,
      K1InfinityJudgmentAt.judgment, K1InfinityRuleCode.renameAt]
  all_goals
    repeat' first
      | rw [K1InfinityRawType.rename]
      | rw [K1InfinityRawTerm.rename]
      | rw [K1InfinityPolynomialCode.rename]
      | rw [K1InfinityRelationArguments.rename]
      | rw [K1InfinityRawType.rename_instantiate]
      | rw [K1InfinityRawTerm.rename_instantiate]
      | rw [K1InfinityRawType.rename_instantiateTwo]
      | rw [K1InfinityPolynomialCode.action_rename]
      | rw [K1InfinityRuleSupport.identityReflexiveType_rename]
      | rw [K1InfinityRuleSupport.identityResultType_rename]
      | rw [K1InfinityRuleSupport.wRecursiveFunction_rename]
      | rw [K1InfinityRuleSupport.polynomialProductMapResult_rename]
      | rw [K1InfinityRuleSupport.coinductivePolynomialAt_rename]
      | rw [K1InfinityRuleSupport.betaRight_rename]
  all_goals rfl

/-- Substitute in an indexed judgment while replacing its context by the
exact target context retained by the typed substitution receipt. -/
def K1InfinityJudgmentAt.substitute
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    (targetContext : K1InfinityContext signature targetScope)
    (sigma : K1InfinitySubstitution signature sourceScope targetScope) :
    K1InfinityJudgmentAt signature sourceContext →
      K1InfinityJudgmentAt signature targetContext
  | .contextFormation => .contextFormation
  | .typeFormation type => .typeFormation (type.substitute sigma)
  | .polynomialFormation code =>
      .polynomialFormation (code.substitute sigma)
  | .typing term type =>
      .typing (term.substitute sigma) (type.substitute sigma)
  | .typeEquality left right =>
      .typeEquality (left.substitute sigma) (right.substitute sigma)
  | .termEquality left right type =>
      .termEquality (left.substitute sigma) (right.substitute sigma)
        (type.substitute sigma)

/-- Substitution lifted under a binder, after source weakening, is the
weakening of the original substitution image. -/
theorem K1InfinitySubstitution.weaken_lift
    {signature : K1InfinitySignature base} {source target : Nat}
    (sigma : K1InfinitySubstitution signature source target)
    (index : Fin source) :
    K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken source) sigma.lift index =
      K1InfinitySubstitution.renameImages sigma
        (K1InfinityRenaming.weaken target) index :=
  rfl

/-- Substituting a weakened type by a lifted substitution equals weakening
the substituted type. -/
theorem K1InfinityRawType.substitute_weaken_naturality
    {signature : K1InfinitySignature base} {source target : Nat}
    (type : K1InfinityRawType signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (type.rename (K1InfinityRenaming.weaken source)).substitute sigma.lift =
      (type.substitute sigma).rename (K1InfinityRenaming.weaken target) :=
  (type.substitute_afterRenaming (K1InfinityRenaming.weaken source) sigma.lift).trans
    ((type.substitute_congr
      (K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken source) sigma.lift)
      (K1InfinitySubstitution.renameImages sigma (K1InfinityRenaming.weaken target))
      (K1InfinitySubstitution.weaken_lift sigma)).trans
      (type.rename_afterSubstitution sigma
        (K1InfinityRenaming.weaken target)).symm)

/-- The analogous square for terms. -/
theorem K1InfinityRawTerm.substitute_weaken_naturality
    {signature : K1InfinitySignature base} {source target : Nat}
    (term : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (term.rename (K1InfinityRenaming.weaken source)).substitute sigma.lift =
      (term.substitute sigma).rename (K1InfinityRenaming.weaken target) :=
  (term.substitute_afterRenaming (K1InfinityRenaming.weaken source) sigma.lift).trans
    ((term.substitute_congr
      (K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken source) sigma.lift)
      (K1InfinitySubstitution.renameImages sigma (K1InfinityRenaming.weaken target))
      (K1InfinitySubstitution.weaken_lift sigma)).trans
      (term.rename_afterSubstitution sigma
        (K1InfinityRenaming.weaken target)).symm)

/-- The analogous square for polynomial codes. -/
theorem K1InfinityPolynomialCode.substitute_weaken_naturality
    {signature : K1InfinitySignature base} {source target : Nat}
    (code : K1InfinityPolynomialCode signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (code.rename (K1InfinityRenaming.weaken source)).substitute sigma.lift =
      (code.substitute sigma).rename (K1InfinityRenaming.weaken target) :=
  (code.substitute_afterRenaming (K1InfinityRenaming.weaken source) sigma.lift).trans
    ((code.substitute_congr
      (K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken source) sigma.lift)
      (K1InfinitySubstitution.renameImages sigma (K1InfinityRenaming.weaken target))
      (K1InfinitySubstitution.weaken_lift sigma)).trans
      (code.rename_afterSubstitution sigma
        (K1InfinityRenaming.weaken target)).symm)




/-- Instantiating immediately after weakening is the identity substitution,
pointwise. -/
theorem K1InfinitySubstitution.instantiate_after_weaken
    {signature : K1InfinitySignature base} {scope : Nat}
    (value : K1InfinityRawTerm signature scope)
    (index : Fin scope) :
    K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken scope)
        (K1InfinitySubstitution.instantiate value) index =
      K1InfinitySubstitution.identity signature scope index :=
  rfl

/-- A term weakened once and instantiated at the new head returns exactly the
received term. -/
theorem K1InfinityRawTerm.substitute_instantiate_after_weaken
    {signature : K1InfinitySignature base} {scope : Nat}
    (term value : K1InfinityRawTerm signature scope) :
    (term.rename (K1InfinityRenaming.weaken scope)).substitute
        (K1InfinitySubstitution.instantiate value) = term :=
  (term.substitute_afterRenaming
    (K1InfinityRenaming.weaken scope)
    (K1InfinitySubstitution.instantiate value)).trans
    ((term.substitute_congr
      (K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken scope)
        (K1InfinitySubstitution.instantiate value))
      (K1InfinitySubstitution.identity signature scope)
      (K1InfinitySubstitution.instantiate_after_weaken value)).trans
      term.substitute_identity)

/-- A type weakened once and instantiated at the new head returns exactly the
received type. -/
theorem K1InfinityRawType.substitute_instantiate_after_weaken
    {signature : K1InfinitySignature base} {scope : Nat}
    (type : K1InfinityRawType signature scope)
    (value : K1InfinityRawTerm signature scope) :
    (type.rename (K1InfinityRenaming.weaken scope)).substitute
        (K1InfinitySubstitution.instantiate value) = type :=
  (type.substitute_afterRenaming
    (K1InfinityRenaming.weaken scope)
    (K1InfinitySubstitution.instantiate value)).trans
    ((type.substitute_congr
      (K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken scope)
        (K1InfinitySubstitution.instantiate value))
      (K1InfinitySubstitution.identity signature scope)
      (K1InfinitySubstitution.instantiate_after_weaken value)).trans
      type.substitute_identity)

/-- The same cancellation law for strictly-positive polynomial codes. -/
theorem K1InfinityPolynomialCode.substitute_instantiate_after_weaken
    {signature : K1InfinitySignature base} {scope : Nat}
    (code : K1InfinityPolynomialCode signature scope)
    (value : K1InfinityRawTerm signature scope) :
    (code.rename (K1InfinityRenaming.weaken scope)).substitute
        (K1InfinitySubstitution.instantiate value) = code :=
  (code.substitute_afterRenaming
    (K1InfinityRenaming.weaken scope)
    (K1InfinitySubstitution.instantiate value)).trans
    ((code.substitute_congr
      (K1InfinitySubstitution.precomposeRenaming
        (K1InfinityRenaming.weaken scope)
        (K1InfinitySubstitution.instantiate value))
      (K1InfinitySubstitution.identity signature scope)
      (K1InfinitySubstitution.instantiate_after_weaken value)).trans
      code.substitute_identity)

/-- The composition governing substitution through top instantiation is
pointwise exact. -/
theorem K1InfinitySubstitution.compose_instantiate
    {signature : K1InfinitySignature base} {source target : Nat}
    (value : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target)
    (index : Fin (source + 1)) :
    (K1InfinitySubstitution.instantiate value).compose sigma index =
      sigma.lift.compose
        (K1InfinitySubstitution.instantiate (value.substitute sigma)) index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      exact (K1InfinityRawTerm.substitute_instantiate_after_weaken
        (sigma ⟨position, Nat.lt_of_succ_lt_succ bound⟩)
        (value.substitute sigma)).symm

/-- Substitution commutes with one-variable instantiation of a type. -/
theorem K1InfinityRawType.substitute_instantiate
    {signature : K1InfinitySignature base} {source target : Nat}
    (body : K1InfinityRawType signature (source + 1))
    (value : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (body.instantiate value).substitute sigma =
      (body.substitute sigma.lift).instantiate (value.substitute sigma) :=
  (body.substitute_composition
    (K1InfinitySubstitution.instantiate value) sigma).trans
    ((body.substitute_congr
      ((K1InfinitySubstitution.instantiate value).compose sigma)
      (sigma.lift.compose
        (K1InfinitySubstitution.instantiate (value.substitute sigma)))
      (K1InfinitySubstitution.compose_instantiate value sigma)).trans
      (body.substitute_composition sigma.lift
        (K1InfinitySubstitution.instantiate (value.substitute sigma))).symm)

/-- Substitution commutes with one-variable instantiation of a term. -/
theorem K1InfinityRawTerm.substitute_instantiate
    {signature : K1InfinitySignature base} {source target : Nat}
    (body : K1InfinityRawTerm signature (source + 1))
    (value : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (body.instantiate value).substitute sigma =
      (body.substitute sigma.lift).instantiate (value.substitute sigma) :=
  (body.substitute_composition
    (K1InfinitySubstitution.instantiate value) sigma).trans
    ((body.substitute_congr
      ((K1InfinitySubstitution.instantiate value).compose sigma)
      (sigma.lift.compose
        (K1InfinitySubstitution.instantiate (value.substitute sigma)))
      (K1InfinitySubstitution.compose_instantiate value sigma)).trans
      (body.substitute_composition sigma.lift
        (K1InfinitySubstitution.instantiate (value.substitute sigma))).symm)

/-- Instantiating the two newest variables after two weakenings is pointwise
the identity substitution. -/
theorem K1InfinitySubstitution.instantiateTwo_after_weakenTwo
    {signature : K1InfinitySignature base} {scope : Nat}
    (previous newest : K1InfinityRawTerm signature scope)
    (index : Fin scope) :
    K1InfinitySubstitution.precomposeRenaming
        ((K1InfinityRenaming.weaken scope).compose
          (K1InfinityRenaming.weaken (scope + 1)))
        (K1InfinitySubstitution.instantiateTwo previous newest) index =
      K1InfinitySubstitution.identity signature scope index :=
  rfl

/-- A term weakened twice and instantiated at the two new heads returns the
received term. -/
theorem K1InfinityRawTerm.substitute_instantiateTwo_after_weakenTwo
    {signature : K1InfinitySignature base} {scope : Nat}
    (term previous newest : K1InfinityRawTerm signature scope) :
    ((term.rename (K1InfinityRenaming.weaken scope)).rename
        (K1InfinityRenaming.weaken (scope + 1))).substitute
        (K1InfinitySubstitution.instantiateTwo previous newest) = term :=
  (congrArg
    (fun current => current.substitute
      (K1InfinitySubstitution.instantiateTwo previous newest))
    (term.rename_composition (K1InfinityRenaming.weaken scope)
      (K1InfinityRenaming.weaken (scope + 1)))).trans
    ((term.substitute_afterRenaming
      ((K1InfinityRenaming.weaken scope).compose
        (K1InfinityRenaming.weaken (scope + 1)))
      (K1InfinitySubstitution.instantiateTwo previous newest)).trans
      ((term.substitute_congr
        (K1InfinitySubstitution.precomposeRenaming
          ((K1InfinityRenaming.weaken scope).compose
            (K1InfinityRenaming.weaken (scope + 1)))
          (K1InfinitySubstitution.instantiateTwo previous newest))
        (K1InfinitySubstitution.identity signature scope)
        (K1InfinitySubstitution.instantiateTwo_after_weakenTwo
          previous newest)).trans
        term.substitute_identity))

/-- A type weakened twice and instantiated at the two new heads returns the
received type. -/
theorem K1InfinityRawType.substitute_instantiateTwo_after_weakenTwo
    {signature : K1InfinitySignature base} {scope : Nat}
    (type : K1InfinityRawType signature scope)
    (previous newest : K1InfinityRawTerm signature scope) :
    ((type.rename (K1InfinityRenaming.weaken scope)).rename
        (K1InfinityRenaming.weaken (scope + 1))).substitute
        (K1InfinitySubstitution.instantiateTwo previous newest) = type :=
  (congrArg
    (fun current => current.substitute
      (K1InfinitySubstitution.instantiateTwo previous newest))
    (type.rename_composition (K1InfinityRenaming.weaken scope)
      (K1InfinityRenaming.weaken (scope + 1)))).trans
    ((type.substitute_afterRenaming
      ((K1InfinityRenaming.weaken scope).compose
        (K1InfinityRenaming.weaken (scope + 1)))
      (K1InfinitySubstitution.instantiateTwo previous newest)).trans
      ((type.substitute_congr
        (K1InfinitySubstitution.precomposeRenaming
          ((K1InfinityRenaming.weaken scope).compose
            (K1InfinityRenaming.weaken (scope + 1)))
          (K1InfinitySubstitution.instantiateTwo previous newest))
        (K1InfinitySubstitution.identity signature scope)
        (K1InfinitySubstitution.instantiateTwo_after_weakenTwo
          previous newest)).trans
        type.substitute_identity))

/-- The composition governing substitution through two-place instantiation
is pointwise exact. -/
theorem K1InfinitySubstitution.compose_instantiateTwo
    {signature : K1InfinitySignature base} {source target : Nat}
    (previous newest : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target)
    (index : Fin (source + 2)) :
    (K1InfinitySubstitution.instantiateTwo previous newest).compose sigma index =
      sigma.lift.lift.compose
        (K1InfinitySubstitution.instantiateTwo
          (previous.substitute sigma) (newest.substitute sigma)) index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      cases position with
      | zero => rfl
      | succ position =>
          exact (K1InfinityRawTerm.substitute_instantiateTwo_after_weakenTwo
            (sigma ⟨position,
              Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)⟩)
            (previous.substitute sigma) (newest.substitute sigma)).symm

/-- Substitution commutes with two-variable instantiation. -/
theorem K1InfinityRawType.substitute_instantiateTwo
    {signature : K1InfinitySignature base} {source target : Nat}
    (body : K1InfinityRawType signature (source + 2))
    (previous newest : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (body.instantiateTwo previous newest).substitute sigma =
      (body.substitute sigma.lift.lift).instantiateTwo
        (previous.substitute sigma) (newest.substitute sigma) :=
  (body.substitute_composition
    (K1InfinitySubstitution.instantiateTwo previous newest) sigma).trans
    ((body.substitute_congr
      ((K1InfinitySubstitution.instantiateTwo previous newest).compose sigma)
      (sigma.lift.lift.compose
        (K1InfinitySubstitution.instantiateTwo
          (previous.substitute sigma) (newest.substitute sigma)))
      (K1InfinitySubstitution.compose_instantiateTwo previous newest sigma)).trans
      (body.substitute_composition sigma.lift.lift
        (K1InfinitySubstitution.instantiateTwo
          (previous.substitute sigma) (newest.substitute sigma))).symm)

/-- The reflexive identity motive is natural under substitution. -/
theorem K1InfinityRuleSupport.identityReflexiveType_substitute
    {signature : K1InfinitySignature base} {source target : Nat}
    (motive : K1InfinityRawType signature (source + 2))
    (left : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (K1InfinityRuleSupport.identityReflexiveType motive left).substitute sigma =
      K1InfinityRuleSupport.identityReflexiveType
        (motive.substitute sigma.lift.lift) (left.substitute sigma) := by
  unfold K1InfinityRuleSupport.identityReflexiveType
  exact motive.substitute_instantiateTwo left (.refl left) sigma

/-- The instantiated identity result is natural under substitution. -/
theorem K1InfinityRuleSupport.identityResultType_substitute
    {signature : K1InfinitySignature base} {source target : Nat}
    (motive : K1InfinityRawType signature (source + 2))
    (right proof : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (K1InfinityRuleSupport.identityResultType motive right proof).substitute sigma =
      K1InfinityRuleSupport.identityResultType
        (motive.substitute sigma.lift.lift)
        (right.substitute sigma) (proof.substitute sigma) :=
  motive.substitute_instantiateTwo right proof sigma

/-- The two-binder identity-motive context is calculated exactly by two
successive lifts of the received substitution. -/
theorem K1InfinityRuleSupport.identityMotiveContext_substitute
    {signature : K1InfinitySignature base} {source targetScope : Nat}
    (target : K1InfinityContext signature targetScope)
    (domain : K1InfinityRawType signature source)
    (left : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source targetScope) :
    (target.append (domain.substitute sigma)).append
        ((K1InfinityRawType.identity
          (domain.rename (K1InfinityRenaming.weaken source))
          (left.rename (K1InfinityRenaming.weaken source))
          (.variable ⟨0, Nat.zero_lt_succ _⟩)).substitute sigma.lift) =
      K1InfinityRuleSupport.identityMotiveContext target
        (domain.substitute sigma) (left.substitute sigma) := by
  unfold K1InfinityRuleSupport.identityMotiveContext
  rw [K1InfinityRawType.substitute]
  rw [domain.substitute_weaken_naturality sigma]
  rw [left.substitute_weaken_naturality sigma]
  rfl

set_option linter.defProp false in
/-- Polynomial action is natural under substitution. -/
def K1InfinityPolynomialCode.action_substitute
    {signature : K1InfinitySignature base} {source target : Nat}
    (code : K1InfinityPolynomialCode signature source)
    (carrier : K1InfinityRawType signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (code.action carrier).substitute sigma =
      (code.substitute sigma).action (carrier.substitute sigma) :=
  match code with
  | .constant _type => rfl
  | .recursive => rfl
  | .sum left right =>
      twoArgumentExact K1InfinityRawType.sum
        (left.action_substitute carrier sigma)
        (right.action_substitute carrier sigma)
  | .product _domain body =>
      twoArgumentExact K1InfinityRawType.pi rfl
        ((body.action_substitute
          (carrier.rename (K1InfinityRenaming.weaken source)) sigma.lift).trans
          (congrArg (fun recursive =>
            (body.substitute sigma.lift).action recursive)
            (carrier.substitute_weaken_naturality sigma)))

/-- The recursive function inserted by the `W` computation rule is natural
under substitution. -/
theorem K1InfinityRuleSupport.wRecursiveFunction_substitute
    {signature : K1InfinitySignature base} {source target : Nat}
    (code : K1InfinityPolynomialCode signature source)
    (result : K1InfinityRawType signature source)
    (step : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (K1InfinityRuleSupport.wRecursiveFunction code result step).substitute sigma =
      K1InfinityRuleSupport.wRecursiveFunction
        (code.substitute sigma) (result.substitute sigma)
        (step.substitute sigma) := by
  unfold K1InfinityRuleSupport.wRecursiveFunction
  apply twoArgumentExact K1InfinityRawTerm.abstraction
  · rfl
  · exact fourArgumentExact K1InfinityRawTerm.wRec
      (code.substitute_weaken_naturality sigma)
      (result.substitute_weaken_naturality sigma)
      (step.substitute_weaken_naturality sigma)
      rfl

/-- The pointwise dependent-product map result is natural under substitution. -/
theorem K1InfinityRuleSupport.polynomialProductMapResult_substitute
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    (domain : K1InfinityRawType signature sourceScope)
    (body : K1InfinityPolynomialCode signature (sourceScope + 1))
    (source target : K1InfinityRawType signature sourceScope)
    (function layer : K1InfinityRawTerm signature sourceScope)
    (sigma : K1InfinitySubstitution signature sourceScope targetScope) :
    (K1InfinityRuleSupport.polynomialProductMapResult
      domain body source target function layer).substitute sigma =
      K1InfinityRuleSupport.polynomialProductMapResult
        (domain.substitute sigma) (body.substitute sigma.lift)
        (source.substitute sigma) (target.substitute sigma)
        (function.substitute sigma) (layer.substitute sigma) := by
  unfold K1InfinityRuleSupport.polynomialProductMapResult
  apply twoArgumentExact K1InfinityRawTerm.abstraction rfl
  exact fiveArgumentExact K1InfinityRawTerm.polynomialMap rfl
    (source.substitute_weaken_naturality sigma)
    (target.substitute_weaken_naturality sigma)
    (function.substitute_weaken_naturality sigma)
    (twoArgumentExact K1InfinityRawTerm.application
      (layer.substitute_weaken_naturality sigma) rfl)

/-- The received closed base polynomial is invariant under every P12
substitution between its transported scopes. -/
theorem K1InfinityRuleSupport.basePolynomialAt_substitute
    {signature : K1InfinitySignature base} {source targetScope : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature targetScope)
    (symbol : Fin signature.coalgebraCount)
    (sigma : K1pSubstitution base.signature source targetScope) :
    (K1InfinityRuleSupport.basePolynomialAt sourceContext symbol).substitute sigma =
      K1InfinityRuleSupport.basePolynomialAt targetContext symbol := by
  unfold K1InfinityRuleSupport.basePolynomialAt
  let closed := signature.polynomial symbol
  change (closed.rename (fun index => Fin.elim0 index)).substitute sigma =
    closed.rename (fun index => Fin.elim0 index)
  calc
    (closed.rename (fun index => Fin.elim0 index)).substitute sigma =
        closed.substitute (K1pSubstitution.precomposeRenaming
          (fun index => Fin.elim0 index) sigma) :=
      closed.substitute_afterRenaming (fun index => Fin.elim0 index) sigma
    _ = closed.substitute
          (K1pRenaming.toSubstitution
            (fun index => Fin.elim0 index : K1pRenaming 0 targetScope)) :=
      closed.substitute_congr _ _ (fun index => Fin.elim0 index)
    _ = closed.rename (fun index => Fin.elim0 index) :=
      closed.substitute_ofRenaming (fun index => Fin.elim0 index)

/-- A received closed signature polynomial is invariant under every
substitution into a new context. -/
theorem K1InfinityRuleSupport.coinductivePolynomialAt_substitute
    {signature : K1InfinitySignature base} {source targetScope : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature targetScope)
    (symbol : Fin signature.coalgebraCount)
    (sigma : K1InfinitySubstitution signature source targetScope) :
    (K1InfinityRuleSupport.coinductivePolynomialAt sourceContext symbol).substitute sigma =
      K1InfinityRuleSupport.coinductivePolynomialAt targetContext symbol := by
  unfold K1InfinityRuleSupport.coinductivePolynomialAt
    K1InfinityRuleSupport.basePolynomialAt
  rw [embedK1pInK1InfinityPolynomial_rename]
  rw [embedK1pInK1InfinityPolynomial_rename]
  let closed := embedK1pInK1InfinityPolynomial signature
    (signature.polynomial symbol)
  change (closed.rename (fun index => Fin.elim0 index)).substitute sigma =
    closed.rename (fun index => Fin.elim0 index)
  calc
    (closed.rename (fun index => Fin.elim0 index)).substitute sigma =
        closed.substitute (K1InfinitySubstitution.precomposeRenaming
          (fun index => Fin.elim0 index) sigma) :=
      closed.substitute_afterRenaming (fun index => Fin.elim0 index) sigma
    _ = closed.substitute
          (K1InfinityRenaming.toSubstitution (signature := signature)
            (fun index => Fin.elim0 index : K1InfinityRenaming 0 targetScope)) :=
      closed.substitute_congr _ _ (fun index => Fin.elim0 index)
    _ = closed.rename (fun index => Fin.elim0 index) :=
      closed.substitute_ofRenaming (fun index => Fin.elim0 index)

/-- The step type calculated from a signature polynomial commutes with
substitution of its context and carrier. -/
theorem K1InfinityRuleSupport.stepType_substitute
    {signature : K1InfinitySignature base} {source target : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature target)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (K1InfinityRuleSupport.stepType sourceContext symbol carrier).substitute sigma =
      K1InfinityRuleSupport.stepType targetContext symbol
        (carrier.substitute sigma) := by
  unfold K1InfinityRuleSupport.stepType
  rw [K1InfinityRawType.substitute]
  rw [K1InfinityPolynomialCode.action_substitute]
  rw [K1InfinityRuleSupport.coinductivePolynomialAt_substitute
    (sourceContext.append carrier)
    (targetContext.append (carrier.substitute sigma)) symbol sigma.lift]
  rw [carrier.substitute_weaken_naturality sigma]

/-- The internally generated recursive coiterator function is natural under
substitution of the received carrier and step. -/
theorem K1InfinityRuleSupport.coiterFunction_substitute
    {signature : K1InfinitySignature base} {source target : Nat}
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature source)
    (step : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (K1InfinityRuleSupport.coiterFunction symbol carrier step).substitute sigma =
      K1InfinityRuleSupport.coiterFunction symbol (carrier.substitute sigma)
        (step.substitute sigma) := by
  unfold K1InfinityRuleSupport.coiterFunction
  simp only [K1InfinityRawTerm.substitute]
  rw [carrier.substitute_weaken_naturality sigma]
  rw [step.substitute_weaken_naturality sigma]
  exact congrArg
    (fun seed => K1InfinityRawTerm.abstraction (carrier.substitute sigma)
      (.coiter symbol
        ((carrier.substitute sigma).rename (K1InfinityRenaming.weaken target))
        ((step.substitute sigma).rename (K1InfinityRenaming.weaken target)) seed))
    (K1InfinitySubstitution.lift_zero sigma)

/-- The calculated right endpoint of destructor-after-coiteration is natural
under substitution. -/
theorem K1InfinityRuleSupport.betaRight_substitute
    {signature : K1InfinitySignature base} {source target : Nat}
    (sourceContext : K1InfinityContext signature source)
    (targetContext : K1InfinityContext signature target)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature source)
    (step seed : K1InfinityRawTerm signature source)
    (sigma : K1InfinitySubstitution signature source target) :
    (K1InfinityRuleSupport.betaRight sourceContext symbol carrier step seed).substitute sigma =
      K1InfinityRuleSupport.betaRight targetContext symbol
        (carrier.substitute sigma) (step.substitute sigma)
        (seed.substitute sigma) := by
  unfold K1InfinityRuleSupport.betaRight
  simp only [K1InfinityRawTerm.substitute]
  rw [K1InfinityRuleSupport.coinductivePolynomialAt_substitute
    sourceContext targetContext symbol sigma]
  rw [K1InfinityRuleSupport.coiterFunction_substitute symbol carrier step sigma]
  rw [K1InfinityRawType.substitute]

/-- Every structurally substitutable rule calculates exactly the substituted
conclusion of its source code. -/
theorem K1InfinityRuleCode.substituteAt_conclusion
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    (structural : code.structurallySubstitutable = true)
    {targetScope : Nat}
    (target : K1InfinityContext signature targetScope)
    (sigma : K1InfinitySubstitution signature code.conclusion.scope targetScope) :
    (code.conclusion.view.substitute target sigma).judgment =
      (code.substituteAt target sigma).conclusion := by
  cases code <;> cases structural
  all_goals
    simp only [K1InfinityRuleCode.conclusion, K1InfinityJudgment.scope] at sigma
  all_goals
    dsimp [K1InfinityRuleCode.conclusion, K1InfinityJudgment.context,
      K1InfinityJudgment.scope, K1InfinityJudgment.view, K1InfinityJudgmentAt.substitute,
      K1InfinityJudgmentAt.judgment, K1InfinityRuleCode.substituteAt]
  all_goals
    try rw [K1InfinityRawType.substitute_instantiate]
    try rw [K1InfinityRawTerm.substitute_instantiate]
    try rw [K1InfinityRawType.substitute_instantiateTwo]
    try rw [K1InfinityPolynomialCode.action_substitute]
    try rw [K1InfinityRuleSupport.identityResultType_substitute]
    try rw [K1InfinityRuleSupport.wRecursiveFunction_substitute]
    try rw [K1InfinityRuleSupport.polynomialProductMapResult_substitute]
  all_goals
    repeat' first
      | rw [K1InfinityRawType.substitute]
      | rw [K1InfinityRawTerm.substitute]
      | rw [K1InfinityPolynomialCode.substitute]
      | rw [K1InfinityRelationArguments.substitute]
      | rw [K1InfinityRuleSupport.identityReflexiveType_substitute]
      | rw [K1InfinityRuleSupport.identityResultType_substitute]
      | rw [K1InfinityPolynomialCode.action_substitute]
      | rw [K1InfinityRuleSupport.wRecursiveFunction_substitute]
      | rw [K1InfinityRuleSupport.polynomialProductMapResult_substitute]
      | rw [K1InfinityRuleSupport.coinductivePolynomialAt_substitute]
      | rw [K1InfinityRuleSupport.betaRight_substitute]
  all_goals rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSuffix
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInsertedContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgmentAt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgmentAt.judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgment.scope
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgment.context
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgment.view
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgment.view_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgmentAt.rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgmentAt.substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.contextFormationCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.renameAt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.substituteAt
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.structurallySubstitutable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.contextFormationCode_conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSuffix.insert
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRenaming.weaken_naturality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRenaming.lift_zero
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.lift_zero
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.variable_zero
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.rename_weaken_naturality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.rename_weaken_naturality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.rename_weaken_naturality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.weaken_lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.substitute_weaken_naturality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.substitute_weaken_naturality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.substitute_weaken_naturality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSuffix.lookup_insert
#print axioms ConstitutiveSearch.TheoryReconstruction.transportK1InfinityDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.extendK1InfinityContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.rename_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.rename_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.rename_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.rename_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.rename_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.action_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityReflexiveType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityResultType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityMotiveContext_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.wRecursiveFunction_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.polynomialProductMapResult_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.basePolynomialAt_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.coinductivePolynomialAt_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.stepType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.coiterFunction_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.betaRight_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.renameAt_conclusion_insert
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.instantiate_after_weaken
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.substitute_instantiate_after_weaken
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.substitute_instantiate_after_weaken
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.substitute_instantiate_after_weaken
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.compose_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.substitute_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.substitute_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.instantiateTwo_after_weakenTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawTerm.substitute_instantiateTwo_after_weakenTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.substitute_instantiateTwo_after_weakenTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitution.compose_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRawType.substitute_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityReflexiveType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityResultType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.identityMotiveContext_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityPolynomialCode.action_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.wRecursiveFunction_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.polynomialProductMapResult_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.basePolynomialAt_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.coinductivePolynomialAt_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.stepType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.coiterFunction_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleSupport.betaRight_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.substituteAt_conclusion
/- AXIOM_AUDIT_END -/
