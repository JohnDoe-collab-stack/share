import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.RuleAdapter

/-!
# Exact object and rule readback

The two implementations are connected by total structural maps.  These laws
show that neither direction forgets an index, a binder, an argument, or a rule
constructor.  The equalities are intensional; no quotient or alpha-equivalence
is inserted between the independently compiled branch and `K1Infinity`.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

open ConstitutiveSearch TheoryReconstruction

mutual
  theorem readback_adapt_type {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → (value : ReferenceCoinductiveType signature scope) →
      readbackType (adaptType value) = value
    | _, .empty => rfl
    | _, .unit => rfl
    | _, .pi domain codomain => by
        change ReferenceCoinductiveType.pi (readbackType (adaptType domain))
          (readbackType (adaptType codomain)) = .pi domain codomain
        rw [readback_adapt_type domain, readback_adapt_type codomain]
    | _, .sigma domain codomain => by
        change ReferenceCoinductiveType.sigma (readbackType (adaptType domain))
          (readbackType (adaptType codomain)) = .sigma domain codomain
        rw [readback_adapt_type domain, readback_adapt_type codomain]
    | _, .sum left right => by
        change ReferenceCoinductiveType.sum (readbackType (adaptType left))
          (readbackType (adaptType right)) = .sum left right
        rw [readback_adapt_type left, readback_adapt_type right]
    | _, .identity type left right => by
        change ReferenceCoinductiveType.identity (readbackType (adaptType type))
          (readbackTerm (adaptTerm left)) (readbackTerm (adaptTerm right)) =
          .identity type left right
        rw [readback_adapt_type type, readback_adapt_term left,
          readback_adapt_term right]
    | _, .relation symbol arguments => by
        change ReferenceCoinductiveType.relation symbol
          (readbackRelationArguments (adaptRelationArguments arguments)) =
          .relation symbol arguments
        rw [readback_adapt_relationArguments arguments]
    | _, .w code => by
        change ReferenceCoinductiveType.w (readbackPolynomial (adaptPolynomial code)) =
          .w code
        rw [readback_adapt_polynomial code]
    | _, .nu symbol => rfl

  theorem readback_adapt_term {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → (value : ReferenceCoinductiveTerm signature scope) →
      readbackTerm (adaptTerm value) = value
    | _, .variable _ => rfl
    | _, .emptyElim result absurd => by
        change ReferenceCoinductiveTerm.emptyElim (readbackType (adaptType result))
          (readbackTerm (adaptTerm absurd)) = .emptyElim result absurd
        rw [readback_adapt_type result, readback_adapt_term absurd]
    | _, .unitIntro => rfl
    | _, .unitElim result case scrutinee => by
        change ReferenceCoinductiveTerm.unitElim
          (readbackType (adaptType result)) (readbackTerm (adaptTerm case))
          (readbackTerm (adaptTerm scrutinee)) =
          .unitElim result case scrutinee
        rw [readback_adapt_type result, readback_adapt_term case,
          readback_adapt_term scrutinee]
    | _, .abstraction domain body => by
        change ReferenceCoinductiveTerm.abstraction (readbackType (adaptType domain))
          (readbackTerm (adaptTerm body)) = .abstraction domain body
        rw [readback_adapt_type domain, readback_adapt_term body]
    | _, .application function argument => by
        change ReferenceCoinductiveTerm.application (readbackTerm (adaptTerm function))
          (readbackTerm (adaptTerm argument)) = .application function argument
        rw [readback_adapt_term function, readback_adapt_term argument]
    | _, .pair first second => by
        change ReferenceCoinductiveTerm.pair (readbackTerm (adaptTerm first))
          (readbackTerm (adaptTerm second)) = .pair first second
        rw [readback_adapt_term first, readback_adapt_term second]
    | _, .first pair => by
        change ReferenceCoinductiveTerm.first (readbackTerm (adaptTerm pair)) = .first pair
        rw [readback_adapt_term pair]
    | _, .second pair => by
        change ReferenceCoinductiveTerm.second (readbackTerm (adaptTerm pair)) = .second pair
        rw [readback_adapt_term pair]
    | _, .left right value => by
        change ReferenceCoinductiveTerm.left (readbackType (adaptType right))
          (readbackTerm (adaptTerm value)) = .left right value
        rw [readback_adapt_type right, readback_adapt_term value]
    | _, .right left value => by
        change ReferenceCoinductiveTerm.right (readbackType (adaptType left))
          (readbackTerm (adaptTerm value)) = .right left value
        rw [readback_adapt_type left, readback_adapt_term value]
    | _, .sumElim result scrutinee leftCase rightCase => by
        change ReferenceCoinductiveTerm.sumElim (readbackType (adaptType result))
          (readbackTerm (adaptTerm scrutinee))
          (readbackTerm (adaptTerm leftCase))
          (readbackTerm (adaptTerm rightCase)) =
          .sumElim result scrutinee leftCase rightCase
        rw [readback_adapt_type result, readback_adapt_term scrutinee,
          readback_adapt_term leftCase, readback_adapt_term rightCase]
    | _, .refl value => by
        change ReferenceCoinductiveTerm.refl (readbackTerm (adaptTerm value)) = .refl value
        rw [readback_adapt_term value]
    | _, .identityElim motive reflexiveCase left right proof => by
        change ReferenceCoinductiveTerm.identityElim (readbackType (adaptType motive))
          (readbackTerm (adaptTerm reflexiveCase))
          (readbackTerm (adaptTerm left)) (readbackTerm (adaptTerm right))
          (readbackTerm (adaptTerm proof)) =
          .identityElim motive reflexiveCase left right proof
        rw [readback_adapt_type motive, readback_adapt_term reflexiveCase,
          readback_adapt_term left, readback_adapt_term right,
          readback_adapt_term proof]
    | _, .wSup code layer => by
        change ReferenceCoinductiveTerm.wSup (readbackPolynomial (adaptPolynomial code))
          (readbackTerm (adaptTerm layer)) = .wSup code layer
        rw [readback_adapt_polynomial code, readback_adapt_term layer]
    | _, .polynomialMap code source target function layer => by
        change ReferenceCoinductiveTerm.polynomialMap
          (readbackPolynomial (adaptPolynomial code))
          (readbackType (adaptType source)) (readbackType (adaptType target))
          (readbackTerm (adaptTerm function))
          (readbackTerm (adaptTerm layer)) =
          .polynomialMap code source target function layer
        rw [readback_adapt_polynomial code, readback_adapt_type source,
          readback_adapt_type target, readback_adapt_term function,
          readback_adapt_term layer]
    | _, .wRec code result step tree => by
        change ReferenceCoinductiveTerm.wRec (readbackPolynomial (adaptPolynomial code))
          (readbackType (adaptType result)) (readbackTerm (adaptTerm step))
          (readbackTerm (adaptTerm tree)) = .wRec code result step tree
        rw [readback_adapt_polynomial code, readback_adapt_type result,
          readback_adapt_term step, readback_adapt_term tree]
    | _, .out symbol value => by
        change ReferenceCoinductiveTerm.out symbol
          (readbackTerm (adaptTerm value)) = .out symbol value
        rw [readback_adapt_term value]
    | _, .coiter symbol carrier step seed => by
        change ReferenceCoinductiveTerm.coiter symbol
          (readbackType (adaptType carrier)) (readbackTerm (adaptTerm step))
          (readbackTerm (adaptTerm seed)) = .coiter symbol carrier step seed
        rw [readback_adapt_type carrier, readback_adapt_term step,
          readback_adapt_term seed]

  theorem readback_adapt_relationArguments
      {signature : ReferenceCoinductiveSignature} {scope : Nat} :
      {arity : Nat} →
      (value : ReferenceCoinductiveRelationArguments signature scope arity) →
      readbackRelationArguments (adaptRelationArguments value) = value
    | _, .nil => rfl
    | _, .cons domain term tail => by
        change ReferenceCoinductiveRelationArguments.cons
          (readbackType (adaptType domain)) (readbackTerm (adaptTerm term))
          (readbackRelationArguments (adaptRelationArguments tail)) =
          .cons domain term tail
        rw [readback_adapt_type domain, readback_adapt_term term,
          readback_adapt_relationArguments tail]

  theorem readback_adapt_polynomial {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → (value : ReferenceCoinductivePolynomial signature scope) →
      readbackPolynomial (adaptPolynomial value) = value
    | _, .constant type => by
        change ReferenceCoinductivePolynomial.constant (readbackType (adaptType type)) =
          .constant type
        rw [readback_adapt_type type]
    | _, .recursive => rfl
    | _, .sum left right => by
        change ReferenceCoinductivePolynomial.sum (readbackPolynomial (adaptPolynomial left))
          (readbackPolynomial (adaptPolynomial right)) = .sum left right
        rw [readback_adapt_polynomial left, readback_adapt_polynomial right]
    | _, .product domain body => by
        change ReferenceCoinductivePolynomial.product (readbackType (adaptType domain))
          (readbackPolynomial (adaptPolynomial body)) = .product domain body
        rw [readback_adapt_type domain, readback_adapt_polynomial body]
end

mutual
  theorem adapt_readback_type {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → (value : K1InfinityRawType (adaptSignature signature) scope) →
      adaptType (readbackType value) = value
    | _, .empty => rfl
    | _, .unit => rfl
    | _, .pi domain codomain => by
        change K1InfinityRawType.pi (adaptType (readbackType domain))
          (adaptType (readbackType codomain)) = .pi domain codomain
        rw [adapt_readback_type domain, adapt_readback_type codomain]
    | _, .sigma domain codomain => by
        change K1InfinityRawType.sigma (adaptType (readbackType domain))
          (adaptType (readbackType codomain)) = .sigma domain codomain
        rw [adapt_readback_type domain, adapt_readback_type codomain]
    | _, .sum left right => by
        change K1InfinityRawType.sum (adaptType (readbackType left))
          (adaptType (readbackType right)) = .sum left right
        rw [adapt_readback_type left, adapt_readback_type right]
    | _, .identity type left right => by
        change K1InfinityRawType.identity (adaptType (readbackType type))
          (adaptTerm (readbackTerm left)) (adaptTerm (readbackTerm right)) =
          .identity type left right
        rw [adapt_readback_type type, adapt_readback_term left,
          adapt_readback_term right]
    | _, .relation symbol arguments => by
        change K1InfinityRawType.relation symbol
          (adaptRelationArguments (readbackRelationArguments arguments)) =
          .relation symbol arguments
        rw [adapt_readback_relationArguments arguments]
    | _, .w code => by
        change K1InfinityRawType.w (adaptPolynomial (readbackPolynomial code)) = .w code
        rw [adapt_readback_polynomial code]
    | _, .nu symbol => rfl

  theorem adapt_readback_term {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} → (value : K1InfinityRawTerm (adaptSignature signature) scope) →
      adaptTerm (readbackTerm value) = value
    | _, .variable _ => rfl
    | _, .emptyElim result absurd => by
        change K1InfinityRawTerm.emptyElim (adaptType (readbackType result))
          (adaptTerm (readbackTerm absurd)) = .emptyElim result absurd
        rw [adapt_readback_type result, adapt_readback_term absurd]
    | _, .unitIntro => rfl
    | _, .unitElim result case scrutinee => by
        change K1InfinityRawTerm.unitElim (adaptType (readbackType result))
          (adaptTerm (readbackTerm case))
          (adaptTerm (readbackTerm scrutinee)) =
          .unitElim result case scrutinee
        rw [adapt_readback_type result, adapt_readback_term case,
          adapt_readback_term scrutinee]
    | _, .abstraction domain body => by
        change K1InfinityRawTerm.abstraction (adaptType (readbackType domain))
          (adaptTerm (readbackTerm body)) = .abstraction domain body
        rw [adapt_readback_type domain, adapt_readback_term body]
    | _, .application function argument => by
        change K1InfinityRawTerm.application (adaptTerm (readbackTerm function))
          (adaptTerm (readbackTerm argument)) = .application function argument
        rw [adapt_readback_term function, adapt_readback_term argument]
    | _, .pair first second => by
        change K1InfinityRawTerm.pair (adaptTerm (readbackTerm first))
          (adaptTerm (readbackTerm second)) = .pair first second
        rw [adapt_readback_term first, adapt_readback_term second]
    | _, .first pair => by
        change K1InfinityRawTerm.first (adaptTerm (readbackTerm pair)) = .first pair
        rw [adapt_readback_term pair]
    | _, .second pair => by
        change K1InfinityRawTerm.second (adaptTerm (readbackTerm pair)) = .second pair
        rw [adapt_readback_term pair]
    | _, .left right value => by
        change K1InfinityRawTerm.left (adaptType (readbackType right))
          (adaptTerm (readbackTerm value)) = .left right value
        rw [adapt_readback_type right, adapt_readback_term value]
    | _, .right left value => by
        change K1InfinityRawTerm.right (adaptType (readbackType left))
          (adaptTerm (readbackTerm value)) = .right left value
        rw [adapt_readback_type left, adapt_readback_term value]
    | _, .sumElim result scrutinee leftCase rightCase => by
        change K1InfinityRawTerm.sumElim (adaptType (readbackType result))
          (adaptTerm (readbackTerm scrutinee))
          (adaptTerm (readbackTerm leftCase))
          (adaptTerm (readbackTerm rightCase)) =
          .sumElim result scrutinee leftCase rightCase
        rw [adapt_readback_type result, adapt_readback_term scrutinee,
          adapt_readback_term leftCase, adapt_readback_term rightCase]
    | _, .refl value => by
        change K1InfinityRawTerm.refl (adaptTerm (readbackTerm value)) = .refl value
        rw [adapt_readback_term value]
    | _, .identityElim motive reflexiveCase left right proof => by
        change K1InfinityRawTerm.identityElim (adaptType (readbackType motive))
          (adaptTerm (readbackTerm reflexiveCase))
          (adaptTerm (readbackTerm left)) (adaptTerm (readbackTerm right))
          (adaptTerm (readbackTerm proof)) =
          .identityElim motive reflexiveCase left right proof
        rw [adapt_readback_type motive, adapt_readback_term reflexiveCase,
          adapt_readback_term left, adapt_readback_term right,
          adapt_readback_term proof]
    | _, .wSup code layer => by
        change K1InfinityRawTerm.wSup (adaptPolynomial (readbackPolynomial code))
          (adaptTerm (readbackTerm layer)) = .wSup code layer
        rw [adapt_readback_polynomial code, adapt_readback_term layer]
    | _, .polynomialMap code source target function layer => by
        change K1InfinityRawTerm.polynomialMap
          (adaptPolynomial (readbackPolynomial code))
          (adaptType (readbackType source)) (adaptType (readbackType target))
          (adaptTerm (readbackTerm function)) (adaptTerm (readbackTerm layer)) =
          .polynomialMap code source target function layer
        rw [adapt_readback_polynomial code, adapt_readback_type source,
          adapt_readback_type target, adapt_readback_term function,
          adapt_readback_term layer]
    | _, .wRec code result step tree => by
        change K1InfinityRawTerm.wRec (adaptPolynomial (readbackPolynomial code))
          (adaptType (readbackType result)) (adaptTerm (readbackTerm step))
          (adaptTerm (readbackTerm tree)) = .wRec code result step tree
        rw [adapt_readback_polynomial code, adapt_readback_type result,
          adapt_readback_term step, adapt_readback_term tree]
    | _, .out symbol value => by
        change K1InfinityRawTerm.out symbol (adaptTerm (readbackTerm value)) =
          .out symbol value
        rw [adapt_readback_term value]
    | _, .coiter symbol carrier step seed => by
        change K1InfinityRawTerm.coiter symbol
          (adaptType (readbackType carrier)) (adaptTerm (readbackTerm step))
          (adaptTerm (readbackTerm seed)) = .coiter symbol carrier step seed
        rw [adapt_readback_type carrier, adapt_readback_term step,
          adapt_readback_term seed]

  theorem adapt_readback_relationArguments
      {signature : ReferenceCoinductiveSignature} {scope : Nat} :
      {arity : Nat} →
      (value : K1InfinityRelationArguments (adaptSignature signature) scope arity) →
      adaptRelationArguments (readbackRelationArguments value) = value
    | _, .nil => rfl
    | _, .cons domain term tail => by
        change K1InfinityRelationArguments.cons (adaptType (readbackType domain))
          (adaptTerm (readbackTerm term))
          (adaptRelationArguments (readbackRelationArguments tail)) =
          .cons domain term tail
        rw [adapt_readback_type domain, adapt_readback_term term,
          adapt_readback_relationArguments tail]

  theorem adapt_readback_polynomial {signature : ReferenceCoinductiveSignature} :
      {scope : Nat} →
      (value : K1InfinityPolynomialCode (adaptSignature signature) scope) →
      adaptPolynomial (readbackPolynomial value) = value
    | _, .constant type => by
        change K1InfinityPolynomialCode.constant (adaptType (readbackType type)) =
          .constant type
        rw [adapt_readback_type type]
    | _, .recursive => rfl
    | _, .sum left right => by
        change K1InfinityPolynomialCode.sum (adaptPolynomial (readbackPolynomial left))
          (adaptPolynomial (readbackPolynomial right)) = .sum left right
        rw [adapt_readback_polynomial left, adapt_readback_polynomial right]
    | _, .product domain body => by
        change K1InfinityPolynomialCode.product (adaptType (readbackType domain))
          (adaptPolynomial (readbackPolynomial body)) = .product domain body
        rw [adapt_readback_type domain, adapt_readback_polynomial body]
end

@[simp] theorem readback_adapt_context
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope) :
    readbackContext (adaptContext context) = context := by
  induction context with
  | empty => rfl
  | extend prior latest inductionHypothesis =>
      change ReferenceCoinductiveContext.extend
        (readbackContext (adaptContext prior))
        (readbackType (adaptType latest)) = .extend prior latest
      rw [inductionHypothesis, readback_adapt_type latest]

@[simp] theorem adapt_readback_context
    {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : K1InfinityContext (adaptSignature signature) scope) :
    adaptContext (readbackContext context) = context := by
  induction context with
  | empty => rfl
  | extend prior latest inductionHypothesis =>
      change K1InfinityContext.extend (adaptContext (readbackContext prior))
        (adaptType (readbackType latest)) = .extend prior latest
      rw [inductionHypothesis, adapt_readback_type latest]

@[simp] theorem readback_adapt_judgment
    {signature : ReferenceCoinductiveSignature}
    (judgment : ReferenceCoinductiveJudgment signature) :
    readbackJudgment (adaptJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change ReferenceCoinductiveJudgment.wellFormedContext
        (readbackContext (adaptContext context)) = .wellFormedContext context
      rw [readback_adapt_context context]
  | wellFormedType context type =>
      change ReferenceCoinductiveJudgment.wellFormedType
        (readbackContext (adaptContext context))
        (readbackType (adaptType type)) = .wellFormedType context type
      rw [readback_adapt_context context, readback_adapt_type type]
  | wellFormedPolynomial context code =>
      change ReferenceCoinductiveJudgment.wellFormedPolynomial
        (readbackContext (adaptContext context))
        (readbackPolynomial (adaptPolynomial code)) =
        .wellFormedPolynomial context code
      rw [readback_adapt_context context, readback_adapt_polynomial code]
  | hasType context term type =>
      change ReferenceCoinductiveJudgment.hasType (readbackContext (adaptContext context))
        (readbackTerm (adaptTerm term)) (readbackType (adaptType type)) =
        .hasType context term type
      rw [readback_adapt_context context, readback_adapt_term term,
        readback_adapt_type type]
  | equalType context left right =>
      change ReferenceCoinductiveJudgment.equalType
        (readbackContext (adaptContext context))
        (readbackType (adaptType left)) (readbackType (adaptType right)) =
        .equalType context left right
      rw [readback_adapt_context context, readback_adapt_type left,
        readback_adapt_type right]
  | equalTerm context left right type =>
      change ReferenceCoinductiveJudgment.equalTerm
        (readbackContext (adaptContext context))
        (readbackTerm (adaptTerm left)) (readbackTerm (adaptTerm right))
        (readbackType (adaptType type)) = .equalTerm context left right type
      rw [readback_adapt_context context, readback_adapt_term left,
        readback_adapt_term right, readback_adapt_type type]

@[simp] theorem adapt_readback_judgment
    {signature : ReferenceCoinductiveSignature}
    (judgment : K1InfinityJudgment (adaptSignature signature)) :
    adaptJudgment (readbackJudgment judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      change K1InfinityJudgment.wellFormedContext
        (adaptContext (readbackContext context)) = .wellFormedContext context
      rw [adapt_readback_context context]
  | wellFormedType context type =>
      change K1InfinityJudgment.wellFormedType (adaptContext (readbackContext context))
        (adaptType (readbackType type)) = .wellFormedType context type
      rw [adapt_readback_context context, adapt_readback_type type]
  | wellFormedPolynomial context code =>
      change K1InfinityJudgment.wellFormedPolynomial
        (adaptContext (readbackContext context))
        (adaptPolynomial (readbackPolynomial code)) =
        .wellFormedPolynomial context code
      rw [adapt_readback_context context, adapt_readback_polynomial code]
  | hasType context term type =>
      change K1InfinityJudgment.hasType (adaptContext (readbackContext context))
        (adaptTerm (readbackTerm term)) (adaptType (readbackType type)) =
        .hasType context term type
      rw [adapt_readback_context context, adapt_readback_term term,
        adapt_readback_type type]
  | equalType context left right =>
      change K1InfinityJudgment.equalType (adaptContext (readbackContext context))
        (adaptType (readbackType left)) (adaptType (readbackType right)) =
        .equalType context left right
      rw [adapt_readback_context context, adapt_readback_type left,
        adapt_readback_type right]
  | equalTerm context left right type =>
      change K1InfinityJudgment.equalTerm (adaptContext (readbackContext context))
        (adaptTerm (readbackTerm left)) (adaptTerm (readbackTerm right))
        (adaptType (readbackType type)) = .equalTerm context left right type
      rw [adapt_readback_context context, adapt_readback_term left,
        adapt_readback_term right, adapt_readback_type type]

@[simp] theorem readback_adapt_ruleCode
    {signature : ReferenceCoinductiveSignature} :
    (code : ReferenceCoinductiveRuleCode signature) →
      readbackRuleCode (adaptRuleCode code) = code
  | .contextEmpty => rfl
  | .contextExtend c a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      all_goals rfl
  | .typeEmpty c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      all_goals rfl
  | .typeUnit c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      all_goals rfl
  | .typePi c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      all_goals rfl
  | .typeSigma c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      all_goals rfl
  | .typeSum c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      all_goals rfl
  | .typeIdentity c a x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .typeRelation c symbol arguments => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      exact congrArg (ReferenceCoinductiveRuleCode.typeRelation c symbol)
        (readback_adapt_relationArguments arguments)
  | .polynomialConstant c a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      all_goals rfl
  | .polynomialRecursive c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      all_goals rfl
  | .polynomialSum c p q => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      rw [readback_adapt_polynomial q]
      all_goals rfl
  | .polynomialProduct c a p => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_polynomial p]
      all_goals rfl
  | .typeW c p => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      all_goals rfl
  | .variable c index => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      all_goals rfl
  | .emptyElim c a x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_term x]
      all_goals rfl
  | .unitIntro c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      all_goals rfl
  | .unitElim c a x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_type a,
        readback_adapt_term x, readback_adapt_term y]
      all_goals rfl
  | .abstraction c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      all_goals rfl
  | .application c a b f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .sigmaPair c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .sigmaFirst c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      all_goals rfl
  | .sigmaSecond c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      all_goals rfl
  | .sumLeft c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      all_goals rfl
  | .sumRight c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      all_goals rfl
  | .sumElim c a b r x l h => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_type r]
      rw [readback_adapt_term x]
      rw [readback_adapt_term l]
      rw [readback_adapt_term h]
      all_goals rfl
  | .refl c a x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_term x]
      all_goals rfl
  | .identityElim c a x y p m r => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      rw [readback_adapt_term p]
      rw [readback_adapt_type m]
      rw [readback_adapt_term r]
      all_goals rfl
  | .wSup c p x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      rw [readback_adapt_term x]
      all_goals rfl
  | .polynomialMap c p a b f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .wRec c p a f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      rw [readback_adapt_type a]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .typeReflexivity c a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      all_goals rfl
  | .typeSymmetry c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      all_goals rfl
  | .typeTransitivity c a b d => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_type d]
      all_goals rfl
  | .termReflexivity c x a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_term x]
      rw [readback_adapt_type a]
      all_goals rfl
  | .termSymmetry c x y a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      rw [readback_adapt_type a]
      all_goals rfl
  | .termTransitivity c x y z a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      rw [readback_adapt_term z]
      rw [readback_adapt_type a]
      all_goals rfl
  | .conversion c x a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_term x]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      all_goals rfl
  | .typeSigmaCongruence c a b d => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_type d]
      all_goals rfl
  | .sigmaPairCongruence c a b x y z => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      rw [readback_adapt_term z]
      all_goals rfl
  | .typePiCongruence c a b d => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_type d]
      all_goals rfl
  | .piAbstractionCongruence c a x y b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      rw [readback_adapt_type b]
      all_goals rfl
  | .piApplicationCongruence c f g x a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_term f]
      rw [readback_adapt_term g]
      rw [readback_adapt_term x]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      all_goals rfl
  | .sumLeftCongruence c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .sumRightCongruence c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .nondependentApplicationArgumentCongruence c a b f x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .betaUnit c a x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_type a,
        readback_adapt_term x]
      all_goals rfl
  | .betaPi c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .betaPiTypedEndpoints c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .betaSigmaFirst c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .betaSigmaSecond c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_term x]
      rw [readback_adapt_term y]
      all_goals rfl
  | .betaSumLeft c a b r l h x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_type r]
      rw [readback_adapt_term l]
      rw [readback_adapt_term h]
      rw [readback_adapt_term x]
      all_goals rfl
  | .betaSumRight c a b r l h x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type b]
      rw [readback_adapt_type r]
      rw [readback_adapt_term l]
      rw [readback_adapt_term h]
      rw [readback_adapt_term x]
      all_goals rfl
  | .betaIdentity c a x m r => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_term x]
      rw [readback_adapt_type m]
      rw [readback_adapt_term r]
      all_goals rfl
  | .betaW c p a f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      rw [readback_adapt_type a]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .betaPolynomialMapConstant c a s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type a]
      rw [readback_adapt_type s]
      rw [readback_adapt_type t]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .betaPolynomialMapRecursive c s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_type s]
      rw [readback_adapt_type t]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .betaPolynomialMapSumLeft c p q s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      rw [readback_adapt_polynomial q]
      rw [readback_adapt_type s]
      rw [readback_adapt_type t]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .betaPolynomialMapSumRight c p q s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
      rw [readback_adapt_polynomial p]
      rw [readback_adapt_polynomial q]
      rw [readback_adapt_type s]
      rw [readback_adapt_type t]
      rw [readback_adapt_term f]
      rw [readback_adapt_term x]
      all_goals rfl
  | .betaPolynomialMapProduct c a p s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_type a,
        readback_adapt_polynomial p, readback_adapt_type s,
        readback_adapt_type t, readback_adapt_term f,
        readback_adapt_term x]
      all_goals rfl
  | .typeNu c symbol => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c]
  | .out c symbol value => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_term value]
  | .coiter c symbol carrier step seed => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_type carrier,
        readback_adapt_term step, readback_adapt_term seed]
  | .betaOutCoiter c symbol carrier step seed => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_type carrier,
        readback_adapt_term step, readback_adapt_term seed]
  | .outCongruence c symbol left right => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_term left,
        readback_adapt_term right]
  | .coiterStepCongruence c symbol carrier left right seed => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_type carrier,
        readback_adapt_term left, readback_adapt_term right,
        readback_adapt_term seed]
  | .coiterSeedCongruence c symbol carrier step left right => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [readback_adapt_context c, readback_adapt_type carrier,
        readback_adapt_term step, readback_adapt_term left,
        readback_adapt_term right]

@[simp] theorem adapt_readback_ruleCode
    {signature : ReferenceCoinductiveSignature} :
    (code : K1InfinityRuleCode (adaptSignature signature)) →
      adaptRuleCode (readbackRuleCode code) = code
  | .contextEmpty => rfl
  | .contextExtend c a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      all_goals rfl
  | .typeEmpty c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      all_goals rfl
  | .typeUnit c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      all_goals rfl
  | .typePi c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      all_goals rfl
  | .typeSigma c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      all_goals rfl
  | .typeSum c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      all_goals rfl
  | .typeIdentity c a x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .typeRelation c symbol arguments => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      exact congrArg (K1InfinityRuleCode.typeRelation c symbol)
        (adapt_readback_relationArguments arguments)
  | .polynomialConstant c a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      all_goals rfl
  | .polynomialRecursive c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      all_goals rfl
  | .polynomialSum c p q => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      rw [adapt_readback_polynomial q]
      all_goals rfl
  | .polynomialProduct c a p => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_polynomial p]
      all_goals rfl
  | .typeW c p => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      all_goals rfl
  | .variable c index => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      all_goals rfl
  | .emptyElim c a x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_term x]
      all_goals rfl
  | .unitIntro c => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      all_goals rfl
  | .unitElim c a x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_type a,
        adapt_readback_term x, adapt_readback_term y]
      all_goals rfl
  | .abstraction c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      all_goals rfl
  | .application c a b f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .sigmaPair c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .sigmaFirst c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      all_goals rfl
  | .sigmaSecond c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      all_goals rfl
  | .sumLeft c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      all_goals rfl
  | .sumRight c a b x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      all_goals rfl
  | .sumElim c a b r x l h => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_type r]
      rw [adapt_readback_term x]
      rw [adapt_readback_term l]
      rw [adapt_readback_term h]
      all_goals rfl
  | .refl c a x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_term x]
      all_goals rfl
  | .identityElim c a x y p m r => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      rw [adapt_readback_term p]
      rw [adapt_readback_type m]
      rw [adapt_readback_term r]
      all_goals rfl
  | .wSup c p x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      rw [adapt_readback_term x]
      all_goals rfl
  | .polynomialMap c p a b f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .wRec c p a f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      rw [adapt_readback_type a]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .typeReflexivity c a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      all_goals rfl
  | .typeSymmetry c a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      all_goals rfl
  | .typeTransitivity c a b d => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_type d]
      all_goals rfl
  | .termReflexivity c x a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_term x]
      rw [adapt_readback_type a]
      all_goals rfl
  | .termSymmetry c x y a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      rw [adapt_readback_type a]
      all_goals rfl
  | .termTransitivity c x y z a => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      rw [adapt_readback_term z]
      rw [adapt_readback_type a]
      all_goals rfl
  | .conversion c x a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_term x]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      all_goals rfl
  | .typeSigmaCongruence c a b d => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_type d]
      all_goals rfl
  | .sigmaPairCongruence c a b x y z => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      rw [adapt_readback_term z]
      all_goals rfl
  | .typePiCongruence c a b d => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_type d]
      all_goals rfl
  | .piAbstractionCongruence c a x y b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      rw [adapt_readback_type b]
      all_goals rfl
  | .piApplicationCongruence c f g x a b => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_term f]
      rw [adapt_readback_term g]
      rw [adapt_readback_term x]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      all_goals rfl
  | .sumLeftCongruence c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .sumRightCongruence c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .nondependentApplicationArgumentCongruence c a b f x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .betaUnit c a x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_type a,
        adapt_readback_term x]
      all_goals rfl
  | .betaPi c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .betaPiTypedEndpoints c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .betaSigmaFirst c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .betaSigmaSecond c a b x y => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_term x]
      rw [adapt_readback_term y]
      all_goals rfl
  | .betaSumLeft c a b r l h x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_type r]
      rw [adapt_readback_term l]
      rw [adapt_readback_term h]
      rw [adapt_readback_term x]
      all_goals rfl
  | .betaSumRight c a b r l h x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type b]
      rw [adapt_readback_type r]
      rw [adapt_readback_term l]
      rw [adapt_readback_term h]
      rw [adapt_readback_term x]
      all_goals rfl
  | .betaIdentity c a x m r => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_term x]
      rw [adapt_readback_type m]
      rw [adapt_readback_term r]
      all_goals rfl
  | .betaW c p a f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      rw [adapt_readback_type a]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .betaPolynomialMapConstant c a s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type a]
      rw [adapt_readback_type s]
      rw [adapt_readback_type t]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .betaPolynomialMapRecursive c s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_type s]
      rw [adapt_readback_type t]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .betaPolynomialMapSumLeft c p q s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      rw [adapt_readback_polynomial q]
      rw [adapt_readback_type s]
      rw [adapt_readback_type t]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .betaPolynomialMapSumRight c p q s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
      rw [adapt_readback_polynomial p]
      rw [adapt_readback_polynomial q]
      rw [adapt_readback_type s]
      rw [adapt_readback_type t]
      rw [adapt_readback_term f]
      rw [adapt_readback_term x]
      all_goals rfl
  | .betaPolynomialMapProduct c a p s t f x => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_type a,
        adapt_readback_polynomial p, adapt_readback_type s,
        adapt_readback_type t, adapt_readback_term f,
        adapt_readback_term x]
      all_goals rfl
  | .typeNu c symbol => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c]
  | .out c symbol value => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_term value]
  | .coiter c symbol carrier step seed => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_type carrier,
        adapt_readback_term step, adapt_readback_term seed]
  | .betaOutCoiter c symbol carrier step seed => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_type carrier,
        adapt_readback_term step, adapt_readback_term seed]
  | .outCongruence c symbol left right => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_term left,
        adapt_readback_term right]
  | .coiterStepCongruence c symbol carrier left right seed => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_type carrier,
        adapt_readback_term left, adapt_readback_term right,
        adapt_readback_term seed]
  | .coiterSeedCongruence c symbol carrier step left right => by
      dsimp only [readbackRuleCode, adaptRuleCode]
      rw [adapt_readback_context c, adapt_readback_type carrier,
        adapt_readback_term step, adapt_readback_term left,
        adapt_readback_term right]

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readback_adapt_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readback_adapt_term
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readback_adapt_context
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readback_adapt_judgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.readback_adapt_ruleCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_readback_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_readback_term
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_readback_context
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_readback_judgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.adapt_readback_ruleCode
/- AXIOM_AUDIT_END -/
