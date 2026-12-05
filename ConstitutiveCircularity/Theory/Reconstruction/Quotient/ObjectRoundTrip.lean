import ConstitutiveCircularity.Theory.Reconstruction.Quotient.CanonicalTarget

/-!
# Exact return laws for constituted `K1p` objects

Projection and formation are constructed as mutually inverse calculations on
all four exact target sorts.  The public target laws then re-execute the sole
producer and use generated-history canonicity to recover the received object.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

mutual
  /-- Projecting the exact formation of a source type returns that type. -/
  theorem project_formK1qType
      {signature : K1qObjectSignature} :
      {scope : Nat} → (type : K1qRawType signature.extension scope) →
        projectK1qTree (formK1qType type) = type
    | _, .empty => rfl
    | _, .unit => rfl
    | _, .pi domain codomain => by
        change K1qRawType.pi
          (projectK1qTree (formK1qType domain))
          (projectK1qTree (formK1qType codomain)) = .pi domain codomain
        rw [project_formK1qType domain, project_formK1qType codomain]
    | _, .sigma domain codomain => by
        change K1qRawType.sigma
          (projectK1qTree (formK1qType domain))
          (projectK1qTree (formK1qType codomain)) = .sigma domain codomain
        rw [project_formK1qType domain, project_formK1qType codomain]
    | _, .sum left right => by
        change K1qRawType.sum
          (projectK1qTree (formK1qType left))
          (projectK1qTree (formK1qType right)) = .sum left right
        rw [project_formK1qType left, project_formK1qType right]
    | _, .identity type left right => by
        change K1qRawType.identity
          (projectK1qTree (formK1qType type))
          (projectK1qTree (formK1qTerm left))
          (projectK1qTree (formK1qTerm right)) = .identity type left right
        rw [project_formK1qType type, project_formK1qTerm left,
          project_formK1qTerm right]
    | scope, .relation symbol arguments => by
        change K1qRawType.relation symbol
          (projectK1qRelationArguments scope _
            ((formK1qRelationArguments arguments).toArguments.project
              (k1qSourceAlgebra signature))) =
          .relation symbol arguments
        rw [project_formK1qRelationArguments arguments]
    | _, .w code => by
        change K1qRawType.w (projectK1qTree (formK1qPolynomial code)) = .w code
        rw [project_formK1qPolynomial code]
    | _, .quotient symbol => rfl

  /-- Projecting the exact formation of a source term returns that term. -/
  theorem project_formK1qTerm
      {signature : K1qObjectSignature} :
      {scope : Nat} → (term : K1qRawTerm signature.extension scope) →
        projectK1qTree (formK1qTerm term) = term
    | _, .variable index => rfl
    | _, .emptyElim result absurd => by
        change K1qRawTerm.emptyElim
          (projectK1qTree (formK1qType result))
          (projectK1qTree (formK1qTerm absurd)) = .emptyElim result absurd
        rw [project_formK1qType result, project_formK1qTerm absurd]
    | _, .unitIntro => rfl
    | _, .unitElim result case scrutinee => by
        change K1qRawTerm.unitElim
          (projectK1qTree (formK1qType result))
          (projectK1qTree (formK1qTerm case))
          (projectK1qTree (formK1qTerm scrutinee)) =
          .unitElim result case scrutinee
        rw [project_formK1qType result, project_formK1qTerm case,
          project_formK1qTerm scrutinee]
    | _, .abstraction domain body => by
        change K1qRawTerm.abstraction
          (projectK1qTree (formK1qType domain))
          (projectK1qTree (formK1qTerm body)) = .abstraction domain body
        rw [project_formK1qType domain, project_formK1qTerm body]
    | _, .application function argument => by
        change K1qRawTerm.application
          (projectK1qTree (formK1qTerm function))
          (projectK1qTree (formK1qTerm argument)) = .application function argument
        rw [project_formK1qTerm function, project_formK1qTerm argument]
    | _, .pair first second => by
        change K1qRawTerm.pair
          (projectK1qTree (formK1qTerm first))
          (projectK1qTree (formK1qTerm second)) = .pair first second
        rw [project_formK1qTerm first, project_formK1qTerm second]
    | _, .first pair => by
        change K1qRawTerm.first (projectK1qTree (formK1qTerm pair)) = .first pair
        rw [project_formK1qTerm pair]
    | _, .second pair => by
        change K1qRawTerm.second (projectK1qTree (formK1qTerm pair)) = .second pair
        rw [project_formK1qTerm pair]
    | _, .left right value => by
        change K1qRawTerm.left
          (projectK1qTree (formK1qType right))
          (projectK1qTree (formK1qTerm value)) = .left right value
        rw [project_formK1qType right, project_formK1qTerm value]
    | _, .right left value => by
        change K1qRawTerm.right
          (projectK1qTree (formK1qType left))
          (projectK1qTree (formK1qTerm value)) = .right left value
        rw [project_formK1qType left, project_formK1qTerm value]
    | _, .sumElim result scrutinee leftCase rightCase => by
        change K1qRawTerm.sumElim
          (projectK1qTree (formK1qType result))
          (projectK1qTree (formK1qTerm scrutinee))
          (projectK1qTree (formK1qTerm leftCase))
          (projectK1qTree (formK1qTerm rightCase)) =
          .sumElim result scrutinee leftCase rightCase
        rw [project_formK1qType result, project_formK1qTerm scrutinee,
          project_formK1qTerm leftCase, project_formK1qTerm rightCase]
    | _, .refl value => by
        change K1qRawTerm.refl (projectK1qTree (formK1qTerm value)) = .refl value
        rw [project_formK1qTerm value]
    | _, .identityElim motive reflexiveCase left right proof => by
        change K1qRawTerm.identityElim
          (projectK1qTree (formK1qType motive))
          (projectK1qTree (formK1qTerm reflexiveCase))
          (projectK1qTree (formK1qTerm left))
          (projectK1qTree (formK1qTerm right))
          (projectK1qTree (formK1qTerm proof)) =
          .identityElim motive reflexiveCase left right proof
        rw [project_formK1qType motive, project_formK1qTerm reflexiveCase,
          project_formK1qTerm left, project_formK1qTerm right,
          project_formK1qTerm proof]
    | _, .wSup code layer => by
        change K1qRawTerm.wSup
          (projectK1qTree (formK1qPolynomial code))
          (projectK1qTree (formK1qTerm layer)) = .wSup code layer
        rw [project_formK1qPolynomial code, project_formK1qTerm layer]
    | _, .polynomialMap code source target function layer => by
        change K1qRawTerm.polynomialMap
          (projectK1qTree (formK1qPolynomial code))
          (projectK1qTree (formK1qType source))
          (projectK1qTree (formK1qType target))
          (projectK1qTree (formK1qTerm function))
          (projectK1qTree (formK1qTerm layer)) =
          .polynomialMap code source target function layer
        rw [project_formK1qPolynomial code, project_formK1qType source,
          project_formK1qType target, project_formK1qTerm function,
          project_formK1qTerm layer]
    | _, .wRec code result step tree => by
        change K1qRawTerm.wRec
          (projectK1qTree (formK1qPolynomial code))
          (projectK1qTree (formK1qType result))
          (projectK1qTree (formK1qTerm step))
          (projectK1qTree (formK1qTerm tree)) = .wRec code result step tree
        rw [project_formK1qPolynomial code, project_formK1qType result,
          project_formK1qTerm step, project_formK1qTerm tree]
    | _, .quotientClass symbol source => by
        change K1qRawTerm.quotientClass symbol
          (projectK1qTree (formK1qTerm source)) = .quotientClass symbol source
        rw [project_formK1qTerm source]
    | _, .quotientLift symbol normal => by
        change K1qRawTerm.quotientLift symbol
          (projectK1qTree (formK1qTerm normal)) = .quotientLift symbol normal
        rw [project_formK1qTerm normal]
    | _, .quotientRead symbol quotient => by
        change K1qRawTerm.quotientRead symbol
          (projectK1qTree (formK1qTerm quotient)) = .quotientRead symbol quotient
        rw [project_formK1qTerm quotient]
    | _, .quotientElim symbol result map respects quotient => by
        change K1qRawTerm.quotientElim symbol
          (projectK1qTree (formK1qType result))
          (projectK1qTree (formK1qTerm map))
          (projectK1qTree (formK1qTerm respects))
          (projectK1qTree (formK1qTerm quotient)) =
            .quotientElim symbol result map respects quotient
        rw [project_formK1qType result, project_formK1qTerm map,
          project_formK1qTerm respects, project_formK1qTerm quotient]
    | _, .quotientRelated symbol left right witness => by
        change K1qRawTerm.quotientRelated symbol
          (projectK1qTree (formK1qTerm left))
          (projectK1qTree (formK1qTerm right))
          (projectK1qTree (formK1qTerm witness)) =
            .quotientRelated symbol left right witness
        rw [project_formK1qTerm left, project_formK1qTerm right,
          project_formK1qTerm witness]

  /-- Exact projection of the alternating relation-premise formation. -/
  theorem project_formK1qRelationArguments
      {signature : K1qObjectSignature} {scope : Nat} :
      {arity : Nat} →
      (arguments : K1qRelationArguments signature.extension scope arity) →
      projectK1qRelationArguments scope arity
        ((formK1qRelationArguments arguments).toArguments.project
          (k1qSourceAlgebra signature)) = arguments
    | _, .nil => rfl
    | _, .cons domain term tail => by
        change K1qRelationArguments.cons
          (projectK1qTree (formK1qType domain))
          (projectK1qTree (formK1qTerm term))
          (projectK1qRelationArguments scope _
            ((formK1qRelationArguments tail).toArguments.project
              (k1qSourceAlgebra signature))) =
          .cons domain term tail
        rw [project_formK1qType domain, project_formK1qTerm term,
          project_formK1qRelationArguments tail]

  /-- Projecting the exact formation of a polynomial code returns that code. -/
  theorem project_formK1qPolynomial
      {signature : K1qObjectSignature} :
      {scope : Nat} → (code : K1qPolynomialCode signature.extension scope) →
        projectK1qTree (formK1qPolynomial code) = code
    | _, .constant type => by
        change K1qPolynomialCode.constant
          (projectK1qTree (formK1qType type)) = .constant type
        rw [project_formK1qType type]
    | _, .recursive => rfl
    | _, .sum left right => by
        change K1qPolynomialCode.sum
          (projectK1qTree (formK1qPolynomial left))
          (projectK1qTree (formK1qPolynomial right)) = .sum left right
        rw [project_formK1qPolynomial left, project_formK1qPolynomial right]
    | _, .product domain body => by
        change K1qPolynomialCode.product
          (projectK1qTree (formK1qType domain))
          (projectK1qTree (formK1qPolynomial body)) = .product domain body
        rw [project_formK1qType domain, project_formK1qPolynomial body]
end

/-- Projecting the exact formation of a source context returns that context. -/
theorem project_formK1qContext
    {signature : K1qObjectSignature} {scope : Nat}
    (context : K1qContext signature.extension scope) :
    projectK1qTree (formK1qContext context) = context := by
  induction context with
  | empty => rfl
  | extend initial type ih =>
      change K1qContext.extend
        (projectK1qTree (formK1qContext initial))
        (projectK1qTree (formK1qType type)) = .extend initial type
      rw [ih, project_formK1qType type]

/-- Re-form a projected source object at its exact target sort. -/
abbrev k1qFormSource
    {signature : K1qObjectSignature} :
    (sort : K1qObjectSort) →
      K1qSourceCarrier signature sort → K1qObjectTree signature sort
  | .context _, context => formK1qContext context
  | .type _, type => formK1qType type
  | .term _, term => formK1qTerm term
  | .polynomial _, code => formK1qPolynomial code

/-- The structural motive used to show that calculated projection followed by
exact re-formation preserves every generated target tree. -/
abbrev K1qReformedExactly
    {signature : K1qObjectSignature}
    (sort : K1qObjectSort) (tree : K1qObjectTree signature sort) : Prop :=
  k1qFormSource sort (projectK1qTree tree) = tree

/-- Pointwise equality of a premise and of the remaining premise family gives
equality of the exact dependent argument spine without eliminating either
tree inside a dependent target. -/
theorem k1qFormationArguments_cons_congr
    {signature : K1qObjectSignature} {sort : K1qObjectSort}
    {rest : List K1qObjectSort}
    {leftHead rightHead : K1qObjectTree signature sort}
    {leftTail rightTail : K1qObjectArguments signature rest}
    (sameHead : leftHead = rightHead)
    (sameTail : leftTail = rightTail) :
    FormationArguments.cons leftHead leftTail =
      FormationArguments.cons rightHead rightTail := by
  rw [sameHead, sameTail]

/-- Equality of the exact premise family is transported through one received
former without dependent elimination of its premise trees. -/
theorem k1qFormationTree_form_congr
    {signature : K1qObjectSignature}
    (former : K1qObjectFormer signature)
    {left right : K1qObjectArguments signature former.inputs}
    (sameArguments : left = right) :
    FormationTree.form (grammar := k1qObjectGrammar signature) former left =
      FormationTree.form (grammar := k1qObjectGrammar signature) former right :=
  congrArg
    (fun arguments : K1qObjectArguments signature former.inputs =>
      FormationTree.form (grammar := k1qObjectGrammar signature)
        former arguments)
    sameArguments

/-- Alternating relation premises are regenerated in their exact order once
each received premise is known to be regenerated exactly. -/
theorem form_projectK1qRelationArguments
    {signature : K1qObjectSignature} (scope : Nat) :
    {arity : Nat} →
    (arguments : K1qObjectArguments signature
      ((K1pFormerCode.relationInputs arity).map
        (K1qObjectFormer.boundSort scope))) →
    FormationArguments.All (K1qReformedExactly (signature := signature))
      arguments →
    (formK1qRelationArguments
      (projectK1qRelationArguments scope arity
        (arguments.project (k1qSourceAlgebra signature)))).toArguments =
      arguments
  | 0, .nil, .nil => rfl
  | arity + 1, .cons domain (.cons term tail),
      .cons domainExact (.cons termExact tailExact) => by
        change formK1qType (projectK1qTree domain) = domain at domainExact
        change formK1qTerm (projectK1qTree term) = term at termExact
        change FormationArguments.cons
          (formK1qType (projectK1qTree domain))
          (FormationArguments.cons
            (formK1qTerm (projectK1qTree term))
            ((formK1qRelationArguments
              (projectK1qRelationArguments scope arity
                (tail.project (k1qSourceAlgebra signature)))).toArguments)) =
          .cons domain (.cons term tail)
        rw [domainExact, termExact,
          form_projectK1qRelationArguments scope tail tailExact]

/-- Every exact former is reconstructed from the calculated projections of
premises that are themselves reconstructed exactly. -/
theorem formSource_k1qSourceForm
    {signature : K1qObjectSignature} :
    (former : K1qObjectFormer signature) →
    (arguments : K1qObjectArguments signature former.inputs) →
    FormationArguments.All (K1qReformedExactly (signature := signature))
      arguments →
    k1qFormSource former.output
      (k1qSourceForm former
        (arguments.project (k1qSourceAlgebra signature))) =
      FormationTree.form (grammar := k1qObjectGrammar signature)
        former arguments
  | .contextEmpty, .nil, .nil => rfl
  | .contextExtend scope, .cons context (.cons type .nil),
      .cons contextExact (.cons typeExact .nil) => by
        change formK1qContext (projectK1qTree context) = context at contextExact
        change formK1qType (projectK1qTree type) = type at typeExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.contextExtend scope)
          (.cons (formK1qContext (projectK1qTree context))
            (.cons (formK1qType (projectK1qTree type)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.contextExtend scope)
            (.cons context (.cons type .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr contextExact
            (k1qFormationArguments_cons_congr typeExact rfl))
  | .syntax _ .typeEmpty (), .nil, .nil => rfl
  | .syntax _ .typeUnit (), .nil, .nil => rfl
  | .syntax scope .typePi (), .cons domain (.cons codomain .nil),
      .cons domainExact (.cons codomainExact .nil) => by
        change formK1qType (projectK1qTree domain) = domain at domainExact
        change formK1qType (projectK1qTree codomain) = codomain at codomainExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typePi ())
          (.cons (formK1qType (projectK1qTree domain))
            (.cons (formK1qType (projectK1qTree codomain)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typePi ())
            (.cons domain (.cons codomain .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr domainExact
            (k1qFormationArguments_cons_congr codomainExact rfl))
  | .syntax scope .typeSigma (), .cons domain (.cons codomain .nil),
      .cons domainExact (.cons codomainExact .nil) => by
        change formK1qType (projectK1qTree domain) = domain at domainExact
        change formK1qType (projectK1qTree codomain) = codomain at codomainExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeSigma ())
          (.cons (formK1qType (projectK1qTree domain))
            (.cons (formK1qType (projectK1qTree codomain)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeSigma ())
            (.cons domain (.cons codomain .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr domainExact
            (k1qFormationArguments_cons_congr codomainExact rfl))
  | .syntax scope .typeSum (), .cons left (.cons right .nil),
      .cons leftExact (.cons rightExact .nil) => by
        change formK1qType (projectK1qTree left) = left at leftExact
        change formK1qType (projectK1qTree right) = right at rightExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeSum ())
          (.cons (formK1qType (projectK1qTree left))
            (.cons (formK1qType (projectK1qTree right)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeSum ())
            (.cons left (.cons right .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr leftExact
            (k1qFormationArguments_cons_congr rightExact rfl))
  | .syntax scope .typeIdentity (),
      .cons type (.cons left (.cons right .nil)),
      .cons typeExact (.cons leftExact (.cons rightExact .nil)) => by
        change formK1qType (projectK1qTree type) = type at typeExact
        change formK1qTerm (projectK1qTree left) = left at leftExact
        change formK1qTerm (projectK1qTree right) = right at rightExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeIdentity ())
          (.cons (formK1qType (projectK1qTree type))
            (.cons (formK1qTerm (projectK1qTree left))
              (.cons (formK1qTerm (projectK1qTree right)) .nil))) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeIdentity ())
            (.cons type (.cons left (.cons right .nil)))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr typeExact
            (k1qFormationArguments_cons_congr leftExact
              (k1qFormationArguments_cons_congr rightExact rfl)))
  | .syntax scope (.typeRelation symbol) (), arguments, exact => by
        have argumentsExact :=
          form_projectK1qRelationArguments scope arguments exact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope (.typeRelation symbol) ())
          ((formK1qRelationArguments
            (projectK1qRelationArguments scope _
              (arguments.project
                (k1qSourceAlgebra signature)))).toArguments) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope (.typeRelation symbol) ())
            arguments
        exact k1qFormationTree_form_congr _ argumentsExact
  | .syntax scope .typeW (), .cons code .nil,
      .cons codeExact .nil => by
        change formK1qPolynomial (projectK1qTree code) = code at codeExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeW ())
          (.cons (formK1qPolynomial (projectK1qTree code)) .nil) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .typeW ()) (.cons code .nil)
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr codeExact rfl)
  | .syntax _ (.typeQuotient _) (), .nil, .nil => rfl
  | .syntax _ .termVariable _, .nil, .nil => rfl
  | .syntax scope .termEmptyElim (), .cons result (.cons absurd .nil),
      .cons resultExact (.cons absurdExact .nil) => by
        change formK1qType (projectK1qTree result) = result at resultExact
        change formK1qTerm (projectK1qTree absurd) = absurd at absurdExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termEmptyElim ())
          (.cons (formK1qType (projectK1qTree result))
            (.cons (formK1qTerm (projectK1qTree absurd)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termEmptyElim ())
            (.cons result (.cons absurd .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr resultExact
            (k1qFormationArguments_cons_congr absurdExact rfl))
  | .syntax _ .termUnit (), .nil, .nil => rfl
  | .syntax scope .termUnitElim (),
      .cons result (.cons case (.cons scrutinee .nil)),
      .cons resultExact (.cons caseExact (.cons scrutineeExact .nil)) => by
        change formK1qType (projectK1qTree result) = result at resultExact
        change formK1qTerm (projectK1qTree case) = case at caseExact
        change formK1qTerm (projectK1qTree scrutinee) = scrutinee at scrutineeExact
        change FormationTree.form (grammar := k1qObjectGrammar signature)
          (.syntax scope .termUnitElim ())
          (.cons (formK1qType (projectK1qTree result))
            (.cons (formK1qTerm (projectK1qTree case))
              (.cons (formK1qTerm (projectK1qTree scrutinee)) .nil))) =
          FormationTree.form (grammar := k1qObjectGrammar signature)
            (.syntax scope .termUnitElim ())
            (.cons result (.cons case (.cons scrutinee .nil)))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr resultExact
            (k1qFormationArguments_cons_congr caseExact
              (k1qFormationArguments_cons_congr scrutineeExact rfl)))
  | .syntax scope .termAbstraction (), .cons domain (.cons body .nil),
      .cons domainExact (.cons bodyExact .nil) => by
        change formK1qType (projectK1qTree domain) = domain at domainExact
        change formK1qTerm (projectK1qTree body) = body at bodyExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termAbstraction ())
          (.cons (formK1qType (projectK1qTree domain))
            (.cons (formK1qTerm (projectK1qTree body)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termAbstraction ())
            (.cons domain (.cons body .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr domainExact
            (k1qFormationArguments_cons_congr bodyExact rfl))
  | .syntax scope .termApplication (), .cons function (.cons argument .nil),
      .cons functionExact (.cons argumentExact .nil) => by
        change formK1qTerm (projectK1qTree function) = function at functionExact
        change formK1qTerm (projectK1qTree argument) = argument at argumentExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termApplication ())
          (.cons (formK1qTerm (projectK1qTree function))
            (.cons (formK1qTerm (projectK1qTree argument)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termApplication ())
            (.cons function (.cons argument .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr functionExact
            (k1qFormationArguments_cons_congr argumentExact rfl))
  | .syntax scope .termPair (), .cons first (.cons second .nil),
      .cons firstExact (.cons secondExact .nil) => by
        change formK1qTerm (projectK1qTree first) = first at firstExact
        change formK1qTerm (projectK1qTree second) = second at secondExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termPair ())
          (.cons (formK1qTerm (projectK1qTree first))
            (.cons (formK1qTerm (projectK1qTree second)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termPair ())
            (.cons first (.cons second .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr firstExact
            (k1qFormationArguments_cons_congr secondExact rfl))
  | .syntax scope .termFirst (), .cons pair .nil,
      .cons pairExact .nil => by
        change formK1qTerm (projectK1qTree pair) = pair at pairExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termFirst ())
          (.cons (formK1qTerm (projectK1qTree pair)) .nil) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termFirst ()) (.cons pair .nil)
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr pairExact rfl)
  | .syntax scope .termSecond (), .cons pair .nil,
      .cons pairExact .nil => by
        change formK1qTerm (projectK1qTree pair) = pair at pairExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termSecond ())
          (.cons (formK1qTerm (projectK1qTree pair)) .nil) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termSecond ()) (.cons pair .nil)
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr pairExact rfl)
  | .syntax scope .termLeft (), .cons right (.cons value .nil),
      .cons rightExact (.cons valueExact .nil) => by
        change formK1qType (projectK1qTree right) = right at rightExact
        change formK1qTerm (projectK1qTree value) = value at valueExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termLeft ())
          (.cons (formK1qType (projectK1qTree right))
            (.cons (formK1qTerm (projectK1qTree value)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termLeft ())
            (.cons right (.cons value .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr rightExact
            (k1qFormationArguments_cons_congr valueExact rfl))
  | .syntax scope .termRight (), .cons left (.cons value .nil),
      .cons leftExact (.cons valueExact .nil) => by
        change formK1qType (projectK1qTree left) = left at leftExact
        change formK1qTerm (projectK1qTree value) = value at valueExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termRight ())
          (.cons (formK1qType (projectK1qTree left))
            (.cons (formK1qTerm (projectK1qTree value)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termRight ())
            (.cons left (.cons value .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr leftExact
            (k1qFormationArguments_cons_congr valueExact rfl))
  | .syntax scope .termSumElim (),
      .cons result (.cons scrutinee (.cons leftCase (.cons rightCase .nil))),
      .cons resultExact
        (.cons scrutineeExact (.cons leftExact (.cons rightExact .nil))) => by
        change formK1qType (projectK1qTree result) = result at resultExact
        change formK1qTerm (projectK1qTree scrutinee) = scrutinee at scrutineeExact
        change formK1qTerm (projectK1qTree leftCase) = leftCase at leftExact
        change formK1qTerm (projectK1qTree rightCase) = rightCase at rightExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termSumElim ())
          (.cons (formK1qType (projectK1qTree result))
            (.cons (formK1qTerm (projectK1qTree scrutinee))
              (.cons (formK1qTerm (projectK1qTree leftCase))
                (.cons (formK1qTerm (projectK1qTree rightCase)) .nil)))) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termSumElim ())
            (.cons result
              (.cons scrutinee (.cons leftCase (.cons rightCase .nil))))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr resultExact
            (k1qFormationArguments_cons_congr scrutineeExact
              (k1qFormationArguments_cons_congr leftExact
                (k1qFormationArguments_cons_congr rightExact rfl))))
  | .syntax scope .termRefl (), .cons value .nil,
      .cons valueExact .nil => by
        change formK1qTerm (projectK1qTree value) = value at valueExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termRefl ())
          (.cons (formK1qTerm (projectK1qTree value)) .nil) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termRefl ()) (.cons value .nil)
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr valueExact rfl)
  | .syntax scope .termIdentityElim (),
      .cons motive
        (.cons reflexiveCase (.cons left (.cons right (.cons proof .nil)))),
      .cons motiveExact
        (.cons reflexiveExact
          (.cons leftExact (.cons rightExact (.cons proofExact .nil)))) => by
        change formK1qType (projectK1qTree motive) = motive at motiveExact
        change formK1qTerm (projectK1qTree reflexiveCase) = reflexiveCase at reflexiveExact
        change formK1qTerm (projectK1qTree left) = left at leftExact
        change formK1qTerm (projectK1qTree right) = right at rightExact
        change formK1qTerm (projectK1qTree proof) = proof at proofExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termIdentityElim ())
          (.cons (formK1qType (projectK1qTree motive))
            (.cons (formK1qTerm (projectK1qTree reflexiveCase))
              (.cons (formK1qTerm (projectK1qTree left))
                (.cons (formK1qTerm (projectK1qTree right))
                  (.cons (formK1qTerm (projectK1qTree proof)) .nil))))) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termIdentityElim ())
            (.cons motive
              (.cons reflexiveCase
                (.cons left (.cons right (.cons proof .nil)))))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr motiveExact
            (k1qFormationArguments_cons_congr reflexiveExact
              (k1qFormationArguments_cons_congr leftExact
                (k1qFormationArguments_cons_congr rightExact
                  (k1qFormationArguments_cons_congr proofExact rfl)))))
  | .syntax scope .termWSup (), .cons code (.cons layer .nil),
      .cons codeExact (.cons layerExact .nil) => by
        change formK1qPolynomial (projectK1qTree code) = code at codeExact
        change formK1qTerm (projectK1qTree layer) = layer at layerExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termWSup ())
          (.cons (formK1qPolynomial (projectK1qTree code))
            (.cons (formK1qTerm (projectK1qTree layer)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termWSup ())
            (.cons code (.cons layer .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr codeExact
            (k1qFormationArguments_cons_congr layerExact rfl))
  | .syntax scope .termPolynomialMap (),
      .cons code
        (.cons source (.cons target (.cons function (.cons layer .nil)))),
      .cons codeExact
        (.cons sourceExact
          (.cons targetExact (.cons functionExact (.cons layerExact .nil)))) => by
        change formK1qPolynomial (projectK1qTree code) = code at codeExact
        change formK1qType (projectK1qTree source) = source at sourceExact
        change formK1qType (projectK1qTree target) = target at targetExact
        change formK1qTerm (projectK1qTree function) = function at functionExact
        change formK1qTerm (projectK1qTree layer) = layer at layerExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termPolynomialMap ())
          (.cons (formK1qPolynomial (projectK1qTree code))
            (.cons (formK1qType (projectK1qTree source))
              (.cons (formK1qType (projectK1qTree target))
                (.cons (formK1qTerm (projectK1qTree function))
                  (.cons (formK1qTerm (projectK1qTree layer)) .nil))))) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termPolynomialMap ())
            (.cons code
              (.cons source
                (.cons target (.cons function (.cons layer .nil)))))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr codeExact
            (k1qFormationArguments_cons_congr sourceExact
              (k1qFormationArguments_cons_congr targetExact
                (k1qFormationArguments_cons_congr functionExact
                  (k1qFormationArguments_cons_congr layerExact rfl)))))
  | .syntax scope .termWRec (),
      .cons code (.cons result (.cons step (.cons tree .nil))),
      .cons codeExact
        (.cons resultExact (.cons stepExact (.cons treeExact .nil))) => by
        change formK1qPolynomial (projectK1qTree code) = code at codeExact
        change formK1qType (projectK1qTree result) = result at resultExact
        change formK1qTerm (projectK1qTree step) = step at stepExact
        change formK1qTerm (projectK1qTree tree) = tree at treeExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termWRec ())
          (.cons (formK1qPolynomial (projectK1qTree code))
            (.cons (formK1qType (projectK1qTree result))
              (.cons (formK1qTerm (projectK1qTree step))
                (.cons (formK1qTerm (projectK1qTree tree)) .nil)))) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .termWRec ())
            (.cons code (.cons result (.cons step (.cons tree .nil))))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr codeExact
            (k1qFormationArguments_cons_congr resultExact
              (k1qFormationArguments_cons_congr stepExact
                (k1qFormationArguments_cons_congr treeExact rfl))))
  | .syntax _ (.termQuotientClass _) (), .cons source .nil,
      .cons sourceExact .nil =>
        k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr sourceExact rfl)
  | .syntax _ (.termQuotientLift _) (), .cons normal .nil,
      .cons normalExact .nil =>
        k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr normalExact rfl)
  | .syntax _ (.termQuotientRead _) (), .cons quotient .nil,
      .cons quotientExact .nil =>
        k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr quotientExact rfl)
  | .syntax _ (.termQuotientElim _) (),
      .cons result (.cons map (.cons respects (.cons quotient .nil))),
      .cons resultExact
        (.cons mapExact (.cons respectsExact (.cons quotientExact .nil))) =>
        k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr resultExact
            (k1qFormationArguments_cons_congr mapExact
              (k1qFormationArguments_cons_congr respectsExact
                (k1qFormationArguments_cons_congr quotientExact rfl))))
  | .syntax _ (.termQuotientRelated _) (),
      .cons left (.cons right (.cons witness .nil)),
      .cons leftExact (.cons rightExact (.cons witnessExact .nil)) =>
        k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr leftExact
            (k1qFormationArguments_cons_congr rightExact
              (k1qFormationArguments_cons_congr witnessExact rfl)))
  | .syntax scope .polynomialConstant (), .cons type .nil,
      .cons typeExact .nil => by
        change formK1qType (projectK1qTree type) = type at typeExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .polynomialConstant ())
          (.cons (formK1qType (projectK1qTree type)) .nil) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .polynomialConstant ())
            (.cons type .nil)
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr typeExact rfl)
  | .syntax _ .polynomialRecursive (), .nil, .nil => rfl
  | .syntax scope .polynomialSum (), .cons left (.cons right .nil),
      .cons leftExact (.cons rightExact .nil) => by
        change formK1qPolynomial (projectK1qTree left) = left at leftExact
        change formK1qPolynomial (projectK1qTree right) = right at rightExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .polynomialSum ())
          (.cons (formK1qPolynomial (projectK1qTree left))
            (.cons (formK1qPolynomial (projectK1qTree right)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .polynomialSum ())
            (.cons left (.cons right .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr leftExact
            (k1qFormationArguments_cons_congr rightExact rfl))
  | .syntax scope .polynomialProduct (), .cons domain (.cons body .nil),
      .cons domainExact (.cons bodyExact .nil) => by
        change formK1qType (projectK1qTree domain) = domain at domainExact
        change formK1qPolynomial (projectK1qTree body) = body at bodyExact
        change FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .polynomialProduct ())
          (.cons (formK1qType (projectK1qTree domain))
            (.cons (formK1qPolynomial (projectK1qTree body)) .nil)) =
          FormationTree.form (grammar := k1qObjectGrammar signature) (.syntax scope .polynomialProduct ())
            (.cons domain (.cons body .nil))
        exact k1qFormationTree_form_congr _
          (k1qFormationArguments_cons_congr domainExact
            (k1qFormationArguments_cons_congr bodyExact rfl))

/-- Re-forming the calculated projection of any exact target tree returns the
received tree. -/
theorem formSource_projectK1qTree
    {signature : K1qObjectSignature} {sort : K1qObjectSort}
    (tree : K1qObjectTree signature sort) :
    k1qFormSource sort (projectK1qTree tree) = tree :=
  tree.inductionGenerated
    (Motive := K1qReformedExactly (signature := signature))
    formSource_k1qSourceForm

/-- Context-specialized target-tree return law. -/
theorem form_projectK1qTreeContext
    {signature : K1qObjectSignature} {scope : Nat}
    (tree : K1qObjectTree signature (.context scope)) :
    formK1qContext (projectK1qTree tree) = tree :=
  formSource_projectK1qTree tree

/-- Type-specialized target-tree return law. -/
theorem form_projectK1qTreeType
    {signature : K1qObjectSignature} {scope : Nat}
    (tree : K1qObjectTree signature (.type scope)) :
    formK1qType (projectK1qTree tree) = tree :=
  formSource_projectK1qTree tree

/-- Term-specialized target-tree return law. -/
theorem form_projectK1qTreeTerm
    {signature : K1qObjectSignature} {scope : Nat}
    (tree : K1qObjectTree signature (.term scope)) :
    formK1qTerm (projectK1qTree tree) = tree :=
  formSource_projectK1qTree tree

/-- Polynomial-specialized target-tree return law. -/
theorem form_projectK1qTreePolynomial
    {signature : K1qObjectSignature} {scope : Nat}
    (tree : K1qObjectTree signature (.polynomial scope)) :
    formK1qPolynomial (projectK1qTree tree) = tree :=
  formSource_projectK1qTree tree

@[simp] theorem project_constituteK1qContext
    {signature : K1qObjectSignature} {scope : Nat}
    (context : K1qContext signature.extension scope) :
    projectK1qContext (constituteK1qContext context) = context :=
  project_formK1qContext context

@[simp] theorem project_constituteK1qType
    {signature : K1qObjectSignature} {scope : Nat}
    (type : K1qRawType signature.extension scope) :
    projectK1qType (constituteK1qType type) = type :=
  project_formK1qType type

@[simp] theorem project_constituteK1qTerm
    {signature : K1qObjectSignature} {scope : Nat}
    (term : K1qRawTerm signature.extension scope) :
    projectK1qTerm (constituteK1qTerm term) = term :=
  project_formK1qTerm term

@[simp] theorem project_constituteK1qPolynomial
    {signature : K1qObjectSignature} {scope : Nat}
    (code : K1qPolynomialCode signature.extension scope) :
    projectK1qPolynomial (constituteK1qPolynomial code) = code :=
  project_formK1qPolynomial code

/-- Reconstituting a projected context re-executes the producer; equality of
the resulting receipt with the received receipt is supplied by target
extensionality and generated-history canonicity. -/
@[simp] theorem constitute_projectK1qContext
    {signature : K1qObjectSignature} {scope : Nat}
    (context : K1qConstitutedContext signature scope) :
    constituteK1qContext (projectK1qContext context) = context := by
  apply K1qConstitutedObject.ext
  exact form_projectK1qTreeContext context.formation

/-- Reconstituting a projected type re-executes the canonical producer. -/
@[simp] theorem constitute_projectK1qType
    {signature : K1qObjectSignature} {scope : Nat}
    (type : K1qConstitutedType signature scope) :
    constituteK1qType (projectK1qType type) = type := by
  apply K1qConstitutedObject.ext
  exact form_projectK1qTreeType type.formation

/-- Reconstituting a projected term re-executes the canonical producer. -/
@[simp] theorem constitute_projectK1qTerm
    {signature : K1qObjectSignature} {scope : Nat}
    (term : K1qConstitutedTerm signature scope) :
    constituteK1qTerm (projectK1qTerm term) = term := by
  apply K1qConstitutedObject.ext
  exact form_projectK1qTreeTerm term.formation

/-- Reconstituting a projected polynomial re-executes the canonical producer. -/
@[simp] theorem constitute_projectK1qPolynomial
    {signature : K1qObjectSignature} {scope : Nat}
    (code : K1qConstitutedPolynomial signature scope) :
    constituteK1qPolynomial (projectK1qPolynomial code) = code := by
  apply K1qConstitutedObject.ext
  exact form_projectK1qTreePolynomial code.formation

theorem constituteK1qContext_injective
    {signature : K1qObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1qContext : K1qContext signature.extension scope →
        K1qConstitutedContext signature scope) := by
  intro left right same
  have projected := congrArg projectK1qContext same
  simpa only [project_constituteK1qContext] using projected

theorem constituteK1qType_injective
    {signature : K1qObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1qType : K1qRawType signature.extension scope →
        K1qConstitutedType signature scope) := by
  intro left right same
  have projected := congrArg projectK1qType same
  simpa only [project_constituteK1qType] using projected

theorem constituteK1qTerm_injective
    {signature : K1qObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1qTerm : K1qRawTerm signature.extension scope →
        K1qConstitutedTerm signature scope) := by
  intro left right same
  have projected := congrArg projectK1qTerm same
  simpa only [project_constituteK1qTerm] using projected

theorem constituteK1qPolynomial_injective
    {signature : K1qObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1qPolynomial : K1qPolynomialCode signature.extension scope →
        K1qConstitutedPolynomial signature scope) := by
  intro left right same
  have projected := congrArg projectK1qPolynomial same
  simpa only [project_constituteK1qPolynomial] using projected

/-- Read only the numerical atom of a variable root.  Other roots map to zero;
the function is used solely as a separating observation for two explicitly
variable-rooted exact formations. -/
def k1qRootVariableIndex
    {signature : K1qObjectSignature} {sort : K1qObjectSort}
    (tree : K1qObjectTree signature sort) : Nat :=
  match tree with
  | .form former _ =>
      match former with
      | .syntax _ .termVariable index => index.val
      | .contextEmpty | .contextExtend _
      | .syntax _ .typeEmpty _ | .syntax _ .typeUnit _
      | .syntax _ .typePi _ | .syntax _ .typeSigma _
      | .syntax _ .typeSum _ | .syntax _ .typeIdentity _
      | .syntax _ (.typeRelation _) _ | .syntax _ .typeW _
      | .syntax _ (.typeQuotient _) _
      | .syntax _ .termEmptyElim _ | .syntax _ .termUnit _
      | .syntax _ .termUnitElim _
      | .syntax _ .termAbstraction _ | .syntax _ .termApplication _
      | .syntax _ .termPair _ | .syntax _ .termFirst _
      | .syntax _ .termSecond _ | .syntax _ .termLeft _
      | .syntax _ .termRight _ | .syntax _ .termSumElim _
      | .syntax _ .termRefl _ | .syntax _ .termIdentityElim _
      | .syntax _ .termWSup _ | .syntax _ .termPolynomialMap _
      | .syntax _ .termWRec _ | .syntax _ (.termQuotientClass _) _
      | .syntax _ (.termQuotientLift _) _
      | .syntax _ (.termQuotientRead _) _
      | .syntax _ (.termQuotientElim _) _
      | .syntax _ (.termQuotientRelated _) _
      | .syntax _ .polynomialConstant _
      | .syntax _ .polynomialRecursive _ | .syntax _ .polynomialSum _
      | .syntax _ .polynomialProduct _ => 0

/-- Distinct received variable indices remain distinct after constitution. -/
theorem k1qConstitutedVariable_ne_of_val_ne
    {signature : K1qObjectSignature} {scope : Nat}
    {left right : Fin scope}
    (different : left.val ≠ right.val) :
    constituteK1qTerm (K1qRawTerm.variable (signature := signature.extension) left) ≠
      constituteK1qTerm (K1qRawTerm.variable (signature := signature.extension) right) := by
  intro same
  have indexSame := congrArg
    (fun target : K1qConstitutedTerm signature scope =>
      k1qRootVariableIndex target.formation)
    same
  exact different indexSame

/-- Canonical variable zero in scope two, with its bound witnessed directly. -/
def k1qVariableZeroInTwo : Fin 2 :=
  ⟨0, Nat.zero_lt_succ 1⟩

/-- Canonical variable one in scope two, with its bound witnessed directly. -/
def k1qVariableOneInTwo : Fin 2 :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

/-- The exact target retains the distinct variable atoms at indices zero and
one in scope two. -/
theorem k1qConstitutedVariable_zero_ne_one
    {signature : K1qObjectSignature} :
    constituteK1qTerm
        (K1qRawTerm.variable (signature := signature.extension) k1qVariableZeroInTwo) ≠
      constituteK1qTerm
        (K1qRawTerm.variable (signature := signature.extension) k1qVariableOneInTwo) :=
  k1qConstitutedVariable_ne_of_val_ne Nat.zero_ne_one

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qFormSource
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qReformedExactly
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qFormationArguments_cons_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qFormationTree_form_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formSource_k1qSourceForm
#print axioms ConstitutiveSearch.TheoryReconstruction.formSource_projectK1qTree
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1qTreeContext
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1qTreeType
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1qTreeTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1qTreePolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qContext_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qType_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qTerm_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1qPolynomial_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qRootVariableIndex
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedVariable_ne_of_val_ne
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qVariableZeroInTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qVariableOneInTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConstitutedVariable_zero_ne_one
/- AXIOM_AUDIT_END -/
