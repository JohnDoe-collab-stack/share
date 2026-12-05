import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.CanonicalTarget

/-!
# Exact return laws for constituted `K1Infinity` objects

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
  theorem project_formK1InfinityType
      {signature : K1InfinityObjectSignature} :
      {scope : Nat} → (type : K1InfinityRawType signature.extension scope) →
        projectK1InfinityTree (formK1InfinityType type) = type
    | _, .empty => rfl
    | _, .unit => rfl
    | _, .pi domain codomain => by
        change K1InfinityRawType.pi
          (projectK1InfinityTree (formK1InfinityType domain))
          (projectK1InfinityTree (formK1InfinityType codomain)) = .pi domain codomain
        rw [project_formK1InfinityType domain, project_formK1InfinityType codomain]
    | _, .sigma domain codomain => by
        change K1InfinityRawType.sigma
          (projectK1InfinityTree (formK1InfinityType domain))
          (projectK1InfinityTree (formK1InfinityType codomain)) = .sigma domain codomain
        rw [project_formK1InfinityType domain, project_formK1InfinityType codomain]
    | _, .sum left right => by
        change K1InfinityRawType.sum
          (projectK1InfinityTree (formK1InfinityType left))
          (projectK1InfinityTree (formK1InfinityType right)) = .sum left right
        rw [project_formK1InfinityType left, project_formK1InfinityType right]
    | _, .identity type left right => by
        change K1InfinityRawType.identity
          (projectK1InfinityTree (formK1InfinityType type))
          (projectK1InfinityTree (formK1InfinityTerm left))
          (projectK1InfinityTree (formK1InfinityTerm right)) = .identity type left right
        rw [project_formK1InfinityType type, project_formK1InfinityTerm left,
          project_formK1InfinityTerm right]
    | scope, .relation symbol arguments => by
        change K1InfinityRawType.relation symbol
          (projectK1InfinityRelationArguments scope _
            ((formK1InfinityRelationArguments arguments).toArguments.project
              (k1InfinitySourceAlgebra signature))) =
          .relation symbol arguments
        rw [project_formK1InfinityRelationArguments arguments]
    | _, .w code => by
        change K1InfinityRawType.w (projectK1InfinityTree (formK1InfinityPolynomial code)) = .w code
        rw [project_formK1InfinityPolynomial code]
    | _, .nu _ => rfl

  /-- Projecting the exact formation of a source term returns that term. -/
  theorem project_formK1InfinityTerm
      {signature : K1InfinityObjectSignature} :
      {scope : Nat} → (term : K1InfinityRawTerm signature.extension scope) →
        projectK1InfinityTree (formK1InfinityTerm term) = term
    | _, .variable index => rfl
    | _, .emptyElim result absurd => by
        change K1InfinityRawTerm.emptyElim
          (projectK1InfinityTree (formK1InfinityType result))
          (projectK1InfinityTree (formK1InfinityTerm absurd)) = .emptyElim result absurd
        rw [project_formK1InfinityType result, project_formK1InfinityTerm absurd]
    | _, .unitIntro => rfl
    | _, .unitElim result case scrutinee => by
        change K1InfinityRawTerm.unitElim
          (projectK1InfinityTree (formK1InfinityType result))
          (projectK1InfinityTree (formK1InfinityTerm case))
          (projectK1InfinityTree (formK1InfinityTerm scrutinee)) =
          .unitElim result case scrutinee
        rw [project_formK1InfinityType result, project_formK1InfinityTerm case,
          project_formK1InfinityTerm scrutinee]
    | _, .abstraction domain body => by
        change K1InfinityRawTerm.abstraction
          (projectK1InfinityTree (formK1InfinityType domain))
          (projectK1InfinityTree (formK1InfinityTerm body)) = .abstraction domain body
        rw [project_formK1InfinityType domain, project_formK1InfinityTerm body]
    | _, .application function argument => by
        change K1InfinityRawTerm.application
          (projectK1InfinityTree (formK1InfinityTerm function))
          (projectK1InfinityTree (formK1InfinityTerm argument)) = .application function argument
        rw [project_formK1InfinityTerm function, project_formK1InfinityTerm argument]
    | _, .pair first second => by
        change K1InfinityRawTerm.pair
          (projectK1InfinityTree (formK1InfinityTerm first))
          (projectK1InfinityTree (formK1InfinityTerm second)) = .pair first second
        rw [project_formK1InfinityTerm first, project_formK1InfinityTerm second]
    | _, .first pair => by
        change K1InfinityRawTerm.first (projectK1InfinityTree (formK1InfinityTerm pair)) = .first pair
        rw [project_formK1InfinityTerm pair]
    | _, .second pair => by
        change K1InfinityRawTerm.second (projectK1InfinityTree (formK1InfinityTerm pair)) = .second pair
        rw [project_formK1InfinityTerm pair]
    | _, .left right value => by
        change K1InfinityRawTerm.left
          (projectK1InfinityTree (formK1InfinityType right))
          (projectK1InfinityTree (formK1InfinityTerm value)) = .left right value
        rw [project_formK1InfinityType right, project_formK1InfinityTerm value]
    | _, .right left value => by
        change K1InfinityRawTerm.right
          (projectK1InfinityTree (formK1InfinityType left))
          (projectK1InfinityTree (formK1InfinityTerm value)) = .right left value
        rw [project_formK1InfinityType left, project_formK1InfinityTerm value]
    | _, .sumElim result scrutinee leftCase rightCase => by
        change K1InfinityRawTerm.sumElim
          (projectK1InfinityTree (formK1InfinityType result))
          (projectK1InfinityTree (formK1InfinityTerm scrutinee))
          (projectK1InfinityTree (formK1InfinityTerm leftCase))
          (projectK1InfinityTree (formK1InfinityTerm rightCase)) =
          .sumElim result scrutinee leftCase rightCase
        rw [project_formK1InfinityType result, project_formK1InfinityTerm scrutinee,
          project_formK1InfinityTerm leftCase, project_formK1InfinityTerm rightCase]
    | _, .refl value => by
        change K1InfinityRawTerm.refl (projectK1InfinityTree (formK1InfinityTerm value)) = .refl value
        rw [project_formK1InfinityTerm value]
    | _, .identityElim motive reflexiveCase left right proof => by
        change K1InfinityRawTerm.identityElim
          (projectK1InfinityTree (formK1InfinityType motive))
          (projectK1InfinityTree (formK1InfinityTerm reflexiveCase))
          (projectK1InfinityTree (formK1InfinityTerm left))
          (projectK1InfinityTree (formK1InfinityTerm right))
          (projectK1InfinityTree (formK1InfinityTerm proof)) =
          .identityElim motive reflexiveCase left right proof
        rw [project_formK1InfinityType motive, project_formK1InfinityTerm reflexiveCase,
          project_formK1InfinityTerm left, project_formK1InfinityTerm right,
          project_formK1InfinityTerm proof]
    | _, .wSup code layer => by
        change K1InfinityRawTerm.wSup
          (projectK1InfinityTree (formK1InfinityPolynomial code))
          (projectK1InfinityTree (formK1InfinityTerm layer)) = .wSup code layer
        rw [project_formK1InfinityPolynomial code, project_formK1InfinityTerm layer]
    | _, .polynomialMap code source target function layer => by
        change K1InfinityRawTerm.polynomialMap
          (projectK1InfinityTree (formK1InfinityPolynomial code))
          (projectK1InfinityTree (formK1InfinityType source))
          (projectK1InfinityTree (formK1InfinityType target))
          (projectK1InfinityTree (formK1InfinityTerm function))
          (projectK1InfinityTree (formK1InfinityTerm layer)) =
          .polynomialMap code source target function layer
        rw [project_formK1InfinityPolynomial code, project_formK1InfinityType source,
          project_formK1InfinityType target, project_formK1InfinityTerm function,
          project_formK1InfinityTerm layer]
    | _, .wRec code result step tree => by
        change K1InfinityRawTerm.wRec
          (projectK1InfinityTree (formK1InfinityPolynomial code))
          (projectK1InfinityTree (formK1InfinityType result))
          (projectK1InfinityTree (formK1InfinityTerm step))
          (projectK1InfinityTree (formK1InfinityTerm tree)) = .wRec code result step tree
        rw [project_formK1InfinityPolynomial code, project_formK1InfinityType result,
          project_formK1InfinityTerm step, project_formK1InfinityTerm tree]
    | _, .out symbol value => by
        change K1InfinityRawTerm.out symbol
          (projectK1InfinityTree (formK1InfinityTerm value)) = .out symbol value
        rw [project_formK1InfinityTerm value]
    | _, .coiter symbol carrier step seed => by
        change K1InfinityRawTerm.coiter symbol
          (projectK1InfinityTree (formK1InfinityType carrier))
          (projectK1InfinityTree (formK1InfinityTerm step))
          (projectK1InfinityTree (formK1InfinityTerm seed)) =
          .coiter symbol carrier step seed
        rw [project_formK1InfinityType carrier, project_formK1InfinityTerm step,
          project_formK1InfinityTerm seed]

  /-- Exact projection of the alternating relation-premise formation. -/
  theorem project_formK1InfinityRelationArguments
      {signature : K1InfinityObjectSignature} {scope : Nat} :
      {arity : Nat} →
      (arguments : K1InfinityRelationArguments signature.extension scope arity) →
      projectK1InfinityRelationArguments scope arity
        ((formK1InfinityRelationArguments arguments).toArguments.project
          (k1InfinitySourceAlgebra signature)) = arguments
    | _, .nil => rfl
    | _, .cons domain term tail => by
        change K1InfinityRelationArguments.cons
          (projectK1InfinityTree (formK1InfinityType domain))
          (projectK1InfinityTree (formK1InfinityTerm term))
          (projectK1InfinityRelationArguments scope _
            ((formK1InfinityRelationArguments tail).toArguments.project
              (k1InfinitySourceAlgebra signature))) =
          .cons domain term tail
        rw [project_formK1InfinityType domain, project_formK1InfinityTerm term,
          project_formK1InfinityRelationArguments tail]

  /-- Projecting the exact formation of a polynomial code returns that code. -/
  theorem project_formK1InfinityPolynomial
      {signature : K1InfinityObjectSignature} :
      {scope : Nat} → (code : K1InfinityPolynomialCode signature.extension scope) →
        projectK1InfinityTree (formK1InfinityPolynomial code) = code
    | _, .constant type => by
        change K1InfinityPolynomialCode.constant
          (projectK1InfinityTree (formK1InfinityType type)) = .constant type
        rw [project_formK1InfinityType type]
    | _, .recursive => rfl
    | _, .sum left right => by
        change K1InfinityPolynomialCode.sum
          (projectK1InfinityTree (formK1InfinityPolynomial left))
          (projectK1InfinityTree (formK1InfinityPolynomial right)) = .sum left right
        rw [project_formK1InfinityPolynomial left, project_formK1InfinityPolynomial right]
    | _, .product domain body => by
        change K1InfinityPolynomialCode.product
          (projectK1InfinityTree (formK1InfinityType domain))
          (projectK1InfinityTree (formK1InfinityPolynomial body)) = .product domain body
        rw [project_formK1InfinityType domain, project_formK1InfinityPolynomial body]
end

/-- Projecting the exact formation of a source context returns that context. -/
theorem project_formK1InfinityContext
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (context : K1InfinityContext signature.extension scope) :
    projectK1InfinityTree (formK1InfinityContext context) = context := by
  induction context with
  | empty => rfl
  | extend initial type ih =>
      change K1InfinityContext.extend
        (projectK1InfinityTree (formK1InfinityContext initial))
        (projectK1InfinityTree (formK1InfinityType type)) = .extend initial type
      rw [ih, project_formK1InfinityType type]

/-- Re-form a projected source object at its exact target sort. -/
abbrev formK1InfinitySource
    {signature : K1InfinityObjectSignature} :
    (sort : K1InfinityObjectSort) →
      K1InfinitySourceCarrier signature sort → K1InfinityObjectTree signature sort
  | .context _, context => formK1InfinityContext context
  | .type _, type => formK1InfinityType type
  | .term _, term => formK1InfinityTerm term
  | .polynomial _, code => formK1InfinityPolynomial code

/-- The structural motive used to show that calculated projection followed by
exact re-formation preserves every generated target tree. -/
abbrev K1InfinityReformedExactly
    {signature : K1InfinityObjectSignature}
    (sort : K1InfinityObjectSort) (tree : K1InfinityObjectTree signature sort) : Prop :=
  formK1InfinitySource sort (projectK1InfinityTree tree) = tree

/-- Pointwise equality of a premise and of the remaining premise family gives
equality of the exact dependent argument spine without eliminating either
tree inside a dependent target. -/
theorem k1InfinityFormationArguments_cons_congr
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    {rest : List K1InfinityObjectSort}
    {leftHead rightHead : K1InfinityObjectTree signature sort}
    {leftTail rightTail : K1InfinityObjectArguments signature rest}
    (sameHead : leftHead = rightHead)
    (sameTail : leftTail = rightTail) :
    FormationArguments.cons leftHead leftTail =
      FormationArguments.cons rightHead rightTail := by
  rw [sameHead, sameTail]

/-- Equality of the exact premise family is transported through one received
former without dependent elimination of its premise trees. -/
theorem k1InfinityFormationTree_form_congr
    {signature : K1InfinityObjectSignature}
    (former : K1InfinityObjectFormer signature)
    {left right : K1InfinityObjectArguments signature former.inputs}
    (sameArguments : left = right) :
    FormationTree.form (grammar := k1InfinityObjectGrammar signature) former left =
      FormationTree.form (grammar := k1InfinityObjectGrammar signature) former right :=
  congrArg
    (fun arguments : K1InfinityObjectArguments signature former.inputs =>
      FormationTree.form (grammar := k1InfinityObjectGrammar signature)
        former arguments)
    sameArguments

/-- Alternating relation premises are regenerated in their exact order once
each received premise is known to be regenerated exactly. -/
theorem form_projectK1InfinityRelationArguments
    {signature : K1InfinityObjectSignature} (scope : Nat) :
    {arity : Nat} →
    (arguments : K1InfinityObjectArguments signature
      ((K1pFormerCode.relationInputs arity).map
        (K1InfinityObjectFormer.boundSort scope))) →
    FormationArguments.All (K1InfinityReformedExactly (signature := signature))
      arguments →
    (formK1InfinityRelationArguments
      (projectK1InfinityRelationArguments scope arity
        (arguments.project (k1InfinitySourceAlgebra signature)))).toArguments =
      arguments
  | 0, .nil, .nil => rfl
  | arity + 1, .cons domain (.cons term tail),
      .cons domainExact (.cons termExact tailExact) => by
        change formK1InfinityType (projectK1InfinityTree domain) = domain at domainExact
        change formK1InfinityTerm (projectK1InfinityTree term) = term at termExact
        change FormationArguments.cons
          (formK1InfinityType (projectK1InfinityTree domain))
          (FormationArguments.cons
            (formK1InfinityTerm (projectK1InfinityTree term))
            ((formK1InfinityRelationArguments
              (projectK1InfinityRelationArguments scope arity
                (tail.project (k1InfinitySourceAlgebra signature)))).toArguments)) =
          .cons domain (.cons term tail)
        rw [domainExact, termExact,
          form_projectK1InfinityRelationArguments scope tail tailExact]

/-- Every exact former is reconstructed from the calculated projections of
premises that are themselves reconstructed exactly. -/
theorem formK1InfinitySource_k1InfinitySourceForm
    {signature : K1InfinityObjectSignature} :
    (former : K1InfinityObjectFormer signature) →
    (arguments : K1InfinityObjectArguments signature former.inputs) →
    FormationArguments.All (K1InfinityReformedExactly (signature := signature))
      arguments →
    formK1InfinitySource former.output
      (k1InfinitySourceForm former
        (arguments.project (k1InfinitySourceAlgebra signature))) =
      FormationTree.form (grammar := k1InfinityObjectGrammar signature)
        former arguments
  | .contextEmpty, .nil, .nil => rfl
  | .contextExtend scope, .cons context (.cons type .nil),
      .cons contextExact (.cons typeExact .nil) => by
        change formK1InfinityContext (projectK1InfinityTree context) = context at contextExact
        change formK1InfinityType (projectK1InfinityTree type) = type at typeExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.contextExtend scope)
          (.cons (formK1InfinityContext (projectK1InfinityTree context))
            (.cons (formK1InfinityType (projectK1InfinityTree type)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.contextExtend scope)
            (.cons context (.cons type .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr contextExact
            (k1InfinityFormationArguments_cons_congr typeExact rfl))
  | .syntax _ .typeEmpty (), .nil, .nil => rfl
  | .syntax _ .typeUnit (), .nil, .nil => rfl
  | .syntax scope .typePi (), .cons domain (.cons codomain .nil),
      .cons domainExact (.cons codomainExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree domain) = domain at domainExact
        change formK1InfinityType (projectK1InfinityTree codomain) = codomain at codomainExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typePi ())
          (.cons (formK1InfinityType (projectK1InfinityTree domain))
            (.cons (formK1InfinityType (projectK1InfinityTree codomain)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typePi ())
            (.cons domain (.cons codomain .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr domainExact
            (k1InfinityFormationArguments_cons_congr codomainExact rfl))
  | .syntax scope .typeSigma (), .cons domain (.cons codomain .nil),
      .cons domainExact (.cons codomainExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree domain) = domain at domainExact
        change formK1InfinityType (projectK1InfinityTree codomain) = codomain at codomainExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeSigma ())
          (.cons (formK1InfinityType (projectK1InfinityTree domain))
            (.cons (formK1InfinityType (projectK1InfinityTree codomain)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeSigma ())
            (.cons domain (.cons codomain .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr domainExact
            (k1InfinityFormationArguments_cons_congr codomainExact rfl))
  | .syntax scope .typeSum (), .cons left (.cons right .nil),
      .cons leftExact (.cons rightExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree left) = left at leftExact
        change formK1InfinityType (projectK1InfinityTree right) = right at rightExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeSum ())
          (.cons (formK1InfinityType (projectK1InfinityTree left))
            (.cons (formK1InfinityType (projectK1InfinityTree right)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeSum ())
            (.cons left (.cons right .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr leftExact
            (k1InfinityFormationArguments_cons_congr rightExact rfl))
  | .syntax scope .typeIdentity (),
      .cons type (.cons left (.cons right .nil)),
      .cons typeExact (.cons leftExact (.cons rightExact .nil)) => by
        change formK1InfinityType (projectK1InfinityTree type) = type at typeExact
        change formK1InfinityTerm (projectK1InfinityTree left) = left at leftExact
        change formK1InfinityTerm (projectK1InfinityTree right) = right at rightExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeIdentity ())
          (.cons (formK1InfinityType (projectK1InfinityTree type))
            (.cons (formK1InfinityTerm (projectK1InfinityTree left))
              (.cons (formK1InfinityTerm (projectK1InfinityTree right)) .nil))) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeIdentity ())
            (.cons type (.cons left (.cons right .nil)))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr typeExact
            (k1InfinityFormationArguments_cons_congr leftExact
              (k1InfinityFormationArguments_cons_congr rightExact rfl)))
  | .syntax scope (.typeRelation symbol) (), arguments, exact => by
        have argumentsExact :=
          form_projectK1InfinityRelationArguments scope arguments exact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope (.typeRelation symbol) ())
          ((formK1InfinityRelationArguments
            (projectK1InfinityRelationArguments scope _
              (arguments.project
                (k1InfinitySourceAlgebra signature)))).toArguments) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope (.typeRelation symbol) ())
            arguments
        exact k1InfinityFormationTree_form_congr _ argumentsExact
  | .syntax scope .typeW (), .cons code .nil,
      .cons codeExact .nil => by
        change formK1InfinityPolynomial (projectK1InfinityTree code) = code at codeExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeW ())
          (.cons (formK1InfinityPolynomial (projectK1InfinityTree code)) .nil) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .typeW ()) (.cons code .nil)
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr codeExact rfl)
  | .syntax _ (.typeNu _) (), .nil, .nil => rfl
  | .syntax _ .termVariable _, .nil, .nil => rfl
  | .syntax scope .termEmptyElim (), .cons result (.cons absurd .nil),
      .cons resultExact (.cons absurdExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree result) = result at resultExact
        change formK1InfinityTerm (projectK1InfinityTree absurd) = absurd at absurdExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termEmptyElim ())
          (.cons (formK1InfinityType (projectK1InfinityTree result))
            (.cons (formK1InfinityTerm (projectK1InfinityTree absurd)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termEmptyElim ())
            (.cons result (.cons absurd .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr resultExact
            (k1InfinityFormationArguments_cons_congr absurdExact rfl))
  | .syntax _ .termUnit (), .nil, .nil => rfl
  | .syntax scope .termUnitElim (),
      .cons result (.cons case (.cons scrutinee .nil)),
      .cons resultExact (.cons caseExact (.cons scrutineeExact .nil)) => by
        change formK1InfinityType (projectK1InfinityTree result) = result at resultExact
        change formK1InfinityTerm (projectK1InfinityTree case) = case at caseExact
        change formK1InfinityTerm (projectK1InfinityTree scrutinee) = scrutinee at scrutineeExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature)
            (.syntax scope .termUnitElim ())
            (.cons (formK1InfinityType (projectK1InfinityTree result))
              (.cons (formK1InfinityTerm (projectK1InfinityTree case))
                (.cons (formK1InfinityTerm (projectK1InfinityTree scrutinee)) .nil))) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature)
            (.syntax scope .termUnitElim ())
            (.cons result (.cons case (.cons scrutinee .nil)))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr resultExact
            (k1InfinityFormationArguments_cons_congr caseExact
              (k1InfinityFormationArguments_cons_congr scrutineeExact rfl)))
  | .syntax scope .termAbstraction (), .cons domain (.cons body .nil),
      .cons domainExact (.cons bodyExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree domain) = domain at domainExact
        change formK1InfinityTerm (projectK1InfinityTree body) = body at bodyExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termAbstraction ())
          (.cons (formK1InfinityType (projectK1InfinityTree domain))
            (.cons (formK1InfinityTerm (projectK1InfinityTree body)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termAbstraction ())
            (.cons domain (.cons body .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr domainExact
            (k1InfinityFormationArguments_cons_congr bodyExact rfl))
  | .syntax scope .termApplication (), .cons function (.cons argument .nil),
      .cons functionExact (.cons argumentExact .nil) => by
        change formK1InfinityTerm (projectK1InfinityTree function) = function at functionExact
        change formK1InfinityTerm (projectK1InfinityTree argument) = argument at argumentExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termApplication ())
          (.cons (formK1InfinityTerm (projectK1InfinityTree function))
            (.cons (formK1InfinityTerm (projectK1InfinityTree argument)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termApplication ())
            (.cons function (.cons argument .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr functionExact
            (k1InfinityFormationArguments_cons_congr argumentExact rfl))
  | .syntax scope .termPair (), .cons first (.cons second .nil),
      .cons firstExact (.cons secondExact .nil) => by
        change formK1InfinityTerm (projectK1InfinityTree first) = first at firstExact
        change formK1InfinityTerm (projectK1InfinityTree second) = second at secondExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termPair ())
          (.cons (formK1InfinityTerm (projectK1InfinityTree first))
            (.cons (formK1InfinityTerm (projectK1InfinityTree second)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termPair ())
            (.cons first (.cons second .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr firstExact
            (k1InfinityFormationArguments_cons_congr secondExact rfl))
  | .syntax scope .termFirst (), .cons pair .nil,
      .cons pairExact .nil => by
        change formK1InfinityTerm (projectK1InfinityTree pair) = pair at pairExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termFirst ())
          (.cons (formK1InfinityTerm (projectK1InfinityTree pair)) .nil) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termFirst ()) (.cons pair .nil)
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr pairExact rfl)
  | .syntax scope .termSecond (), .cons pair .nil,
      .cons pairExact .nil => by
        change formK1InfinityTerm (projectK1InfinityTree pair) = pair at pairExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termSecond ())
          (.cons (formK1InfinityTerm (projectK1InfinityTree pair)) .nil) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termSecond ()) (.cons pair .nil)
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr pairExact rfl)
  | .syntax scope .termLeft (), .cons right (.cons value .nil),
      .cons rightExact (.cons valueExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree right) = right at rightExact
        change formK1InfinityTerm (projectK1InfinityTree value) = value at valueExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termLeft ())
          (.cons (formK1InfinityType (projectK1InfinityTree right))
            (.cons (formK1InfinityTerm (projectK1InfinityTree value)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termLeft ())
            (.cons right (.cons value .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr rightExact
            (k1InfinityFormationArguments_cons_congr valueExact rfl))
  | .syntax scope .termRight (), .cons left (.cons value .nil),
      .cons leftExact (.cons valueExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree left) = left at leftExact
        change formK1InfinityTerm (projectK1InfinityTree value) = value at valueExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termRight ())
          (.cons (formK1InfinityType (projectK1InfinityTree left))
            (.cons (formK1InfinityTerm (projectK1InfinityTree value)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termRight ())
            (.cons left (.cons value .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr leftExact
            (k1InfinityFormationArguments_cons_congr valueExact rfl))
  | .syntax scope .termSumElim (),
      .cons result (.cons scrutinee (.cons leftCase (.cons rightCase .nil))),
      .cons resultExact
        (.cons scrutineeExact (.cons leftExact (.cons rightExact .nil))) => by
        change formK1InfinityType (projectK1InfinityTree result) = result at resultExact
        change formK1InfinityTerm (projectK1InfinityTree scrutinee) = scrutinee at scrutineeExact
        change formK1InfinityTerm (projectK1InfinityTree leftCase) = leftCase at leftExact
        change formK1InfinityTerm (projectK1InfinityTree rightCase) = rightCase at rightExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termSumElim ())
          (.cons (formK1InfinityType (projectK1InfinityTree result))
            (.cons (formK1InfinityTerm (projectK1InfinityTree scrutinee))
              (.cons (formK1InfinityTerm (projectK1InfinityTree leftCase))
                (.cons (formK1InfinityTerm (projectK1InfinityTree rightCase)) .nil)))) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termSumElim ())
            (.cons result
              (.cons scrutinee (.cons leftCase (.cons rightCase .nil))))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr resultExact
            (k1InfinityFormationArguments_cons_congr scrutineeExact
              (k1InfinityFormationArguments_cons_congr leftExact
                (k1InfinityFormationArguments_cons_congr rightExact rfl))))
  | .syntax scope .termRefl (), .cons value .nil,
      .cons valueExact .nil => by
        change formK1InfinityTerm (projectK1InfinityTree value) = value at valueExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termRefl ())
          (.cons (formK1InfinityTerm (projectK1InfinityTree value)) .nil) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termRefl ()) (.cons value .nil)
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr valueExact rfl)
  | .syntax scope .termIdentityElim (),
      .cons motive
        (.cons reflexiveCase (.cons left (.cons right (.cons proof .nil)))),
      .cons motiveExact
        (.cons reflexiveExact
          (.cons leftExact (.cons rightExact (.cons proofExact .nil)))) => by
        change formK1InfinityType (projectK1InfinityTree motive) = motive at motiveExact
        change formK1InfinityTerm (projectK1InfinityTree reflexiveCase) = reflexiveCase at reflexiveExact
        change formK1InfinityTerm (projectK1InfinityTree left) = left at leftExact
        change formK1InfinityTerm (projectK1InfinityTree right) = right at rightExact
        change formK1InfinityTerm (projectK1InfinityTree proof) = proof at proofExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termIdentityElim ())
          (.cons (formK1InfinityType (projectK1InfinityTree motive))
            (.cons (formK1InfinityTerm (projectK1InfinityTree reflexiveCase))
              (.cons (formK1InfinityTerm (projectK1InfinityTree left))
                (.cons (formK1InfinityTerm (projectK1InfinityTree right))
                  (.cons (formK1InfinityTerm (projectK1InfinityTree proof)) .nil))))) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termIdentityElim ())
            (.cons motive
              (.cons reflexiveCase
                (.cons left (.cons right (.cons proof .nil)))))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr motiveExact
            (k1InfinityFormationArguments_cons_congr reflexiveExact
              (k1InfinityFormationArguments_cons_congr leftExact
                (k1InfinityFormationArguments_cons_congr rightExact
                  (k1InfinityFormationArguments_cons_congr proofExact rfl)))))
  | .syntax scope .termWSup (), .cons code (.cons layer .nil),
      .cons codeExact (.cons layerExact .nil) => by
        change formK1InfinityPolynomial (projectK1InfinityTree code) = code at codeExact
        change formK1InfinityTerm (projectK1InfinityTree layer) = layer at layerExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termWSup ())
          (.cons (formK1InfinityPolynomial (projectK1InfinityTree code))
            (.cons (formK1InfinityTerm (projectK1InfinityTree layer)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termWSup ())
            (.cons code (.cons layer .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr codeExact
            (k1InfinityFormationArguments_cons_congr layerExact rfl))
  | .syntax scope .termPolynomialMap (),
      .cons code
        (.cons source (.cons target (.cons function (.cons layer .nil)))),
      .cons codeExact
        (.cons sourceExact
          (.cons targetExact (.cons functionExact (.cons layerExact .nil)))) => by
        change formK1InfinityPolynomial (projectK1InfinityTree code) = code at codeExact
        change formK1InfinityType (projectK1InfinityTree source) = source at sourceExact
        change formK1InfinityType (projectK1InfinityTree target) = target at targetExact
        change formK1InfinityTerm (projectK1InfinityTree function) = function at functionExact
        change formK1InfinityTerm (projectK1InfinityTree layer) = layer at layerExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termPolynomialMap ())
          (.cons (formK1InfinityPolynomial (projectK1InfinityTree code))
            (.cons (formK1InfinityType (projectK1InfinityTree source))
              (.cons (formK1InfinityType (projectK1InfinityTree target))
                (.cons (formK1InfinityTerm (projectK1InfinityTree function))
                  (.cons (formK1InfinityTerm (projectK1InfinityTree layer)) .nil))))) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termPolynomialMap ())
            (.cons code
              (.cons source
                (.cons target (.cons function (.cons layer .nil)))))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr codeExact
            (k1InfinityFormationArguments_cons_congr sourceExact
              (k1InfinityFormationArguments_cons_congr targetExact
                (k1InfinityFormationArguments_cons_congr functionExact
                  (k1InfinityFormationArguments_cons_congr layerExact rfl)))))
  | .syntax scope .termWRec (),
      .cons code (.cons result (.cons step (.cons tree .nil))),
      .cons codeExact
        (.cons resultExact (.cons stepExact (.cons treeExact .nil))) => by
        change formK1InfinityPolynomial (projectK1InfinityTree code) = code at codeExact
        change formK1InfinityType (projectK1InfinityTree result) = result at resultExact
        change formK1InfinityTerm (projectK1InfinityTree step) = step at stepExact
        change formK1InfinityTerm (projectK1InfinityTree tree) = tree at treeExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termWRec ())
          (.cons (formK1InfinityPolynomial (projectK1InfinityTree code))
            (.cons (formK1InfinityType (projectK1InfinityTree result))
              (.cons (formK1InfinityTerm (projectK1InfinityTree step))
                (.cons (formK1InfinityTerm (projectK1InfinityTree tree)) .nil)))) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .termWRec ())
            (.cons code (.cons result (.cons step (.cons tree .nil))))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr codeExact
            (k1InfinityFormationArguments_cons_congr resultExact
              (k1InfinityFormationArguments_cons_congr stepExact
                (k1InfinityFormationArguments_cons_congr treeExact rfl))))
  | .syntax scope (.termOut symbol) (), .cons value .nil,
      .cons valueExact .nil => by
        change formK1InfinityTerm (projectK1InfinityTree value) = value at valueExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature)
            (.syntax scope (.termOut symbol) ())
            (.cons (formK1InfinityTerm (projectK1InfinityTree value)) .nil) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature)
            (.syntax scope (.termOut symbol) ()) (.cons value .nil)
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr valueExact rfl)
  | .syntax scope (.termCoiter symbol) (),
      .cons carrier (.cons step (.cons seed .nil)),
      .cons carrierExact (.cons stepExact (.cons seedExact .nil)) => by
        change formK1InfinityType (projectK1InfinityTree carrier) = carrier at carrierExact
        change formK1InfinityTerm (projectK1InfinityTree step) = step at stepExact
        change formK1InfinityTerm (projectK1InfinityTree seed) = seed at seedExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature)
            (.syntax scope (.termCoiter symbol) ())
            (.cons (formK1InfinityType (projectK1InfinityTree carrier))
              (.cons (formK1InfinityTerm (projectK1InfinityTree step))
                (.cons (formK1InfinityTerm (projectK1InfinityTree seed)) .nil))) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature)
            (.syntax scope (.termCoiter symbol) ())
            (.cons carrier (.cons step (.cons seed .nil)))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr carrierExact
            (k1InfinityFormationArguments_cons_congr stepExact
              (k1InfinityFormationArguments_cons_congr seedExact rfl)))
  | .syntax scope .polynomialConstant (), .cons type .nil,
      .cons typeExact .nil => by
        change formK1InfinityType (projectK1InfinityTree type) = type at typeExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .polynomialConstant ())
          (.cons (formK1InfinityType (projectK1InfinityTree type)) .nil) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .polynomialConstant ())
            (.cons type .nil)
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr typeExact rfl)
  | .syntax _ .polynomialRecursive (), .nil, .nil => rfl
  | .syntax scope .polynomialSum (), .cons left (.cons right .nil),
      .cons leftExact (.cons rightExact .nil) => by
        change formK1InfinityPolynomial (projectK1InfinityTree left) = left at leftExact
        change formK1InfinityPolynomial (projectK1InfinityTree right) = right at rightExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .polynomialSum ())
          (.cons (formK1InfinityPolynomial (projectK1InfinityTree left))
            (.cons (formK1InfinityPolynomial (projectK1InfinityTree right)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .polynomialSum ())
            (.cons left (.cons right .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr leftExact
            (k1InfinityFormationArguments_cons_congr rightExact rfl))
  | .syntax scope .polynomialProduct (), .cons domain (.cons body .nil),
      .cons domainExact (.cons bodyExact .nil) => by
        change formK1InfinityType (projectK1InfinityTree domain) = domain at domainExact
        change formK1InfinityPolynomial (projectK1InfinityTree body) = body at bodyExact
        change FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .polynomialProduct ())
          (.cons (formK1InfinityType (projectK1InfinityTree domain))
            (.cons (formK1InfinityPolynomial (projectK1InfinityTree body)) .nil)) =
          FormationTree.form (grammar := k1InfinityObjectGrammar signature) (.syntax scope .polynomialProduct ())
            (.cons domain (.cons body .nil))
        exact k1InfinityFormationTree_form_congr _
          (k1InfinityFormationArguments_cons_congr domainExact
            (k1InfinityFormationArguments_cons_congr bodyExact rfl))

/-- Re-forming the calculated projection of any exact target tree returns the
received tree. -/
theorem formK1InfinitySource_projectTree
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (tree : K1InfinityObjectTree signature sort) :
    formK1InfinitySource sort (projectK1InfinityTree tree) = tree :=
  tree.inductionGenerated
    (Motive := K1InfinityReformedExactly (signature := signature))
    formK1InfinitySource_k1InfinitySourceForm

/-- Context-specialized target-tree return law. -/
theorem form_projectK1InfinityTreeContext
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (tree : K1InfinityObjectTree signature (.context scope)) :
    formK1InfinityContext (projectK1InfinityTree tree) = tree :=
  formK1InfinitySource_projectTree tree

/-- Type-specialized target-tree return law. -/
theorem form_projectK1InfinityTreeType
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (tree : K1InfinityObjectTree signature (.type scope)) :
    formK1InfinityType (projectK1InfinityTree tree) = tree :=
  formK1InfinitySource_projectTree tree

/-- Term-specialized target-tree return law. -/
theorem form_projectK1InfinityTreeTerm
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (tree : K1InfinityObjectTree signature (.term scope)) :
    formK1InfinityTerm (projectK1InfinityTree tree) = tree :=
  formK1InfinitySource_projectTree tree

/-- Polynomial-specialized target-tree return law. -/
theorem form_projectK1InfinityTreePolynomial
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (tree : K1InfinityObjectTree signature (.polynomial scope)) :
    formK1InfinityPolynomial (projectK1InfinityTree tree) = tree :=
  formK1InfinitySource_projectTree tree

@[simp] theorem project_constituteK1InfinityContext
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (context : K1InfinityContext signature.extension scope) :
    projectK1InfinityContext (constituteK1InfinityContext context) = context :=
  project_formK1InfinityContext context

@[simp] theorem project_constituteK1InfinityType
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (type : K1InfinityRawType signature.extension scope) :
    projectK1InfinityType (constituteK1InfinityType type) = type :=
  project_formK1InfinityType type

@[simp] theorem project_constituteK1InfinityTerm
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (term : K1InfinityRawTerm signature.extension scope) :
    projectK1InfinityTerm (constituteK1InfinityTerm term) = term :=
  project_formK1InfinityTerm term

@[simp] theorem project_constituteK1InfinityPolynomial
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (code : K1InfinityPolynomialCode signature.extension scope) :
    projectK1InfinityPolynomial (constituteK1InfinityPolynomial code) = code :=
  project_formK1InfinityPolynomial code

/-- Reconstituting a projected context re-executes the producer; equality of
the resulting receipt with the received receipt is supplied by target
extensionality and generated-history canonicity. -/
@[simp] theorem constitute_projectK1InfinityContext
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (context : K1InfinityConstitutedContext signature scope) :
    constituteK1InfinityContext (projectK1InfinityContext context) = context := by
  apply K1InfinityConstitutedObject.ext
  exact form_projectK1InfinityTreeContext context.formation

/-- Reconstituting a projected type re-executes the canonical producer. -/
@[simp] theorem constitute_projectK1InfinityType
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (type : K1InfinityConstitutedType signature scope) :
    constituteK1InfinityType (projectK1InfinityType type) = type := by
  apply K1InfinityConstitutedObject.ext
  exact form_projectK1InfinityTreeType type.formation

/-- Reconstituting a projected term re-executes the canonical producer. -/
@[simp] theorem constitute_projectK1InfinityTerm
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (term : K1InfinityConstitutedTerm signature scope) :
    constituteK1InfinityTerm (projectK1InfinityTerm term) = term := by
  apply K1InfinityConstitutedObject.ext
  exact form_projectK1InfinityTreeTerm term.formation

/-- Reconstituting a projected polynomial re-executes the canonical producer. -/
@[simp] theorem constitute_projectK1InfinityPolynomial
    {signature : K1InfinityObjectSignature} {scope : Nat}
    (code : K1InfinityConstitutedPolynomial signature scope) :
    constituteK1InfinityPolynomial (projectK1InfinityPolynomial code) = code := by
  apply K1InfinityConstitutedObject.ext
  exact form_projectK1InfinityTreePolynomial code.formation

theorem constituteK1InfinityContext_injective
    {signature : K1InfinityObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1InfinityContext : K1InfinityContext signature.extension scope →
        K1InfinityConstitutedContext signature scope) := by
  intro left right same
  have projected := congrArg projectK1InfinityContext same
  simpa only [project_constituteK1InfinityContext] using projected

theorem constituteK1InfinityType_injective
    {signature : K1InfinityObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1InfinityType : K1InfinityRawType signature.extension scope →
        K1InfinityConstitutedType signature scope) := by
  intro left right same
  have projected := congrArg projectK1InfinityType same
  simpa only [project_constituteK1InfinityType] using projected

theorem constituteK1InfinityTerm_injective
    {signature : K1InfinityObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1InfinityTerm : K1InfinityRawTerm signature.extension scope →
        K1InfinityConstitutedTerm signature scope) := by
  intro left right same
  have projected := congrArg projectK1InfinityTerm same
  simpa only [project_constituteK1InfinityTerm] using projected

theorem constituteK1InfinityPolynomial_injective
    {signature : K1InfinityObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1InfinityPolynomial : K1InfinityPolynomialCode signature.extension scope →
        K1InfinityConstitutedPolynomial signature scope) := by
  intro left right same
  have projected := congrArg projectK1InfinityPolynomial same
  simpa only [project_constituteK1InfinityPolynomial] using projected

/-- Read only the numerical atom of a variable root.  Other roots map to zero;
the function is used solely as a separating observation for two explicitly
variable-rooted exact formations. -/
def k1InfinityRootVariableIndex
    {signature : K1InfinityObjectSignature} {sort : K1InfinityObjectSort}
    (tree : K1InfinityObjectTree signature sort) : Nat :=
  match tree with
  | .form former _ =>
      match former with
      | .syntax _ .termVariable index => index.val
      | .contextEmpty | .contextExtend _
      | .syntax _ .typeEmpty _ | .syntax _ .typeUnit _
      | .syntax _ .typePi _ | .syntax _ .typeSigma _
      | .syntax _ .typeSum _ | .syntax _ .typeIdentity _
      | .syntax _ (.typeRelation _) _ | .syntax _ .typeW _
      | .syntax _ (.typeNu _) _
      | .syntax _ .termEmptyElim _ | .syntax _ .termUnit _
      | .syntax _ .termUnitElim _
      | .syntax _ .termAbstraction _ | .syntax _ .termApplication _
      | .syntax _ .termPair _ | .syntax _ .termFirst _
      | .syntax _ .termSecond _ | .syntax _ .termLeft _
      | .syntax _ .termRight _ | .syntax _ .termSumElim _
      | .syntax _ .termRefl _ | .syntax _ .termIdentityElim _
      | .syntax _ .termWSup _ | .syntax _ .termPolynomialMap _
      | .syntax _ .termWRec _ | .syntax _ (.termOut _) _
      | .syntax _ (.termCoiter _) _ | .syntax _ .polynomialConstant _
      | .syntax _ .polynomialRecursive _ | .syntax _ .polynomialSum _
      | .syntax _ .polynomialProduct _ => 0

/-- Distinct received variable indices remain distinct after constitution. -/
theorem k1InfinityConstitutedVariable_ne_of_val_ne
    {signature : K1InfinityObjectSignature} {scope : Nat}
    {left right : Fin scope}
    (different : left.val ≠ right.val) :
    constituteK1InfinityTerm
        (K1InfinityRawTerm.variable (signature := signature.extension) left) ≠
      constituteK1InfinityTerm
        (K1InfinityRawTerm.variable (signature := signature.extension) right) := by
  intro same
  have indexSame := congrArg
    (fun target : K1InfinityConstitutedTerm signature scope =>
      k1InfinityRootVariableIndex target.formation)
    same
  exact different indexSame

/-- Canonical variable zero in scope two, with its bound witnessed directly. -/
def k1InfinityVariableZeroInTwo : Fin 2 :=
  ⟨0, Nat.zero_lt_succ 1⟩

/-- Canonical variable one in scope two, with its bound witnessed directly. -/
def k1InfinityVariableOneInTwo : Fin 2 :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

/-- The exact target retains the distinct variable atoms at indices zero and
one in scope two. -/
theorem k1InfinityConstitutedVariable_zero_ne_one
    {signature : K1InfinityObjectSignature} :
    constituteK1InfinityTerm
        (K1InfinityRawTerm.variable
          (signature := signature.extension) k1InfinityVariableZeroInTwo) ≠
      constituteK1InfinityTerm
        (K1InfinityRawTerm.variable
          (signature := signature.extension) k1InfinityVariableOneInTwo) :=
  k1InfinityConstitutedVariable_ne_of_val_ne Nat.zero_ne_one

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinitySource
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityReformedExactly
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityFormationArguments_cons_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityFormationTree_form_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinitySource_k1InfinitySourceForm
#print axioms ConstitutiveSearch.TheoryReconstruction.formK1InfinitySource_projectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1InfinityTreeContext
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1InfinityTreeType
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1InfinityTreeTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectK1InfinityTreePolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityContext_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityType_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityTerm_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityPolynomial_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityRootVariableIndex
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedVariable_ne_of_val_ne
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityVariableZeroInTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityVariableOneInTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityConstitutedVariable_zero_ne_one
/- AXIOM_AUDIT_END -/
