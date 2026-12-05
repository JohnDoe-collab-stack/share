import ConstitutiveCircularity.Theory.Reconstruction.CanonicalTarget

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
  theorem project_formType
      {signature : K1pBindingSignature} :
      {scope : Nat} → (type : K1pRawType signature scope) →
        projectTree (formType type) = type
    | _, .empty => rfl
    | _, .unit => rfl
    | _, .pi domain codomain => by
        change K1pRawType.pi
          (projectTree (formType domain))
          (projectTree (formType codomain)) = .pi domain codomain
        rw [project_formType domain, project_formType codomain]
    | _, .sigma domain codomain => by
        change K1pRawType.sigma
          (projectTree (formType domain))
          (projectTree (formType codomain)) = .sigma domain codomain
        rw [project_formType domain, project_formType codomain]
    | _, .sum left right => by
        change K1pRawType.sum
          (projectTree (formType left))
          (projectTree (formType right)) = .sum left right
        rw [project_formType left, project_formType right]
    | _, .identity type left right => by
        change K1pRawType.identity
          (projectTree (formType type))
          (projectTree (formTerm left))
          (projectTree (formTerm right)) = .identity type left right
        rw [project_formType type, project_formTerm left,
          project_formTerm right]
    | scope, .relation symbol arguments => by
        change K1pRawType.relation symbol
          (projectRelationArguments scope _
            ((formRelationArguments arguments).toArguments.project
              (k1pSourceAlgebra signature))) =
          .relation symbol arguments
        rw [project_formRelationArguments arguments]
    | _, .w code => by
        change K1pRawType.w (projectTree (formPolynomial code)) = .w code
        rw [project_formPolynomial code]

  /-- Projecting the exact formation of a source term returns that term. -/
  theorem project_formTerm
      {signature : K1pBindingSignature} :
      {scope : Nat} → (term : K1pRawTerm signature scope) →
        projectTree (formTerm term) = term
    | _, .variable index => rfl
    | _, .emptyElim result absurd => by
        change K1pRawTerm.emptyElim
          (projectTree (formType result))
          (projectTree (formTerm absurd)) = .emptyElim result absurd
        rw [project_formType result, project_formTerm absurd]
    | _, .unitIntro => rfl
    | _, .unitElim result case scrutinee => by
        change K1pRawTerm.unitElim
          (projectTree (formType result))
          (projectTree (formTerm case))
          (projectTree (formTerm scrutinee)) =
          .unitElim result case scrutinee
        rw [project_formType result, project_formTerm case,
          project_formTerm scrutinee]
    | _, .abstraction domain body => by
        change K1pRawTerm.abstraction
          (projectTree (formType domain))
          (projectTree (formTerm body)) = .abstraction domain body
        rw [project_formType domain, project_formTerm body]
    | _, .application function argument => by
        change K1pRawTerm.application
          (projectTree (formTerm function))
          (projectTree (formTerm argument)) = .application function argument
        rw [project_formTerm function, project_formTerm argument]
    | _, .pair first second => by
        change K1pRawTerm.pair
          (projectTree (formTerm first))
          (projectTree (formTerm second)) = .pair first second
        rw [project_formTerm first, project_formTerm second]
    | _, .first pair => by
        change K1pRawTerm.first (projectTree (formTerm pair)) = .first pair
        rw [project_formTerm pair]
    | _, .second pair => by
        change K1pRawTerm.second (projectTree (formTerm pair)) = .second pair
        rw [project_formTerm pair]
    | _, .left right value => by
        change K1pRawTerm.left
          (projectTree (formType right))
          (projectTree (formTerm value)) = .left right value
        rw [project_formType right, project_formTerm value]
    | _, .right left value => by
        change K1pRawTerm.right
          (projectTree (formType left))
          (projectTree (formTerm value)) = .right left value
        rw [project_formType left, project_formTerm value]
    | _, .sumElim result scrutinee leftCase rightCase => by
        change K1pRawTerm.sumElim
          (projectTree (formType result))
          (projectTree (formTerm scrutinee))
          (projectTree (formTerm leftCase))
          (projectTree (formTerm rightCase)) =
          .sumElim result scrutinee leftCase rightCase
        rw [project_formType result, project_formTerm scrutinee,
          project_formTerm leftCase, project_formTerm rightCase]
    | _, .refl value => by
        change K1pRawTerm.refl (projectTree (formTerm value)) = .refl value
        rw [project_formTerm value]
    | _, .identityElim motive reflexiveCase left right proof => by
        change K1pRawTerm.identityElim
          (projectTree (formType motive))
          (projectTree (formTerm reflexiveCase))
          (projectTree (formTerm left))
          (projectTree (formTerm right))
          (projectTree (formTerm proof)) =
          .identityElim motive reflexiveCase left right proof
        rw [project_formType motive, project_formTerm reflexiveCase,
          project_formTerm left, project_formTerm right,
          project_formTerm proof]
    | _, .wSup code layer => by
        change K1pRawTerm.wSup
          (projectTree (formPolynomial code))
          (projectTree (formTerm layer)) = .wSup code layer
        rw [project_formPolynomial code, project_formTerm layer]
    | _, .polynomialMap code source target function layer => by
        change K1pRawTerm.polynomialMap
          (projectTree (formPolynomial code))
          (projectTree (formType source))
          (projectTree (formType target))
          (projectTree (formTerm function))
          (projectTree (formTerm layer)) =
          .polynomialMap code source target function layer
        rw [project_formPolynomial code, project_formType source,
          project_formType target, project_formTerm function,
          project_formTerm layer]
    | _, .wRec code result step tree => by
        change K1pRawTerm.wRec
          (projectTree (formPolynomial code))
          (projectTree (formType result))
          (projectTree (formTerm step))
          (projectTree (formTerm tree)) = .wRec code result step tree
        rw [project_formPolynomial code, project_formType result,
          project_formTerm step, project_formTerm tree]

  /-- Exact projection of the alternating relation-premise formation. -/
  theorem project_formRelationArguments
      {signature : K1pBindingSignature} {scope : Nat} :
      {arity : Nat} →
      (arguments : K1pRelationArguments signature scope arity) →
      projectRelationArguments scope arity
        ((formRelationArguments arguments).toArguments.project
          (k1pSourceAlgebra signature)) = arguments
    | _, .nil => rfl
    | _, .cons domain term tail => by
        change K1pRelationArguments.cons
          (projectTree (formType domain))
          (projectTree (formTerm term))
          (projectRelationArguments scope _
            ((formRelationArguments tail).toArguments.project
              (k1pSourceAlgebra signature))) =
          .cons domain term tail
        rw [project_formType domain, project_formTerm term,
          project_formRelationArguments tail]

  /-- Projecting the exact formation of a polynomial code returns that code. -/
  theorem project_formPolynomial
      {signature : K1pBindingSignature} :
      {scope : Nat} → (code : K1pPolynomialCode signature scope) →
        projectTree (formPolynomial code) = code
    | _, .constant type => by
        change K1pPolynomialCode.constant
          (projectTree (formType type)) = .constant type
        rw [project_formType type]
    | _, .recursive => rfl
    | _, .sum left right => by
        change K1pPolynomialCode.sum
          (projectTree (formPolynomial left))
          (projectTree (formPolynomial right)) = .sum left right
        rw [project_formPolynomial left, project_formPolynomial right]
    | _, .product domain body => by
        change K1pPolynomialCode.product
          (projectTree (formType domain))
          (projectTree (formPolynomial body)) = .product domain body
        rw [project_formType domain, project_formPolynomial body]
end

/-- Projecting the exact formation of a source context returns that context. -/
theorem project_formContext
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope) :
    projectTree (formContext context) = context := by
  induction context with
  | empty => rfl
  | extend initial type ih =>
      change K1pContext.extend
        (projectTree (formContext initial))
        (projectTree (formType type)) = .extend initial type
      rw [ih, project_formType type]

/-- Re-form a projected source object at its exact target sort. -/
abbrev formSource
    {signature : K1pBindingSignature} :
    (sort : K1pObjectSort) →
      K1pSourceCarrier signature sort → K1pObjectTree signature sort
  | .context _, context => formContext context
  | .type _, type => formType type
  | .term _, term => formTerm term
  | .polynomial _, code => formPolynomial code

/-- The structural motive used to show that calculated projection followed by
exact re-formation preserves every generated target tree. -/
abbrev ReformedExactly
    {signature : K1pBindingSignature}
    (sort : K1pObjectSort) (tree : K1pObjectTree signature sort) : Prop :=
  formSource sort (projectTree tree) = tree

/-- Pointwise equality of a premise and of the remaining premise family gives
equality of the exact dependent argument spine without eliminating either
tree inside a dependent target. -/
theorem formationArguments_cons_congr
    {signature : K1pBindingSignature} {sort : K1pObjectSort}
    {rest : List K1pObjectSort}
    {leftHead rightHead : K1pObjectTree signature sort}
    {leftTail rightTail : K1pObjectArguments signature rest}
    (sameHead : leftHead = rightHead)
    (sameTail : leftTail = rightTail) :
    FormationArguments.cons leftHead leftTail =
      FormationArguments.cons rightHead rightTail := by
  rw [sameHead, sameTail]

/-- Equality of the exact premise family is transported through one received
former without dependent elimination of its premise trees. -/
theorem formationTree_form_congr
    {signature : K1pBindingSignature}
    (former : K1pObjectFormer signature)
    {left right : K1pObjectArguments signature former.inputs}
    (sameArguments : left = right) :
    FormationTree.form (grammar := k1pObjectGrammar signature) former left =
      FormationTree.form (grammar := k1pObjectGrammar signature) former right :=
  congrArg
    (fun arguments : K1pObjectArguments signature former.inputs =>
      FormationTree.form (grammar := k1pObjectGrammar signature)
        former arguments)
    sameArguments

/-- Alternating relation premises are regenerated in their exact order once
each received premise is known to be regenerated exactly. -/
theorem form_projectRelationArguments
    {signature : K1pBindingSignature} (scope : Nat) :
    {arity : Nat} →
    (arguments : K1pObjectArguments signature
      ((K1pFormerCode.relationInputs arity).map
        (K1pObjectFormer.boundSort scope))) →
    FormationArguments.All (ReformedExactly (signature := signature))
      arguments →
    (formRelationArguments
      (projectRelationArguments scope arity
        (arguments.project (k1pSourceAlgebra signature)))).toArguments =
      arguments
  | 0, .nil, .nil => rfl
  | arity + 1, .cons domain (.cons term tail),
      .cons domainExact (.cons termExact tailExact) => by
        change formType (projectTree domain) = domain at domainExact
        change formTerm (projectTree term) = term at termExact
        change FormationArguments.cons
          (formType (projectTree domain))
          (FormationArguments.cons
            (formTerm (projectTree term))
            ((formRelationArguments
              (projectRelationArguments scope arity
                (tail.project (k1pSourceAlgebra signature)))).toArguments)) =
          .cons domain (.cons term tail)
        rw [domainExact, termExact,
          form_projectRelationArguments scope tail tailExact]

/-- Every exact former is reconstructed from the calculated projections of
premises that are themselves reconstructed exactly. -/
theorem formSource_k1pSourceForm
    {signature : K1pBindingSignature} :
    (former : K1pObjectFormer signature) →
    (arguments : K1pObjectArguments signature former.inputs) →
    FormationArguments.All (ReformedExactly (signature := signature))
      arguments →
    formSource former.output
      (k1pSourceForm former
        (arguments.project (k1pSourceAlgebra signature))) =
      FormationTree.form (grammar := k1pObjectGrammar signature)
        former arguments
  | .contextEmpty, .nil, .nil => rfl
  | .contextExtend scope, .cons context (.cons type .nil),
      .cons contextExact (.cons typeExact .nil) => by
        change formContext (projectTree context) = context at contextExact
        change formType (projectTree type) = type at typeExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.contextExtend scope)
          (.cons (formContext (projectTree context))
            (.cons (formType (projectTree type)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.contextExtend scope)
            (.cons context (.cons type .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr contextExact
            (formationArguments_cons_congr typeExact rfl))
  | .syntax _ .typeEmpty (), .nil, .nil => rfl
  | .syntax _ .typeUnit (), .nil, .nil => rfl
  | .syntax scope .typePi (), .cons domain (.cons codomain .nil),
      .cons domainExact (.cons codomainExact .nil) => by
        change formType (projectTree domain) = domain at domainExact
        change formType (projectTree codomain) = codomain at codomainExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typePi ())
          (.cons (formType (projectTree domain))
            (.cons (formType (projectTree codomain)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typePi ())
            (.cons domain (.cons codomain .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr domainExact
            (formationArguments_cons_congr codomainExact rfl))
  | .syntax scope .typeSigma (), .cons domain (.cons codomain .nil),
      .cons domainExact (.cons codomainExact .nil) => by
        change formType (projectTree domain) = domain at domainExact
        change formType (projectTree codomain) = codomain at codomainExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeSigma ())
          (.cons (formType (projectTree domain))
            (.cons (formType (projectTree codomain)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeSigma ())
            (.cons domain (.cons codomain .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr domainExact
            (formationArguments_cons_congr codomainExact rfl))
  | .syntax scope .typeSum (), .cons left (.cons right .nil),
      .cons leftExact (.cons rightExact .nil) => by
        change formType (projectTree left) = left at leftExact
        change formType (projectTree right) = right at rightExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeSum ())
          (.cons (formType (projectTree left))
            (.cons (formType (projectTree right)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeSum ())
            (.cons left (.cons right .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr leftExact
            (formationArguments_cons_congr rightExact rfl))
  | .syntax scope .typeIdentity (),
      .cons type (.cons left (.cons right .nil)),
      .cons typeExact (.cons leftExact (.cons rightExact .nil)) => by
        change formType (projectTree type) = type at typeExact
        change formTerm (projectTree left) = left at leftExact
        change formTerm (projectTree right) = right at rightExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeIdentity ())
          (.cons (formType (projectTree type))
            (.cons (formTerm (projectTree left))
              (.cons (formTerm (projectTree right)) .nil))) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeIdentity ())
            (.cons type (.cons left (.cons right .nil)))
        exact formationTree_form_congr _
          (formationArguments_cons_congr typeExact
            (formationArguments_cons_congr leftExact
              (formationArguments_cons_congr rightExact rfl)))
  | .syntax scope (.typeRelation symbol) (), arguments, exact => by
        have argumentsExact :=
          form_projectRelationArguments scope arguments exact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope (.typeRelation symbol) ())
          ((formRelationArguments
            (projectRelationArguments scope _
              (arguments.project
                (k1pSourceAlgebra signature)))).toArguments) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope (.typeRelation symbol) ())
            arguments
        exact formationTree_form_congr _ argumentsExact
  | .syntax scope .typeW (), .cons code .nil,
      .cons codeExact .nil => by
        change formPolynomial (projectTree code) = code at codeExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeW ())
          (.cons (formPolynomial (projectTree code)) .nil) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .typeW ()) (.cons code .nil)
        exact formationTree_form_congr _
          (formationArguments_cons_congr codeExact rfl)
  | .syntax _ .termVariable _, .nil, .nil => rfl
  | .syntax scope .termEmptyElim (), .cons result (.cons absurd .nil),
      .cons resultExact (.cons absurdExact .nil) => by
        change formType (projectTree result) = result at resultExact
        change formTerm (projectTree absurd) = absurd at absurdExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termEmptyElim ())
          (.cons (formType (projectTree result))
            (.cons (formTerm (projectTree absurd)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termEmptyElim ())
            (.cons result (.cons absurd .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr resultExact
            (formationArguments_cons_congr absurdExact rfl))
  | .syntax _ .termUnit (), .nil, .nil => rfl
  | .syntax scope .termUnitElim (),
      .cons result (.cons case (.cons scrutinee .nil)),
      .cons resultExact (.cons caseExact (.cons scrutineeExact .nil)) => by
        change formType (projectTree result) = result at resultExact
        change formTerm (projectTree case) = case at caseExact
        change formTerm (projectTree scrutinee) = scrutinee at scrutineeExact
        change FormationTree.form (grammar := k1pObjectGrammar signature)
          (.syntax scope .termUnitElim ())
          (.cons (formType (projectTree result))
            (.cons (formTerm (projectTree case))
              (.cons (formTerm (projectTree scrutinee)) .nil))) =
          FormationTree.form (grammar := k1pObjectGrammar signature)
            (.syntax scope .termUnitElim ())
            (.cons result (.cons case (.cons scrutinee .nil)))
        exact formationTree_form_congr _
          (formationArguments_cons_congr resultExact
            (formationArguments_cons_congr caseExact
              (formationArguments_cons_congr scrutineeExact rfl)))
  | .syntax scope .termAbstraction (), .cons domain (.cons body .nil),
      .cons domainExact (.cons bodyExact .nil) => by
        change formType (projectTree domain) = domain at domainExact
        change formTerm (projectTree body) = body at bodyExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termAbstraction ())
          (.cons (formType (projectTree domain))
            (.cons (formTerm (projectTree body)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termAbstraction ())
            (.cons domain (.cons body .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr domainExact
            (formationArguments_cons_congr bodyExact rfl))
  | .syntax scope .termApplication (), .cons function (.cons argument .nil),
      .cons functionExact (.cons argumentExact .nil) => by
        change formTerm (projectTree function) = function at functionExact
        change formTerm (projectTree argument) = argument at argumentExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termApplication ())
          (.cons (formTerm (projectTree function))
            (.cons (formTerm (projectTree argument)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termApplication ())
            (.cons function (.cons argument .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr functionExact
            (formationArguments_cons_congr argumentExact rfl))
  | .syntax scope .termPair (), .cons first (.cons second .nil),
      .cons firstExact (.cons secondExact .nil) => by
        change formTerm (projectTree first) = first at firstExact
        change formTerm (projectTree second) = second at secondExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termPair ())
          (.cons (formTerm (projectTree first))
            (.cons (formTerm (projectTree second)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termPair ())
            (.cons first (.cons second .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr firstExact
            (formationArguments_cons_congr secondExact rfl))
  | .syntax scope .termFirst (), .cons pair .nil,
      .cons pairExact .nil => by
        change formTerm (projectTree pair) = pair at pairExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termFirst ())
          (.cons (formTerm (projectTree pair)) .nil) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termFirst ()) (.cons pair .nil)
        exact formationTree_form_congr _
          (formationArguments_cons_congr pairExact rfl)
  | .syntax scope .termSecond (), .cons pair .nil,
      .cons pairExact .nil => by
        change formTerm (projectTree pair) = pair at pairExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termSecond ())
          (.cons (formTerm (projectTree pair)) .nil) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termSecond ()) (.cons pair .nil)
        exact formationTree_form_congr _
          (formationArguments_cons_congr pairExact rfl)
  | .syntax scope .termLeft (), .cons right (.cons value .nil),
      .cons rightExact (.cons valueExact .nil) => by
        change formType (projectTree right) = right at rightExact
        change formTerm (projectTree value) = value at valueExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termLeft ())
          (.cons (formType (projectTree right))
            (.cons (formTerm (projectTree value)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termLeft ())
            (.cons right (.cons value .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr rightExact
            (formationArguments_cons_congr valueExact rfl))
  | .syntax scope .termRight (), .cons left (.cons value .nil),
      .cons leftExact (.cons valueExact .nil) => by
        change formType (projectTree left) = left at leftExact
        change formTerm (projectTree value) = value at valueExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termRight ())
          (.cons (formType (projectTree left))
            (.cons (formTerm (projectTree value)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termRight ())
            (.cons left (.cons value .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr leftExact
            (formationArguments_cons_congr valueExact rfl))
  | .syntax scope .termSumElim (),
      .cons result (.cons scrutinee (.cons leftCase (.cons rightCase .nil))),
      .cons resultExact
        (.cons scrutineeExact (.cons leftExact (.cons rightExact .nil))) => by
        change formType (projectTree result) = result at resultExact
        change formTerm (projectTree scrutinee) = scrutinee at scrutineeExact
        change formTerm (projectTree leftCase) = leftCase at leftExact
        change formTerm (projectTree rightCase) = rightCase at rightExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termSumElim ())
          (.cons (formType (projectTree result))
            (.cons (formTerm (projectTree scrutinee))
              (.cons (formTerm (projectTree leftCase))
                (.cons (formTerm (projectTree rightCase)) .nil)))) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termSumElim ())
            (.cons result
              (.cons scrutinee (.cons leftCase (.cons rightCase .nil))))
        exact formationTree_form_congr _
          (formationArguments_cons_congr resultExact
            (formationArguments_cons_congr scrutineeExact
              (formationArguments_cons_congr leftExact
                (formationArguments_cons_congr rightExact rfl))))
  | .syntax scope .termRefl (), .cons value .nil,
      .cons valueExact .nil => by
        change formTerm (projectTree value) = value at valueExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termRefl ())
          (.cons (formTerm (projectTree value)) .nil) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termRefl ()) (.cons value .nil)
        exact formationTree_form_congr _
          (formationArguments_cons_congr valueExact rfl)
  | .syntax scope .termIdentityElim (),
      .cons motive
        (.cons reflexiveCase (.cons left (.cons right (.cons proof .nil)))),
      .cons motiveExact
        (.cons reflexiveExact
          (.cons leftExact (.cons rightExact (.cons proofExact .nil)))) => by
        change formType (projectTree motive) = motive at motiveExact
        change formTerm (projectTree reflexiveCase) = reflexiveCase at reflexiveExact
        change formTerm (projectTree left) = left at leftExact
        change formTerm (projectTree right) = right at rightExact
        change formTerm (projectTree proof) = proof at proofExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termIdentityElim ())
          (.cons (formType (projectTree motive))
            (.cons (formTerm (projectTree reflexiveCase))
              (.cons (formTerm (projectTree left))
                (.cons (formTerm (projectTree right))
                  (.cons (formTerm (projectTree proof)) .nil))))) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termIdentityElim ())
            (.cons motive
              (.cons reflexiveCase
                (.cons left (.cons right (.cons proof .nil)))))
        exact formationTree_form_congr _
          (formationArguments_cons_congr motiveExact
            (formationArguments_cons_congr reflexiveExact
              (formationArguments_cons_congr leftExact
                (formationArguments_cons_congr rightExact
                  (formationArguments_cons_congr proofExact rfl)))))
  | .syntax scope .termWSup (), .cons code (.cons layer .nil),
      .cons codeExact (.cons layerExact .nil) => by
        change formPolynomial (projectTree code) = code at codeExact
        change formTerm (projectTree layer) = layer at layerExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termWSup ())
          (.cons (formPolynomial (projectTree code))
            (.cons (formTerm (projectTree layer)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termWSup ())
            (.cons code (.cons layer .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr codeExact
            (formationArguments_cons_congr layerExact rfl))
  | .syntax scope .termPolynomialMap (),
      .cons code
        (.cons source (.cons target (.cons function (.cons layer .nil)))),
      .cons codeExact
        (.cons sourceExact
          (.cons targetExact (.cons functionExact (.cons layerExact .nil)))) => by
        change formPolynomial (projectTree code) = code at codeExact
        change formType (projectTree source) = source at sourceExact
        change formType (projectTree target) = target at targetExact
        change formTerm (projectTree function) = function at functionExact
        change formTerm (projectTree layer) = layer at layerExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termPolynomialMap ())
          (.cons (formPolynomial (projectTree code))
            (.cons (formType (projectTree source))
              (.cons (formType (projectTree target))
                (.cons (formTerm (projectTree function))
                  (.cons (formTerm (projectTree layer)) .nil))))) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termPolynomialMap ())
            (.cons code
              (.cons source
                (.cons target (.cons function (.cons layer .nil)))))
        exact formationTree_form_congr _
          (formationArguments_cons_congr codeExact
            (formationArguments_cons_congr sourceExact
              (formationArguments_cons_congr targetExact
                (formationArguments_cons_congr functionExact
                  (formationArguments_cons_congr layerExact rfl)))))
  | .syntax scope .termWRec (),
      .cons code (.cons result (.cons step (.cons tree .nil))),
      .cons codeExact
        (.cons resultExact (.cons stepExact (.cons treeExact .nil))) => by
        change formPolynomial (projectTree code) = code at codeExact
        change formType (projectTree result) = result at resultExact
        change formTerm (projectTree step) = step at stepExact
        change formTerm (projectTree tree) = tree at treeExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termWRec ())
          (.cons (formPolynomial (projectTree code))
            (.cons (formType (projectTree result))
              (.cons (formTerm (projectTree step))
                (.cons (formTerm (projectTree tree)) .nil)))) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .termWRec ())
            (.cons code (.cons result (.cons step (.cons tree .nil))))
        exact formationTree_form_congr _
          (formationArguments_cons_congr codeExact
            (formationArguments_cons_congr resultExact
              (formationArguments_cons_congr stepExact
                (formationArguments_cons_congr treeExact rfl))))
  | .syntax scope .polynomialConstant (), .cons type .nil,
      .cons typeExact .nil => by
        change formType (projectTree type) = type at typeExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .polynomialConstant ())
          (.cons (formType (projectTree type)) .nil) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .polynomialConstant ())
            (.cons type .nil)
        exact formationTree_form_congr _
          (formationArguments_cons_congr typeExact rfl)
  | .syntax _ .polynomialRecursive (), .nil, .nil => rfl
  | .syntax scope .polynomialSum (), .cons left (.cons right .nil),
      .cons leftExact (.cons rightExact .nil) => by
        change formPolynomial (projectTree left) = left at leftExact
        change formPolynomial (projectTree right) = right at rightExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .polynomialSum ())
          (.cons (formPolynomial (projectTree left))
            (.cons (formPolynomial (projectTree right)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .polynomialSum ())
            (.cons left (.cons right .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr leftExact
            (formationArguments_cons_congr rightExact rfl))
  | .syntax scope .polynomialProduct (), .cons domain (.cons body .nil),
      .cons domainExact (.cons bodyExact .nil) => by
        change formType (projectTree domain) = domain at domainExact
        change formPolynomial (projectTree body) = body at bodyExact
        change FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .polynomialProduct ())
          (.cons (formType (projectTree domain))
            (.cons (formPolynomial (projectTree body)) .nil)) =
          FormationTree.form (grammar := k1pObjectGrammar signature) (.syntax scope .polynomialProduct ())
            (.cons domain (.cons body .nil))
        exact formationTree_form_congr _
          (formationArguments_cons_congr domainExact
            (formationArguments_cons_congr bodyExact rfl))

/-- Re-forming the calculated projection of any exact target tree returns the
received tree. -/
theorem formSource_projectTree
    {signature : K1pBindingSignature} {sort : K1pObjectSort}
    (tree : K1pObjectTree signature sort) :
    formSource sort (projectTree tree) = tree :=
  tree.inductionGenerated
    (Motive := ReformedExactly (signature := signature))
    formSource_k1pSourceForm

/-- Context-specialized target-tree return law. -/
theorem form_projectTreeContext
    {signature : K1pBindingSignature} {scope : Nat}
    (tree : K1pObjectTree signature (.context scope)) :
    formContext (projectTree tree) = tree :=
  formSource_projectTree tree

/-- Type-specialized target-tree return law. -/
theorem form_projectTreeType
    {signature : K1pBindingSignature} {scope : Nat}
    (tree : K1pObjectTree signature (.type scope)) :
    formType (projectTree tree) = tree :=
  formSource_projectTree tree

/-- Term-specialized target-tree return law. -/
theorem form_projectTreeTerm
    {signature : K1pBindingSignature} {scope : Nat}
    (tree : K1pObjectTree signature (.term scope)) :
    formTerm (projectTree tree) = tree :=
  formSource_projectTree tree

/-- Polynomial-specialized target-tree return law. -/
theorem form_projectTreePolynomial
    {signature : K1pBindingSignature} {scope : Nat}
    (tree : K1pObjectTree signature (.polynomial scope)) :
    formPolynomial (projectTree tree) = tree :=
  formSource_projectTree tree

@[simp] theorem project_constituteContext
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope) :
    projectContext (constituteContext context) = context :=
  project_formContext context

@[simp] theorem project_constituteType
    {signature : K1pBindingSignature} {scope : Nat}
    (type : K1pRawType signature scope) :
    projectType (constituteType type) = type :=
  project_formType type

@[simp] theorem project_constituteTerm
    {signature : K1pBindingSignature} {scope : Nat}
    (term : K1pRawTerm signature scope) :
    projectTerm (constituteTerm term) = term :=
  project_formTerm term

@[simp] theorem project_constitutePolynomial
    {signature : K1pBindingSignature} {scope : Nat}
    (code : K1pPolynomialCode signature scope) :
    projectPolynomial (constitutePolynomial code) = code :=
  project_formPolynomial code

/-- Reconstituting a projected context re-executes the producer; equality of
the resulting receipt with the received receipt is supplied by target
extensionality and generated-history canonicity. -/
@[simp] theorem constitute_projectContext
    {signature : K1pBindingSignature} {scope : Nat}
    (context : ConstitutedContext signature scope) :
    constituteContext (projectContext context) = context := by
  apply ConstitutedObject.ext
  exact form_projectTreeContext context.formation

/-- Reconstituting a projected type re-executes the canonical producer. -/
@[simp] theorem constitute_projectType
    {signature : K1pBindingSignature} {scope : Nat}
    (type : ConstitutedType signature scope) :
    constituteType (projectType type) = type := by
  apply ConstitutedObject.ext
  exact form_projectTreeType type.formation

/-- Reconstituting a projected term re-executes the canonical producer. -/
@[simp] theorem constitute_projectTerm
    {signature : K1pBindingSignature} {scope : Nat}
    (term : ConstitutedTerm signature scope) :
    constituteTerm (projectTerm term) = term := by
  apply ConstitutedObject.ext
  exact form_projectTreeTerm term.formation

/-- Reconstituting a projected polynomial re-executes the canonical producer. -/
@[simp] theorem constitute_projectPolynomial
    {signature : K1pBindingSignature} {scope : Nat}
    (code : ConstitutedPolynomial signature scope) :
    constitutePolynomial (projectPolynomial code) = code := by
  apply ConstitutedObject.ext
  exact form_projectTreePolynomial code.formation

theorem constituteContext_injective
    {signature : K1pBindingSignature} {scope : Nat} :
    Function.Injective
      (constituteContext : K1pContext signature scope →
        ConstitutedContext signature scope) := by
  intro left right same
  have projected := congrArg projectContext same
  simpa only [project_constituteContext] using projected

theorem constituteType_injective
    {signature : K1pBindingSignature} {scope : Nat} :
    Function.Injective
      (constituteType : K1pRawType signature scope →
        ConstitutedType signature scope) := by
  intro left right same
  have projected := congrArg projectType same
  simpa only [project_constituteType] using projected

theorem constituteTerm_injective
    {signature : K1pBindingSignature} {scope : Nat} :
    Function.Injective
      (constituteTerm : K1pRawTerm signature scope →
        ConstitutedTerm signature scope) := by
  intro left right same
  have projected := congrArg projectTerm same
  simpa only [project_constituteTerm] using projected

theorem constitutePolynomial_injective
    {signature : K1pBindingSignature} {scope : Nat} :
    Function.Injective
      (constitutePolynomial : K1pPolynomialCode signature scope →
        ConstitutedPolynomial signature scope) := by
  intro left right same
  have projected := congrArg projectPolynomial same
  simpa only [project_constitutePolynomial] using projected

/-- Read only the numerical atom of a variable root.  Other roots map to zero;
the function is used solely as a separating observation for two explicitly
variable-rooted exact formations. -/
def rootVariableIndex
    {signature : K1pBindingSignature} {sort : K1pObjectSort}
    (tree : K1pObjectTree signature sort) : Nat :=
  match tree with
  | .form former _ =>
      match former with
      | .syntax _ .termVariable index => index.val
      | .contextEmpty | .contextExtend _
      | .syntax _ .typeEmpty _ | .syntax _ .typeUnit _
      | .syntax _ .typePi _ | .syntax _ .typeSigma _
      | .syntax _ .typeSum _ | .syntax _ .typeIdentity _
      | .syntax _ (.typeRelation _) _ | .syntax _ .typeW _
      | .syntax _ .termEmptyElim _ | .syntax _ .termUnit _
      | .syntax _ .termUnitElim _
      | .syntax _ .termAbstraction _ | .syntax _ .termApplication _
      | .syntax _ .termPair _ | .syntax _ .termFirst _
      | .syntax _ .termSecond _ | .syntax _ .termLeft _
      | .syntax _ .termRight _ | .syntax _ .termSumElim _
      | .syntax _ .termRefl _ | .syntax _ .termIdentityElim _
      | .syntax _ .termWSup _ | .syntax _ .termPolynomialMap _
      | .syntax _ .termWRec _ | .syntax _ .polynomialConstant _
      | .syntax _ .polynomialRecursive _ | .syntax _ .polynomialSum _
      | .syntax _ .polynomialProduct _ => 0

/-- Distinct received variable indices remain distinct after constitution. -/
theorem constitutedVariable_ne_of_val_ne
    {signature : K1pBindingSignature} {scope : Nat}
    {left right : Fin scope}
    (different : left.val ≠ right.val) :
    constituteTerm (K1pRawTerm.variable (signature := signature) left) ≠
      constituteTerm (K1pRawTerm.variable (signature := signature) right) := by
  intro same
  have indexSame := congrArg
    (fun target : ConstitutedTerm signature scope =>
      rootVariableIndex target.formation)
    same
  exact different indexSame

/-- Canonical variable zero in scope two, with its bound witnessed directly. -/
def variableZeroInTwo : Fin 2 :=
  ⟨0, Nat.zero_lt_succ 1⟩

/-- Canonical variable one in scope two, with its bound witnessed directly. -/
def variableOneInTwo : Fin 2 :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

/-- The exact target retains the distinct variable atoms at indices zero and
one in scope two. -/
theorem constitutedVariable_zero_ne_one
    {signature : K1pBindingSignature} :
    constituteTerm
        (K1pRawTerm.variable (signature := signature) variableZeroInTwo) ≠
      constituteTerm
        (K1pRawTerm.variable (signature := signature) variableOneInTwo) :=
  constitutedVariable_ne_of_val_ne Nat.zero_ne_one

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formContext
#print axioms ConstitutiveSearch.TheoryReconstruction.formSource
#print axioms ConstitutiveSearch.TheoryReconstruction.ReformedExactly
#print axioms ConstitutiveSearch.TheoryReconstruction.formationArguments_cons_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.formationTree_form_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.formSource_k1pSourceForm
#print axioms ConstitutiveSearch.TheoryReconstruction.formSource_projectTree
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectTreeContext
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectTreeType
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectTreeTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.form_projectTreePolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteContext
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constitutePolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectType
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteContext_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteType_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteTerm_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutePolynomial_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.rootVariableIndex
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedVariable_ne_of_val_ne
#print axioms ConstitutiveSearch.TheoryReconstruction.variableZeroInTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.variableOneInTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.constitutedVariable_zero_ne_one
/- AXIOM_AUDIT_END -/
