import ConstitutiveCircularity.Theory.Reconstruction.Universe.CanonicalTarget

/-! # Exact return laws for constituted canonical-universe objects -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

mutual
  theorem project_formK1uType
      {signature : K1uObjectSignature} :
      {scope : Nat} → (type : K1uRawType signature.extension scope) →
        projectK1uTree (formK1uType type) = type
    | _, .empty => rfl
    | _, .unit => rfl
    | _, .pi domain codomain => by
        change K1uRawType.pi (projectK1uTree (formK1uType domain))
          (projectK1uTree (formK1uType codomain)) = .pi domain codomain
        rw [project_formK1uType domain, project_formK1uType codomain]
    | _, .sigma domain codomain => by
        change K1uRawType.sigma (projectK1uTree (formK1uType domain))
          (projectK1uTree (formK1uType codomain)) = .sigma domain codomain
        rw [project_formK1uType domain, project_formK1uType codomain]
    | _, .sum left right => by
        change K1uRawType.sum (projectK1uTree (formK1uType left))
          (projectK1uTree (formK1uType right)) = .sum left right
        rw [project_formK1uType left, project_formK1uType right]
    | _, .identity type left right => by
        change K1uRawType.identity (projectK1uTree (formK1uType type))
          (projectK1uTree (formK1uTerm left))
          (projectK1uTree (formK1uTerm right)) = .identity type left right
        rw [project_formK1uType type, project_formK1uTerm left,
          project_formK1uTerm right]
    | scope, .relation symbol arguments => by
        change K1uRawType.relation symbol
          (projectK1uRelationArguments scope _
            ((formK1uRelationArguments arguments).toArguments.project
              (k1uSourceAlgebra signature))) = .relation symbol arguments
        rw [project_formK1uRelationArguments arguments]
    | _, .w code => by
        change K1uRawType.w (projectK1uTree (formK1uPolynomial code)) = .w code
        rw [project_formK1uPolynomial code]
    | _, .universe _ => rfl
    | _, .el code => by
        change K1uRawType.el
          (projectK1uTree (formK1uCanonicalCode code)) = .el code
        rw [project_formK1uCanonicalCode code]

  theorem project_formK1uTerm
      {signature : K1uObjectSignature} :
      {scope : Nat} → (term : K1uRawTerm signature.extension scope) →
        projectK1uTree (formK1uTerm term) = term
    | _, .variable _ => rfl
    | _, .emptyElim result absurd => by
        change K1uRawTerm.emptyElim (projectK1uTree (formK1uType result))
          (projectK1uTree (formK1uTerm absurd)) = .emptyElim result absurd
        rw [project_formK1uType result, project_formK1uTerm absurd]
    | _, .unitIntro => rfl
    | _, .unitElim result case scrutinee => by
        change K1uRawTerm.unitElim (projectK1uTree (formK1uType result))
          (projectK1uTree (formK1uTerm case))
          (projectK1uTree (formK1uTerm scrutinee)) =
          .unitElim result case scrutinee
        rw [project_formK1uType result, project_formK1uTerm case,
          project_formK1uTerm scrutinee]
    | _, .abstraction domain body => by
        change K1uRawTerm.abstraction (projectK1uTree (formK1uType domain))
          (projectK1uTree (formK1uTerm body)) = .abstraction domain body
        rw [project_formK1uType domain, project_formK1uTerm body]
    | _, .application function argument => by
        change K1uRawTerm.application (projectK1uTree (formK1uTerm function))
          (projectK1uTree (formK1uTerm argument)) = .application function argument
        rw [project_formK1uTerm function, project_formK1uTerm argument]
    | _, .pair first second => by
        change K1uRawTerm.pair (projectK1uTree (formK1uTerm first))
          (projectK1uTree (formK1uTerm second)) = .pair first second
        rw [project_formK1uTerm first, project_formK1uTerm second]
    | _, .first pair => by
        change K1uRawTerm.first (projectK1uTree (formK1uTerm pair)) = .first pair
        rw [project_formK1uTerm pair]
    | _, .second pair => by
        change K1uRawTerm.second (projectK1uTree (formK1uTerm pair)) = .second pair
        rw [project_formK1uTerm pair]
    | _, .left right value => by
        change K1uRawTerm.left (projectK1uTree (formK1uType right))
          (projectK1uTree (formK1uTerm value)) = .left right value
        rw [project_formK1uType right, project_formK1uTerm value]
    | _, .right left value => by
        change K1uRawTerm.right (projectK1uTree (formK1uType left))
          (projectK1uTree (formK1uTerm value)) = .right left value
        rw [project_formK1uType left, project_formK1uTerm value]
    | _, .sumElim result scrutinee leftCase rightCase => by
        change K1uRawTerm.sumElim (projectK1uTree (formK1uType result))
          (projectK1uTree (formK1uTerm scrutinee))
          (projectK1uTree (formK1uTerm leftCase))
          (projectK1uTree (formK1uTerm rightCase)) =
          .sumElim result scrutinee leftCase rightCase
        rw [project_formK1uType result, project_formK1uTerm scrutinee,
          project_formK1uTerm leftCase, project_formK1uTerm rightCase]
    | _, .refl value => by
        change K1uRawTerm.refl (projectK1uTree (formK1uTerm value)) = .refl value
        rw [project_formK1uTerm value]
    | _, .identityElim motive reflexiveCase left right proof => by
        change K1uRawTerm.identityElim (projectK1uTree (formK1uType motive))
          (projectK1uTree (formK1uTerm reflexiveCase))
          (projectK1uTree (formK1uTerm left))
          (projectK1uTree (formK1uTerm right))
          (projectK1uTree (formK1uTerm proof)) =
          .identityElim motive reflexiveCase left right proof
        rw [project_formK1uType motive, project_formK1uTerm reflexiveCase,
          project_formK1uTerm left, project_formK1uTerm right,
          project_formK1uTerm proof]
    | _, .wSup code layer => by
        change K1uRawTerm.wSup (projectK1uTree (formK1uPolynomial code))
          (projectK1uTree (formK1uTerm layer)) = .wSup code layer
        rw [project_formK1uPolynomial code, project_formK1uTerm layer]
    | _, .polynomialMap code source target function layer => by
        change K1uRawTerm.polynomialMap
          (projectK1uTree (formK1uPolynomial code))
          (projectK1uTree (formK1uType source))
          (projectK1uTree (formK1uType target))
          (projectK1uTree (formK1uTerm function))
          (projectK1uTree (formK1uTerm layer)) =
          .polynomialMap code source target function layer
        rw [project_formK1uPolynomial code, project_formK1uType source,
          project_formK1uType target, project_formK1uTerm function,
          project_formK1uTerm layer]
    | _, .wRec code result step tree => by
        change K1uRawTerm.wRec (projectK1uTree (formK1uPolynomial code))
          (projectK1uTree (formK1uType result))
          (projectK1uTree (formK1uTerm step))
          (projectK1uTree (formK1uTerm tree)) = .wRec code result step tree
        rw [project_formK1uPolynomial code, project_formK1uType result,
          project_formK1uTerm step, project_formK1uTerm tree]
    | _, .quote code => by
        change K1uRawTerm.quote
          (projectK1uTree (formK1uCanonicalCode code)) = .quote code
        rw [project_formK1uCanonicalCode code]

  theorem project_formK1uRelationArguments
      {signature : K1uObjectSignature} {scope : Nat} :
      {arity : Nat} →
      (arguments : K1uRelationArguments signature.extension scope arity) →
      projectK1uRelationArguments scope arity
        ((formK1uRelationArguments arguments).toArguments.project
          (k1uSourceAlgebra signature)) = arguments
    | _, .nil => rfl
    | _, .cons domain term tail => by
        change K1uRelationArguments.cons
          (projectK1uTree (formK1uType domain))
          (projectK1uTree (formK1uTerm term))
          (projectK1uRelationArguments scope _
            ((formK1uRelationArguments tail).toArguments.project
              (k1uSourceAlgebra signature))) = .cons domain term tail
        rw [project_formK1uType domain, project_formK1uTerm term,
          project_formK1uRelationArguments tail]

  theorem project_formK1uPolynomial
      {signature : K1uObjectSignature} :
      {scope : Nat} → (code : K1uPolynomialCode signature.extension scope) →
        projectK1uTree (formK1uPolynomial code) = code
    | _, .constant type => by
        change K1uPolynomialCode.constant
          (projectK1uTree (formK1uType type)) = .constant type
        rw [project_formK1uType type]
    | _, .recursive => rfl
    | _, .sum left right => by
        change K1uPolynomialCode.sum
          (projectK1uTree (formK1uPolynomial left))
          (projectK1uTree (formK1uPolynomial right)) = .sum left right
        rw [project_formK1uPolynomial left, project_formK1uPolynomial right]
    | _, .product domain body => by
        change K1uPolynomialCode.product
          (projectK1uTree (formK1uType domain))
          (projectK1uTree (formK1uPolynomial body)) = .product domain body
        rw [project_formK1uType domain, project_formK1uPolynomial body]

  theorem project_formK1uCanonicalCode
      {signature : K1uObjectSignature} :
      {scope : Nat} → {level : TowerLevel} →
      (code : K1uCanonicalCode signature.extension scope level) →
        projectK1uTree (formK1uCanonicalCode code) = code
    | _, _, .empty => rfl
    | _, _, .unit => rfl
    | _, _, .sum left right => by
        change K1uCanonicalCode.sum
          (projectK1uTree (formK1uCanonicalCode left))
          (projectK1uTree (formK1uCanonicalCode right)) = .sum left right
        rw [project_formK1uCanonicalCode left, project_formK1uCanonicalCode right]
    | _, _, .pi domain codomain => by
        change K1uCanonicalCode.pi
          (projectK1uTree (formK1uCanonicalCode domain))
          (projectK1uTree (formK1uCanonicalCode codomain)) = .pi domain codomain
        rw [project_formK1uCanonicalCode domain,
          project_formK1uCanonicalCode codomain]
    | _, _, .sigma domain codomain => by
        change K1uCanonicalCode.sigma
          (projectK1uTree (formK1uCanonicalCode domain))
          (projectK1uTree (formK1uCanonicalCode codomain)) = .sigma domain codomain
        rw [project_formK1uCanonicalCode domain,
          project_formK1uCanonicalCode codomain]
    | _, _, .identity domain left right => by
        change K1uCanonicalCode.identity
          (projectK1uTree (formK1uCanonicalCode domain))
          (projectK1uTree (formK1uTerm left))
          (projectK1uTree (formK1uTerm right)) = .identity domain left right
        rw [project_formK1uCanonicalCode domain, project_formK1uTerm left,
          project_formK1uTerm right]
    | _, _, .lift lower code => by
        change K1uCanonicalCode.lift lower
          (projectK1uTree (formK1uCanonicalCode code)) = .lift lower code
        rw [project_formK1uCanonicalCode code]
    | _, _, .lowerUniverse _ => rfl
end

theorem project_formK1uContext
    {signature : K1uObjectSignature} {scope : Nat}
    (context : K1uContext signature.extension scope) :
    projectK1uTree (formK1uContext context) = context := by
  induction context with
  | empty => rfl
  | extend initial type ih =>
      change K1uContext.extend (projectK1uTree (formK1uContext initial))
        (projectK1uTree (formK1uType type)) = .extend initial type
      rw [ih, project_formK1uType type]

abbrev k1uFormSource
    {signature : K1uObjectSignature} :
    (sort : K1uObjectSort) →
      K1uSourceCarrier signature sort → K1uObjectTree signature sort
  | .context _, context => formK1uContext context
  | .type _, type => formK1uType type
  | .term _, term => formK1uTerm term
  | .polynomial _, code => formK1uPolynomial code
  | .code _ _, code => formK1uCanonicalCode code

/-- Re-form each already projected value in an ordered former input family. -/
def formK1uSourceValues
    {signature : K1uObjectSignature} :
    {inputs : List K1uObjectSort} →
      PositiveArity.Values (K1uSourceCarrier signature) inputs →
        K1uObjectArguments signature inputs
  | [], .nil => .nil
  | sort :: _rest, .cons head tail =>
      .cons (k1uFormSource sort head) (formK1uSourceValues tail)

/-- Relation spines re-form to the exact alternating type/term input family. -/
theorem formK1uRelationValues
    {signature : K1uObjectSignature} (scope : Nat) :
    (arity : Nat) →
    (values : PositiveArity.Values (K1uSourceCarrier signature)
      ((K1uFormerCode.relationInputs arity).map
        (K1uObjectFormer.boundSort scope))) →
    (formK1uRelationArguments
      (projectK1uRelationArguments scope arity values)).toArguments =
      formK1uSourceValues values
  | 0, .nil => rfl
  | arity + 1, .cons domain (.cons term tail) => by
      change FormationArguments.cons (formK1uType domain)
        (FormationArguments.cons (formK1uTerm term)
          ((formK1uRelationArguments
            (projectK1uRelationArguments scope arity tail)).toArguments)) =
        FormationArguments.cons (formK1uType domain)
          (FormationArguments.cons (formK1uTerm term)
            (formK1uSourceValues tail))
      rw [formK1uRelationValues scope arity tail]
      rfl

/-- One local projection/re-formation equation for every target former. -/
theorem formSource_k1uSourceForm_values
    {signature : K1uObjectSignature} :
    (former : K1uObjectFormer signature) →
    (values : PositiveArity.Values (K1uSourceCarrier signature) former.inputs) →
    k1uFormSource former.output (k1uSourceForm former values) =
      FormationTree.form (grammar := k1uObjectGrammar signature) former
        (formK1uSourceValues values)
  | .contextEmpty, .nil => rfl
  | .contextExtend _, .cons _ (.cons _ .nil) => rfl
  | .syntax _ .typeEmpty (), .nil => rfl
  | .syntax _ .typeUnit (), .nil => rfl
  | .syntax _ .typePi (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .typeSigma (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .typeSum (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .typeIdentity (), .cons _ (.cons _ (.cons _ .nil)) => rfl
  | .syntax scope (.typeRelation _symbol) (), values => by
      change FormationTree.form (grammar := k1uObjectGrammar signature)
          (.syntax scope (.typeRelation _symbol) ())
          ((formK1uRelationArguments
            (projectK1uRelationArguments scope _ values)).toArguments) =
        FormationTree.form (grammar := k1uObjectGrammar signature)
          (.syntax scope (.typeRelation _symbol) ())
          (formK1uSourceValues values)
      rw [formK1uRelationValues scope _ values]
      rfl
  | .syntax _ .typeW (), .cons _ .nil => rfl
  | .syntax _ (.typeUniverse _) (), .nil => rfl
  | .syntax _ (.typeEl _) (), .cons _ .nil => rfl
  | .syntax _ .termVariable _, .nil => rfl
  | .syntax _ .termEmptyElim (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .termUnit (), .nil => rfl
  | .syntax _ .termUnitElim (),
      .cons _ (.cons _ (.cons _ .nil)) => rfl
  | .syntax _ .termAbstraction (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .termApplication (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .termPair (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .termFirst (), .cons _ .nil => rfl
  | .syntax _ .termSecond (), .cons _ .nil => rfl
  | .syntax _ .termLeft (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .termRight (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .termSumElim (),
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => rfl
  | .syntax _ .termRefl (), .cons _ .nil => rfl
  | .syntax _ .termIdentityElim (),
      .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => rfl
  | .syntax _ .termWSup (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .termPolynomialMap (),
      .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => rfl
  | .syntax _ .termWRec (),
      .cons _ (.cons _ (.cons _ (.cons _ .nil))) => rfl
  | .syntax _ (.termQuote _) (), .cons _ .nil => rfl
  | .syntax _ .polynomialConstant (), .cons _ .nil => rfl
  | .syntax _ .polynomialRecursive (), .nil => rfl
  | .syntax _ .polynomialSum (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ .polynomialProduct (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ (.codeEmpty _) (), .nil => rfl
  | .syntax _ (.codeUnit _) (), .nil => rfl
  | .syntax _ (.codeSum _) (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ (.codePi _) (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ (.codeSigma _) (), .cons _ (.cons _ .nil) => rfl
  | .syntax _ (.codeIdentity _) (), .cons _ (.cons _ (.cons _ .nil)) => rfl
  | .syntax _ (.codeLift _) (), .cons _ .nil => rfl
  | .syntax _ (.codeLowerUniverse _) (), .nil => rfl

abbrev K1uReformedExactly
    {signature : K1uObjectSignature}
    (sort : K1uObjectSort) (tree : K1uObjectTree signature sort) : Prop :=
  k1uFormSource sort (projectK1uTree tree) = tree

/-- Equality of an exact premise family transports through one received
former without reconstructing any premise independently. -/
theorem k1uFormationTree_form_congr
    {signature : K1uObjectSignature}
    (former : K1uObjectFormer signature)
    {left right : K1uObjectArguments signature former.inputs}
    (sameArguments : left = right) :
    FormationTree.form (grammar := k1uObjectGrammar signature) former left =
      FormationTree.form (grammar := k1uObjectGrammar signature) former right :=
  congrArg
    (fun values : K1uObjectArguments signature former.inputs =>
      FormationTree.form (grammar := k1uObjectGrammar signature)
        former values)
    sameArguments

/-- Re-forming all recursively projected premises returns the received family. -/
theorem formK1uSourceValues_project
    {signature : K1uObjectSignature} :
    {inputs : List K1uObjectSort} →
    (arguments : K1uObjectArguments signature inputs) →
    FormationArguments.All (K1uReformedExactly (signature := signature))
      arguments →
    formK1uSourceValues (arguments.project (k1uSourceAlgebra signature)) =
      arguments
  | [], .nil, .nil => rfl
  | _ :: _, .cons head tail, .cons headExact tailExact => by
      change FormationArguments.cons
          (k1uFormSource _ (projectK1uTree head))
          (formK1uSourceValues
            (tail.project (k1uSourceAlgebra signature))) =
        FormationArguments.cons head tail
      rw [headExact, formK1uSourceValues_project tail tailExact]

/-- Re-forming the calculated projection of every exact target tree returns
the received tree. -/
theorem formSource_projectK1uTree
    {signature : K1uObjectSignature} {sort : K1uObjectSort}
    (tree : K1uObjectTree signature sort) :
    k1uFormSource sort (projectK1uTree tree) = tree :=
  tree.inductionGenerated
    (Motive := K1uReformedExactly (signature := signature))
    (fun (former : K1uObjectFormer signature)
        (arguments : K1uObjectArguments signature former.inputs)
        exacts => by
      change k1uFormSource former.output
          (k1uSourceForm former
            (arguments.project (k1uSourceAlgebra signature))) =
        FormationTree.form (grammar := k1uObjectGrammar signature)
          former arguments
      have rebuilt :
          formK1uSourceValues
              (arguments.project (k1uSourceAlgebra signature)) =
            arguments :=
        formK1uSourceValues_project arguments exacts
      have formed := formSource_k1uSourceForm_values former
        (arguments.project (k1uSourceAlgebra signature))
      exact formed.trans (k1uFormationTree_form_congr former rebuilt))

theorem form_projectK1uTreeContext
    {signature : K1uObjectSignature} {scope : Nat}
    (tree : K1uObjectTree signature (.context scope)) :
    formK1uContext (projectK1uTree tree) = tree :=
  formSource_projectK1uTree tree

theorem form_projectK1uTreeType
    {signature : K1uObjectSignature} {scope : Nat}
    (tree : K1uObjectTree signature (.type scope)) :
    formK1uType (projectK1uTree tree) = tree := formSource_projectK1uTree tree

theorem form_projectK1uTreeTerm
    {signature : K1uObjectSignature} {scope : Nat}
    (tree : K1uObjectTree signature (.term scope)) :
    formK1uTerm (projectK1uTree tree) = tree := formSource_projectK1uTree tree

theorem form_projectK1uTreePolynomial
    {signature : K1uObjectSignature} {scope : Nat}
    (tree : K1uObjectTree signature (.polynomial scope)) :
    formK1uPolynomial (projectK1uTree tree) = tree :=
  formSource_projectK1uTree tree

theorem form_projectK1uTreeCanonicalCode
    {signature : K1uObjectSignature} {scope : Nat} {level : TowerLevel}
    (tree : K1uObjectTree signature (.code scope level)) :
    formK1uCanonicalCode (projectK1uTree tree) = tree :=
  formSource_projectK1uTree tree

@[simp] theorem project_constituteK1uContext
    {signature : K1uObjectSignature} {scope : Nat}
    (context : K1uContext signature.extension scope) :
    projectK1uContext (constituteK1uContext context) = context :=
  project_formK1uContext context

@[simp] theorem project_constituteK1uType
    {signature : K1uObjectSignature} {scope : Nat}
    (type : K1uRawType signature.extension scope) :
    projectK1uType (constituteK1uType type) = type := project_formK1uType type

@[simp] theorem project_constituteK1uTerm
    {signature : K1uObjectSignature} {scope : Nat}
    (term : K1uRawTerm signature.extension scope) :
    projectK1uTerm (constituteK1uTerm term) = term := project_formK1uTerm term

@[simp] theorem project_constituteK1uPolynomial
    {signature : K1uObjectSignature} {scope : Nat}
    (code : K1uPolynomialCode signature.extension scope) :
    projectK1uPolynomial (constituteK1uPolynomial code) = code :=
  project_formK1uPolynomial code

@[simp] theorem project_constituteK1uCanonicalCode
    {signature : K1uObjectSignature} {scope : Nat} {level : TowerLevel}
    (code : K1uCanonicalCode signature.extension scope level) :
    projectK1uCanonicalCode (constituteK1uCanonicalCode code) = code :=
  project_formK1uCanonicalCode code

@[simp] theorem constitute_projectK1uContext
    {signature : K1uObjectSignature} {scope : Nat}
    (context : K1uConstitutedContext signature scope) :
    constituteK1uContext (projectK1uContext context) = context := by
  apply K1uConstitutedObject.ext
  exact form_projectK1uTreeContext context.formation

@[simp] theorem constitute_projectK1uType
    {signature : K1uObjectSignature} {scope : Nat}
    (type : K1uConstitutedType signature scope) :
    constituteK1uType (projectK1uType type) = type := by
  apply K1uConstitutedObject.ext
  exact form_projectK1uTreeType type.formation

@[simp] theorem constitute_projectK1uTerm
    {signature : K1uObjectSignature} {scope : Nat}
    (term : K1uConstitutedTerm signature scope) :
    constituteK1uTerm (projectK1uTerm term) = term := by
  apply K1uConstitutedObject.ext
  exact form_projectK1uTreeTerm term.formation

@[simp] theorem constitute_projectK1uPolynomial
    {signature : K1uObjectSignature} {scope : Nat}
    (code : K1uConstitutedPolynomial signature scope) :
    constituteK1uPolynomial (projectK1uPolynomial code) = code := by
  apply K1uConstitutedObject.ext
  exact form_projectK1uTreePolynomial code.formation

@[simp] theorem constitute_projectK1uCanonicalCode
    {signature : K1uObjectSignature} {scope : Nat} {level : TowerLevel}
    (code : K1uConstitutedCanonicalCode signature scope level) :
    constituteK1uCanonicalCode (projectK1uCanonicalCode code) = code := by
  apply K1uConstitutedObject.ext
  exact form_projectK1uTreeCanonicalCode code.formation

theorem constituteK1uContext_injective
    {signature : K1uObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1uContext : K1uContext signature.extension scope →
        K1uConstitutedContext signature scope) := by
  intro left right same
  have projected := congrArg projectK1uContext same
  simpa only [project_constituteK1uContext] using projected

theorem constituteK1uType_injective
    {signature : K1uObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1uType : K1uRawType signature.extension scope →
        K1uConstitutedType signature scope) := by
  intro left right same
  have projected := congrArg projectK1uType same
  simpa only [project_constituteK1uType] using projected

theorem constituteK1uTerm_injective
    {signature : K1uObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1uTerm : K1uRawTerm signature.extension scope →
        K1uConstitutedTerm signature scope) := by
  intro left right same
  have projected := congrArg projectK1uTerm same
  simpa only [project_constituteK1uTerm] using projected

theorem constituteK1uPolynomial_injective
    {signature : K1uObjectSignature} {scope : Nat} :
    Function.Injective
      (constituteK1uPolynomial : K1uPolynomialCode signature.extension scope →
        K1uConstitutedPolynomial signature scope) := by
  intro left right same
  have projected := congrArg projectK1uPolynomial same
  simpa only [project_constituteK1uPolynomial] using projected

theorem constituteK1uCanonicalCode_injective
    {signature : K1uObjectSignature} {scope : Nat} {level : TowerLevel} :
    Function.Injective
      (constituteK1uCanonicalCode :
        K1uCanonicalCode signature.extension scope level →
          K1uConstitutedCanonicalCode signature scope level) := by
  intro left right same
  have projected := congrArg projectK1uCanonicalCode same
  simpa only [project_constituteK1uCanonicalCode] using projected

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.project_formK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.formSource_projectK1uTree
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uContext_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1uCanonicalCode_injective
/- AXIOM_AUDIT_END -/
