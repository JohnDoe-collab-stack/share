import ConstitutiveCircularity.Theory.Reconstruction.Model.Satisfaction

/-!
# A constructive Boolean validity model for `K1p`

The model separates semantic validity from the one-point habitability model.
Contexts and types are Boolean, terms have one semantic point, and a strictly
positive polynomial is retained by its values at `false` and `true` together
with the monotonicity receipt needed by `W` and polynomial mapping.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- A monotone endomap of the two-point Boolean order, represented by its two
values and the positive receipt relating them. -/
structure BooleanPolynomial where
  atFalse : Bool
  atTrue : Bool
  monotone : atFalse = true → atTrue = true

namespace BooleanPolynomial

/-- Evaluation at one Boolean point. -/
def action (polynomial : BooleanPolynomial) : Bool → Bool
  | false => polynomial.atFalse
  | true => polynomial.atTrue

/-- Constant polynomial. -/
def constant (value : Bool) : BooleanPolynomial where
  atFalse := value
  atTrue := value
  monotone := id

/-- The recursive variable. -/
def recursive : BooleanPolynomial where
  atFalse := false
  atTrue := true
  monotone := fun impossible => Bool.noConfusion impossible

/-- Pointwise sum. -/
def sum (left right : BooleanPolynomial) : BooleanPolynomial where
  atFalse := left.atFalse || right.atFalse
  atTrue := left.atTrue || right.atTrue
  monotone := by
    intro valid
    cases leftFalse : left.atFalse <;> cases rightFalse : right.atFalse
    · rw [leftFalse, rightFalse] at valid
      exact Bool.noConfusion valid
    · have rightTrue := right.monotone rightFalse
      rw [rightTrue]
      cases left.atTrue <;> rfl
    · have leftTrue := left.monotone leftFalse
      rw [leftTrue]
      cases right.atTrue <;> rfl
    · have leftTrue := left.monotone leftFalse
      rw [leftTrue]
      cases right.atTrue <;> rfl

/-- Dependent product by a Boolean domain. -/
def product (domain : Bool) (body : BooleanPolynomial) : BooleanPolynomial where
  atFalse := (!domain) || body.atFalse
  atTrue := (!domain) || body.atTrue
  monotone := by
    intro valid
    cases domain with
    | false => rfl
    | true =>
        simp only [Bool.not_true, Bool.false_or] at valid ⊢
        exact body.monotone valid

/-- The least Boolean fixed-point candidate used to interpret `W`. -/
def leastFixedPoint (polynomial : BooleanPolynomial) : Bool :=
  polynomial.atFalse

/-- A monotone Boolean polynomial fixes its value at `false`. -/
theorem action_leastFixedPoint (polynomial : BooleanPolynomial) :
    polynomial.action polynomial.leastFixedPoint =
      polynomial.leastFixedPoint := by
  cases value : polynomial.atFalse with
  | false =>
      unfold leastFixedPoint
      rw [value]
      change polynomial.atFalse = false
      exact value
  | true =>
      have atTrue := polynomial.monotone value
      unfold leastFixedPoint
      rw [value]
      change polynomial.atTrue = true
      exact atTrue

/-- Polynomial action preserves Boolean implication. -/
theorem action_mono
    (polynomial : BooleanPolynomial)
    {source target : Bool}
    (sourceTarget : source = true → target = true)
    (sourceValid : polynomial.action source = true) :
    polynomial.action target = true := by
  cases source with
  | false =>
      cases target with
      | false => exact sourceValid
      | true => exact polynomial.monotone sourceValid
  | true =>
      have targetValid := sourceTarget rfl
      cases targetValid
      exact sourceValid

end BooleanPolynomial

/-- Equality retained as positive data in `Type`, rather than as a
proposition whose proof would live in `Prop`. -/
inductive PositiveEquality {Carrier : Type} (left : Carrier) : Carrier → Type
  | refl : PositiveEquality left left

namespace PositiveEquality

def symmetric {Carrier : Type} {left right : Carrier} :
    PositiveEquality left right → PositiveEquality right left
  | .refl => .refl

def transitive {Carrier : Type} {left middle right : Carrier} :
    PositiveEquality left middle →
      PositiveEquality middle right → PositiveEquality left right
  | .refl, .refl => .refl

def unique {Carrier : Type} {left right : Carrier}
    (first second : PositiveEquality left right) : first = second := by
  cases first
  cases second
  rfl

def toEquality {Carrier : Type} {left right : Carrier} :
    PositiveEquality left right → left = right
  | .refl => rfl

instance {Carrier : Type} {left right : Carrier} :
    Subsingleton (PositiveEquality left right) where
  allEq := unique

end PositiveEquality

/-- Semantic equality is retained as positive agreement data. -/
@[reducible] def equalitySemanticObject (Carrier : Type) : SemanticObject where
  Carrier := Carrier
  Agreement := PositiveEquality
  reflexive := fun _ => .refl
  symmetric := PositiveEquality.symmetric
  transitive := PositiveEquality.transitive

@[reducible] def booleanSemanticObject : SemanticObject :=
  equalitySemanticObject Bool

@[reducible] def unitSemanticObject : SemanticObject :=
  equalitySemanticObject Unit

@[reducible] def booleanPolynomialSemanticObject : SemanticObject :=
  equalitySemanticObject BooleanPolynomial

/-- Carriers of the four exact object sorts. -/
@[reducible] def booleanValidityCarrier : K1pObjectSort → SemanticObject
  | .context _ => booleanSemanticObject
  | .type _ => booleanSemanticObject
  | .term _ => unitSemanticObject
  | .polynomial _ => booleanPolynomialSemanticObject

/-- Local semantic action of every constituted former. -/
def booleanValidityForm
    {theory : ReconstructibleTheory} :
    (former : K1pObjectFormer theory.signature) →
      PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier) former.inputs →
        (booleanValidityCarrier former.output).Carrier
  | .contextEmpty, _ => by
      simp only [K1pObjectFormer.output, booleanValidityCarrier]
      exact true
  | .contextExtend scope, values => by
      simp only [K1pObjectFormer.output, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.context scope, .type scope] at values
      exact values.lookup .head && values.lookup (.tail .head)
  | .syntax _ .typeEmpty (), _ => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      exact false
  | .syntax _ .typeUnit (), _ => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      exact true
  | .syntax scope .typePi (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.type scope, .type (scope + 1)] at values
      exact (!values.lookup .head) || values.lookup (.tail .head)
  | .syntax scope .typeSigma (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.type scope, .type (scope + 1)] at values
      exact values.lookup .head && values.lookup (.tail .head)
  | .syntax scope .typeSum (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.type scope, .type scope] at values
      exact values.lookup .head || values.lookup (.tail .head)
  | .syntax scope .typeIdentity (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.type scope, .term scope, .term scope] at values
      exact values.lookup .head
  | .syntax _ (.typeRelation _) (), _ => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      exact true
  | .syntax scope .typeW (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.polynomial scope] at values
      exact (values.lookup .head).leastFixedPoint
  | .syntax _ .termVariable _, _
  | .syntax _ .termEmptyElim (), _
  | .syntax _ .termUnit (), _
  | .syntax _ .termUnitElim (), _
  | .syntax _ .termAbstraction (), _
  | .syntax _ .termApplication (), _
  | .syntax _ .termPair (), _
  | .syntax _ .termFirst (), _
  | .syntax _ .termSecond (), _
  | .syntax _ .termLeft (), _
  | .syntax _ .termRight (), _
  | .syntax _ .termSumElim (), _
  | .syntax _ .termRefl (), _
  | .syntax _ .termIdentityElim (), _
  | .syntax _ .termWSup (), _
  | .syntax _ .termPolynomialMap (), _
  | .syntax _ .termWRec (), _ => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      exact ()
  | .syntax scope .polynomialConstant (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.type scope] at values
      exact BooleanPolynomial.constant (values.lookup .head)
  | .syntax _ .polynomialRecursive (), _ => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      exact BooleanPolynomial.recursive
  | .syntax scope .polynomialSum (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.polynomial scope, .polynomial scope] at values
      exact BooleanPolynomial.sum
        (values.lookup .head) (values.lookup (.tail .head))
  | .syntax scope .polynomialProduct (), values => by
      simp only [K1pObjectFormer.output, K1pFormerCode.profile,
        K1pObjectSort.atScope, booleanValidityCarrier]
      change PositiveArity.Values
        (fun sort => (booleanValidityCarrier sort).Carrier)
        [.type scope, .polynomial (scope + 1)] at values
      exact BooleanPolynomial.product
        (values.lookup .head) (values.lookup (.tail .head))

/-- Equality of every retained input follows from pointwise equality
agreements. -/
def booleanValidityAgreementExact
    {sort : K1pObjectSort}
    {left right : (booleanValidityCarrier sort).Carrier}
    (same : (booleanValidityCarrier sort).Agreement left right) :
    left = right := by
  cases sort <;> cases same <;> rfl

/-- Positive equality agreements between fixed endpoints are unique. -/
def booleanValidityAgreementUnique
    {sort : K1pObjectSort}
    {left right : (booleanValidityCarrier sort).Carrier}
    (first second : (booleanValidityCarrier sort).Agreement left right) :
    first = second := by
  cases sort <;> exact PositiveEquality.unique first second

/-- Equality of every retained input follows from pointwise equality
agreements. -/
def booleanValidityValuesExact
    {inputs : List K1pObjectSort}
    {left right : PositiveArity.Values
      (fun sort => (booleanValidityCarrier sort).Carrier) inputs} :
    PositiveValuesAgreement booleanValidityCarrier left right → left = right
  | .nil => rfl
  | .cons head tail => by
      cases booleanValidityAgreementExact head
      cases booleanValidityValuesExact tail
      rfl

/-- Exact Boolean semantic algebra. -/
@[reducible] def booleanValiditySemanticAlgebra
    (theory : ReconstructibleTheory) : K1pSemanticAlgebra theory where
  Carrier := booleanValidityCarrier
  algebra := { form := booleanValidityForm }
  formRespects := by
    intro former left right same
    cases booleanValidityValuesExact same
    exact (booleanValidityCarrier former.output).reflexive _

/-- Constant positive witnesses for formation judgments. -/
def constantUnitPredicateFamily
    (domain : SemanticObject) : ExactPredicateFamily domain where
  Witness := fun _ => Unit
  transport := fun _ => ExactTypeTransport.reflexive Unit
  transportRefl := fun _ _ => rfl
  transportTrans := fun _ _ _ => rfl
  transportParallel := fun _ _ _ => rfl
  transportSymmetric := fun _ _ => rfl

/-- Typing in an inactive context is vacuous; typing in an active context
positively requires a valid type. -/
inductive BooleanTyping : Bool → Bool → Type
  | inactive (type : Bool) : BooleanTyping false type
  | active : BooleanTyping true true

/-- Type equality in an inactive context is vacuous; in an active context it
retains the common Boolean value. -/
inductive BooleanTypeEquality : Bool → Bool → Bool → Type
  | inactive (left right : Bool) : BooleanTypeEquality false left right
  | active (type : Bool) : BooleanTypeEquality true type type

/-- A componentwise agreement on the typing domain determines equality of
the complete semantic input. -/
theorem booleanTypingDomainAgreementExact
    (theory : ReconstructibleTheory) (scope : Nat)
    {left right :
      (k1pContextTermTypeDomain
        (booleanValiditySemanticAlgebra theory) scope).Carrier}
    (same :
      (k1pContextTermTypeDomain
        (booleanValiditySemanticAlgebra theory) scope).Agreement left right) :
    left = right := by
  rcases same with ⟨contextExact, ⟨termExact, typeExact⟩⟩
  change PositiveEquality left.1 right.1 at contextExact
  change PositiveEquality left.2.1 right.2.1 at termExact
  change PositiveEquality left.2.2 right.2.2 at typeExact
  apply Prod.ext
  · exact PositiveEquality.toEquality contextExact
  · apply Prod.ext
    · exact PositiveEquality.toEquality termExact
    · exact PositiveEquality.toEquality typeExact

theorem booleanTypingDomainAgreementUnique
    (theory : ReconstructibleTheory) (scope : Nat)
    {left right :
      (k1pContextTermTypeDomain
        (booleanValiditySemanticAlgebra theory) scope).Carrier}
    (first second :
      (k1pContextTermTypeDomain
        (booleanValiditySemanticAlgebra theory) scope).Agreement left right) :
    first = second := by
  rcases first with ⟨firstContext, ⟨firstTerm, firstType⟩⟩
  rcases second with ⟨secondContext, ⟨secondTerm, secondType⟩⟩
  change PositiveEquality left.1 right.1 at firstContext secondContext
  change PositiveEquality left.2.1 right.2.1 at firstTerm secondTerm
  change PositiveEquality left.2.2 right.2.2 at firstType secondType
  cases PositiveEquality.unique firstContext secondContext
  cases PositiveEquality.unique firstTerm secondTerm
  cases PositiveEquality.unique firstType secondType
  rfl

theorem booleanTypeEqualityDomainAgreementExact
    (theory : ReconstructibleTheory) (scope : Nat)
    {left right :
      (k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Carrier}
    (same :
      (k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Agreement left right) :
    left = right := by
  rcases same with ⟨contextExact, ⟨leftExact, rightExact⟩⟩
  change PositiveEquality left.1 right.1 at contextExact
  change PositiveEquality left.2.1 right.2.1 at leftExact
  change PositiveEquality left.2.2 right.2.2 at rightExact
  apply Prod.ext
  · exact PositiveEquality.toEquality contextExact
  · apply Prod.ext
    · exact PositiveEquality.toEquality leftExact
    · exact PositiveEquality.toEquality rightExact

theorem booleanTypeEqualityDomainAgreementUnique
    (theory : ReconstructibleTheory) (scope : Nat)
    {left right :
      (k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Carrier}
    (first second :
      (k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Agreement left right) :
    first = second := by
  rcases first with ⟨firstContext, ⟨firstLeft, firstRight⟩⟩
  rcases second with ⟨secondContext, ⟨secondLeft, secondRight⟩⟩
  change PositiveEquality left.1 right.1 at firstContext secondContext
  change PositiveEquality left.2.1 right.2.1 at firstLeft secondLeft
  change PositiveEquality left.2.2 right.2.2 at firstRight secondRight
  cases PositiveEquality.unique firstContext secondContext
  cases PositiveEquality.unique firstLeft secondLeft
  cases PositiveEquality.unique firstRight secondRight
  rfl

theorem booleanTermEqualityDomainAgreementExact
    (theory : ReconstructibleTheory) (scope : Nat)
    {left right :
      (k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Carrier}
    (same :
      (k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Agreement left right) :
    left = right := by
  rcases same with ⟨contextExact, ⟨leftExact, ⟨rightExact, typeExact⟩⟩⟩
  change PositiveEquality left.1 right.1 at contextExact
  change PositiveEquality left.2.1 right.2.1 at leftExact
  change PositiveEquality left.2.2.1 right.2.2.1 at rightExact
  change PositiveEquality left.2.2.2 right.2.2.2 at typeExact
  apply Prod.ext
  · exact PositiveEquality.toEquality contextExact
  · apply Prod.ext
    · exact PositiveEquality.toEquality leftExact
    · apply Prod.ext
      · exact PositiveEquality.toEquality rightExact
      · exact PositiveEquality.toEquality typeExact

theorem booleanTermEqualityDomainAgreementUnique
    (theory : ReconstructibleTheory) (scope : Nat)
    {left right :
      (k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Carrier}
    (first second :
      (k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).Agreement left right) :
    first = second := by
  rcases first with
    ⟨firstContext, ⟨firstLeft, ⟨firstRight, firstType⟩⟩⟩
  rcases second with
    ⟨secondContext, ⟨secondLeft, ⟨secondRight, secondType⟩⟩⟩
  change PositiveEquality left.1 right.1 at firstContext secondContext
  change PositiveEquality left.2.1 right.2.1 at firstLeft secondLeft
  change PositiveEquality left.2.2.1 right.2.2.1 at firstRight secondRight
  change PositiveEquality left.2.2.2 right.2.2.2 at firstType secondType
  cases PositiveEquality.unique firstContext secondContext
  cases PositiveEquality.unique firstLeft secondLeft
  cases PositiveEquality.unique firstRight secondRight
  cases PositiveEquality.unique firstType secondType
  rfl

/-- Exact transport of Boolean typing across the nested semantic product. -/
@[reducible] def booleanTypingPredicateFamily
    (theory : ReconstructibleTheory) (scope : Nat) :
    ExactPredicateFamily
      (k1pContextTermTypeDomain (booleanValiditySemanticAlgebra theory) scope) where
  Witness := fun value => BooleanTyping value.1 value.2.2
  transport := by
    intro left right same
    cases booleanTypingDomainAgreementExact theory scope same
    exact ExactTypeTransport.reflexive _
  transportRefl := fun _ _ => rfl
  transportTrans := by
    intro left middle right leftMiddle middleRight witness
    cases booleanTypingDomainAgreementExact theory scope leftMiddle
    cases booleanTypingDomainAgreementExact theory scope middleRight
    cases booleanTypingDomainAgreementUnique theory scope leftMiddle
      ((k1pContextTermTypeDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    cases booleanTypingDomainAgreementUnique theory scope middleRight
      ((k1pContextTermTypeDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    rfl
  transportParallel := by
    intro left right first second witness
    cases booleanTypingDomainAgreementUnique theory scope first second
    rfl
  transportSymmetric := by
    intro left right same witness
    cases booleanTypingDomainAgreementExact theory scope same
    cases booleanTypingDomainAgreementUnique theory scope same
      ((k1pContextTermTypeDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    rfl

/-- Exact transport of Boolean type equality. -/
@[reducible] def booleanTypeEqualityPredicateFamily
    (theory : ReconstructibleTheory) (scope : Nat) :
    ExactPredicateFamily
      (k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope) where
  Witness := fun value => BooleanTypeEquality value.1 value.2.1 value.2.2
  transport := by
    intro left right same
    cases booleanTypeEqualityDomainAgreementExact theory scope same
    exact ExactTypeTransport.reflexive _
  transportRefl := fun _ _ => rfl
  transportTrans := by
    intro left middle right leftMiddle middleRight witness
    cases booleanTypeEqualityDomainAgreementExact theory scope leftMiddle
    cases booleanTypeEqualityDomainAgreementExact theory scope middleRight
    cases booleanTypeEqualityDomainAgreementUnique theory scope leftMiddle
      ((k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    cases booleanTypeEqualityDomainAgreementUnique theory scope middleRight
      ((k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    rfl
  transportParallel := by
    intro left right first second witness
    cases booleanTypeEqualityDomainAgreementUnique theory scope first second
    rfl
  transportSymmetric := by
    intro left right same witness
    cases booleanTypeEqualityDomainAgreementExact theory scope same
    cases booleanTypeEqualityDomainAgreementUnique theory scope same
      ((k1pContextTypeEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    rfl

/-- Exact transport of term equality; terms themselves have one point, while
the result type retains the same validity obligation as term typing. -/
@[reducible] def booleanTermEqualityPredicateFamily
    (theory : ReconstructibleTheory) (scope : Nat) :
    ExactPredicateFamily
      (k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope) where
  Witness := fun value => BooleanTyping value.1 value.2.2.2
  transport := by
    intro left right same
    cases booleanTermEqualityDomainAgreementExact theory scope same
    exact ExactTypeTransport.reflexive _
  transportRefl := fun _ _ => rfl
  transportTrans := by
    intro left middle right leftMiddle middleRight witness
    cases booleanTermEqualityDomainAgreementExact theory scope leftMiddle
    cases booleanTermEqualityDomainAgreementExact theory scope middleRight
    cases booleanTermEqualityDomainAgreementUnique theory scope leftMiddle
      ((k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    cases booleanTermEqualityDomainAgreementUnique theory scope middleRight
      ((k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    rfl
  transportParallel := by
    intro left right first second witness
    cases booleanTermEqualityDomainAgreementUnique theory scope first second
    rfl
  transportSymmetric := by
    intro left right same witness
    cases booleanTermEqualityDomainAgreementExact theory scope same
    cases booleanTermEqualityDomainAgreementUnique theory scope same
      ((k1pContextTermEqualityDomain
        (booleanValiditySemanticAlgebra theory) scope).reflexive left)
    rfl

/-- Interpretation used by the concrete Boolean source model. -/
@[reducible] def booleanValidityInterpretation
    (theory : ReconstructibleTheory) : K1pInterpretation theory where
  semanticAlgebra := booleanValiditySemanticAlgebra theory
  contextFormation := fun scope => constantUnitPredicateFamily
    ((booleanValiditySemanticAlgebra theory).Carrier (.context scope))
  typeFormation := fun scope => constantUnitPredicateFamily
    (k1pContextTypeDomain (booleanValiditySemanticAlgebra theory) scope)
  polynomialFormation := fun scope => constantUnitPredicateFamily
    (k1pContextPolynomialDomain (booleanValiditySemanticAlgebra theory) scope)
  termTyping := booleanTypingPredicateFamily theory
  typeEquality := booleanTypeEqualityPredicateFamily theory
  termEquality := booleanTermEqualityPredicateFamily theory

/-! ## Calculated source meanings used by the exhaustive rule correction -/

@[simp] theorem booleanSourceContextMeaning_empty
    (theory : ReconstructibleTheory) :
    sourceContextMeaning (booleanValiditySemanticAlgebra theory)
      (K1pContext.empty : K1pContext theory.signature 0) = true :=
  rfl

@[simp] theorem booleanSourceContextMeaning_append
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (context : K1pContext theory.signature scope)
    (type : K1pRawType theory.signature scope) :
    sourceContextMeaning (booleanValiditySemanticAlgebra theory)
        (context.append type) =
      (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context &&
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type) :=
  rfl

@[simp] theorem booleanSourceTermMeaning
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (term : K1pRawTerm theory.signature scope) :
    sourceTermMeaning (booleanValiditySemanticAlgebra theory) term = () := by
  cases term <;> rfl

@[simp] theorem booleanSourceTypeMeaning_empty
    (theory : ReconstructibleTheory) (scope : Nat) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
      (K1pRawType.empty : K1pRawType theory.signature scope) = false :=
  rfl

@[simp] theorem booleanSourceTypeMeaning_unit
    (theory : ReconstructibleTheory) (scope : Nat) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
      (K1pRawType.unit : K1pRawType theory.signature scope) = true :=
  rfl

@[simp] theorem booleanSourceTypeMeaning_pi
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (domain : K1pRawType theory.signature scope)
    (codomain : K1pRawType theory.signature (scope + 1)) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        (.pi domain codomain) =
      ((!sourceTypeMeaning (booleanValiditySemanticAlgebra theory) domain) ||
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) codomain) :=
  rfl

@[simp] theorem booleanSourceTypeMeaning_sigma
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (domain : K1pRawType theory.signature scope)
    (codomain : K1pRawType theory.signature (scope + 1)) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        (.sigma domain codomain) =
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) domain &&
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) codomain) :=
  rfl

@[simp] theorem booleanSourceTypeMeaning_sum
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (left right : K1pRawType theory.signature scope) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory) (.sum left right) =
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left ||
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right) :=
  rfl

@[simp] theorem booleanSourceTypeMeaning_identity
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (type : K1pRawType theory.signature scope)
    (left right : K1pRawTerm theory.signature scope) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        (.identity type left right) =
      sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type :=
  rfl

@[simp] theorem booleanSourceTypeMeaning_relation
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (symbol : Fin theory.signature.relationCount)
    (arguments : K1pRelationArguments theory.signature scope
      (theory.signature.relationArity symbol)) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        (.relation symbol arguments) = true :=
  rfl

@[simp] theorem booleanSourceTypeMeaning_w
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (code : K1pPolynomialCode theory.signature scope) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory) (.w code) =
      (sourcePolynomialMeaning
        (booleanValiditySemanticAlgebra theory) code).leastFixedPoint :=
  rfl

@[simp] theorem booleanSourcePolynomialMeaning_constant
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (type : K1pRawType theory.signature scope) :
    sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory)
        (.constant type) =
      BooleanPolynomial.constant
        (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type) :=
  rfl

@[simp] theorem booleanSourcePolynomialMeaning_recursive
    (theory : ReconstructibleTheory) (scope : Nat) :
    sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory)
        (K1pPolynomialCode.recursive :
          K1pPolynomialCode theory.signature scope) =
      BooleanPolynomial.recursive :=
  rfl

@[simp] theorem booleanSourcePolynomialMeaning_sum
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (left right : K1pPolynomialCode theory.signature scope) :
    sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory)
        (.sum left right) =
      BooleanPolynomial.sum
        (sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory) left)
        (sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory) right) :=
  rfl

@[simp] theorem booleanSourcePolynomialMeaning_product
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (domain : K1pRawType theory.signature scope)
    (body : K1pPolynomialCode theory.signature (scope + 1)) :
    sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory)
        (.product domain body) =
      BooleanPolynomial.product
        (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) domain)
        (sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory) body) :=
  rfl

mutual

/-- Renaming preserves the Boolean meaning of a type because variable terms
have the retained one-point carrier. -/
theorem booleanSourceTypeMeaning_rename
    (theory : ReconstructibleTheory)
    {source target : Nat}
    (rho : K1pRenaming source target) :
    (type : K1pRawType theory.signature source) →
      sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
          (type.rename rho) =
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type
  | .empty | .unit | .relation _ _ => rfl
  | .pi domain codomain | .sigma domain codomain =>
    by
      simp only [K1pRawType.rename, booleanSourceTypeMeaning_pi,
        booleanSourceTypeMeaning_sigma]
      rw [booleanSourceTypeMeaning_rename theory rho domain]
      rw [booleanSourceTypeMeaning_rename theory rho.lift codomain]
  | .sum left right =>
    by
      simp only [K1pRawType.rename, booleanSourceTypeMeaning_sum]
      rw [booleanSourceTypeMeaning_rename theory rho left]
      rw [booleanSourceTypeMeaning_rename theory rho right]
  | .identity type left right =>
    by
      simp only [K1pRawType.rename, booleanSourceTypeMeaning_identity]
      exact booleanSourceTypeMeaning_rename theory rho type
  | .w code =>
    by
      simp only [K1pRawType.rename, booleanSourceTypeMeaning_w]
      rw [booleanSourcePolynomialMeaning_rename theory rho code]

/-- Renaming preserves both Boolean values and the retained monotonicity
receipt of a polynomial meaning. -/
theorem booleanSourcePolynomialMeaning_rename
    (theory : ReconstructibleTheory)
    {source target : Nat}
    (rho : K1pRenaming source target) :
    (code : K1pPolynomialCode theory.signature source) →
      sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory)
          (code.rename rho) =
        sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory) code
  | .constant type =>
    by
      simp only [K1pPolynomialCode.rename,
        booleanSourcePolynomialMeaning_constant]
      rw [booleanSourceTypeMeaning_rename theory rho type]
  | .recursive => rfl
  | .sum left right =>
    by
      simp only [K1pPolynomialCode.rename,
        booleanSourcePolynomialMeaning_sum]
      rw [booleanSourcePolynomialMeaning_rename theory rho left]
      rw [booleanSourcePolynomialMeaning_rename theory rho right]
  | .product domain body =>
    by
      simp only [K1pPolynomialCode.rename,
        booleanSourcePolynomialMeaning_product]
      rw [booleanSourceTypeMeaning_rename theory rho domain]
      rw [booleanSourcePolynomialMeaning_rename theory rho.lift body]
end

mutual

/-- Substitution also preserves Boolean type meaning. -/
theorem booleanSourceTypeMeaning_substitute
    (theory : ReconstructibleTheory)
    {source target : Nat}
    (substitution : K1pSubstitution theory.signature source target) :
    (type : K1pRawType theory.signature source) →
      sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
          (type.substitute substitution) =
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type
  | .empty | .unit | .relation _ _ => rfl
  | .pi domain codomain | .sigma domain codomain =>
    by
      simp only [K1pRawType.substitute, booleanSourceTypeMeaning_pi,
        booleanSourceTypeMeaning_sigma]
      rw [booleanSourceTypeMeaning_substitute theory substitution domain]
      rw [booleanSourceTypeMeaning_substitute theory substitution.lift codomain]
  | .sum left right =>
    by
      simp only [K1pRawType.substitute, booleanSourceTypeMeaning_sum]
      rw [booleanSourceTypeMeaning_substitute theory substitution left]
      rw [booleanSourceTypeMeaning_substitute theory substitution right]
  | .identity type left right =>
    by
      simp only [K1pRawType.substitute, booleanSourceTypeMeaning_identity]
      exact booleanSourceTypeMeaning_substitute theory substitution type
  | .w code =>
    by
      simp only [K1pRawType.substitute, booleanSourceTypeMeaning_w]
      rw [booleanSourcePolynomialMeaning_substitute theory substitution code]

/-- Substitution preserves the exact finite polynomial presentation. -/
theorem booleanSourcePolynomialMeaning_substitute
    (theory : ReconstructibleTheory)
    {source target : Nat}
    (substitution : K1pSubstitution theory.signature source target) :
    (code : K1pPolynomialCode theory.signature source) →
      sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory)
          (code.substitute substitution) =
        sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory) code
  | .constant type =>
    by
      simp only [K1pPolynomialCode.substitute,
        booleanSourcePolynomialMeaning_constant]
      rw [booleanSourceTypeMeaning_substitute theory substitution type]
  | .recursive => rfl
  | .sum left right =>
    by
      simp only [K1pPolynomialCode.substitute,
        booleanSourcePolynomialMeaning_sum]
      rw [booleanSourcePolynomialMeaning_substitute theory substitution left]
      rw [booleanSourcePolynomialMeaning_substitute theory substitution right]
  | .product domain body =>
    by
      simp only [K1pPolynomialCode.substitute,
        booleanSourcePolynomialMeaning_product]
      rw [booleanSourceTypeMeaning_substitute theory substitution domain]
      rw [booleanSourcePolynomialMeaning_substitute theory substitution.lift body]
end


@[simp] theorem booleanSourceTypeMeaning_instantiate
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (body : K1pRawType theory.signature (scope + 1))
    (value : K1pRawTerm theory.signature scope) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        (body.instantiate value) =
      sourceTypeMeaning (booleanValiditySemanticAlgebra theory) body :=
  booleanSourceTypeMeaning_substitute theory _ body

@[simp] theorem booleanSourceTypeMeaning_instantiateTwo
    (theory : ReconstructibleTheory)
    {scope : Nat}
    (body : K1pRawType theory.signature (scope + 2))
    (previous newest : K1pRawTerm theory.signature scope) :
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        (body.instantiateTwo previous newest) =
      sourceTypeMeaning (booleanValiditySemanticAlgebra theory) body :=
  booleanSourceTypeMeaning_substitute theory _ body

/-- Interpreting the type-level action of a code is exactly applying its
finite Boolean action to the interpreted recursive carrier. -/
theorem booleanSourcePolynomialAction
    (theory : ReconstructibleTheory)
    {scope : Nat} :
    (code : K1pPolynomialCode theory.signature scope) →
    (recursiveCarrier : K1pRawType theory.signature scope) →
      sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
          (code.action recursiveCarrier) =
        (sourcePolynomialMeaning
          (booleanValiditySemanticAlgebra theory) code).action
          (sourceTypeMeaning
            (booleanValiditySemanticAlgebra theory) recursiveCarrier)
  | .constant type, recursiveCarrier =>
    by
      cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        recursiveCarrier <;> rfl
  | .recursive, recursiveCarrier =>
    by
      simp only [K1pPolynomialCode.action,
        booleanSourcePolynomialMeaning_recursive]
      cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        recursiveCarrier <;> rfl
  | .sum left right, recursiveCarrier =>
    by
      simp only [K1pPolynomialCode.action, booleanSourceTypeMeaning_sum,
        booleanSourcePolynomialMeaning_sum]
      rw [booleanSourcePolynomialAction theory left recursiveCarrier]
      rw [booleanSourcePolynomialAction theory right recursiveCarrier]
      cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        recursiveCarrier <;> rfl
  | .product domain body, recursiveCarrier =>
    by
      simp only [K1pPolynomialCode.action, booleanSourceTypeMeaning_pi,
        booleanSourcePolynomialMeaning_product]
      rw [booleanSourcePolynomialAction theory body
        (recursiveCarrier.rename (K1pRenaming.weaken scope))]
      rw [booleanSourceTypeMeaning_rename theory
        (K1pRenaming.weaken scope) recursiveCarrier]
      cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
        recursiveCarrier <;> rfl

/-- A valid context makes every type retrieved from its retained history
valid. -/
theorem booleanSourceContextLookup
    (theory : ReconstructibleTheory) :
    {scope : Nat} →
    (context : K1pContext theory.signature scope) →
    (index : Fin scope) →
    sourceContextMeaning (booleanValiditySemanticAlgebra theory) context = true →
    sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
      (context.lookup index) = true
  | _, .empty, index, _ => Fin.elim0 index
  | _, .extend prior latest, ⟨0, bound⟩, contextValid => by
      change (sourceContextMeaning (booleanValiditySemanticAlgebra theory) prior &&
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) latest) = true
        at contextValid
      cases priorValue : sourceContextMeaning
          (booleanValiditySemanticAlgebra theory) prior <;>
        cases latestValue : sourceTypeMeaning
          (booleanValiditySemanticAlgebra theory) latest
      · rw [priorValue, latestValue] at contextValid
        exact Bool.noConfusion contextValid
      · rw [priorValue, latestValue] at contextValid
        exact Bool.noConfusion contextValid
      · rw [priorValue, latestValue] at contextValid
        exact Bool.noConfusion contextValid
      · rw [K1pContext.lookup]
        rw [booleanSourceTypeMeaning_rename theory
          (K1pRenaming.weaken _) latest]
        exact latestValue
  | _, .extend prior latest, ⟨position + 1, bound⟩, contextValid => by
      change (sourceContextMeaning (booleanValiditySemanticAlgebra theory) prior &&
        sourceTypeMeaning (booleanValiditySemanticAlgebra theory) latest) = true
        at contextValid
      cases priorValue : sourceContextMeaning
          (booleanValiditySemanticAlgebra theory) prior <;>
        cases latestValue : sourceTypeMeaning
          (booleanValiditySemanticAlgebra theory) latest
      · rw [priorValue, latestValue] at contextValid
        exact Bool.noConfusion contextValid
      · rw [priorValue, latestValue] at contextValid
        exact Bool.noConfusion contextValid
      · rw [priorValue, latestValue] at contextValid
        exact Bool.noConfusion contextValid
      · rw [K1pContext.lookup]
        rw [booleanSourceTypeMeaning_rename theory
          (K1pRenaming.weaken _) (prior.lookup
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩)]
        exact booleanSourceContextLookup theory prior
          ⟨position, Nat.lt_of_succ_lt_succ bound⟩ priorValue

namespace BooleanTyping

/-- Extract type validity when the received context is active. -/
def valid {context type : Bool} :
    BooleanTyping context type → context = true → type = true
  | .inactive _, contextValid => Bool.noConfusion contextValid
  | .active, _ => rfl

/-- Construct typing from the exact active-context obligation. -/
def ofActiveProof {context type : Bool}
    (typeValid : context = true → type = true) :
    BooleanTyping context type := by
  cases context with
  | false => exact .inactive type
  | true =>
      have valid := typeValid rfl
      cases type with
      | false => exact Bool.noConfusion valid
      | true => exact .active

end BooleanTyping

namespace BooleanTypeEquality

/-- Extract equality of the two retained Boolean types in an active
context. -/
def exact {context left right : Bool} :
    BooleanTypeEquality context left right → context = true → left = right
  | .inactive _ _, contextValid => Bool.noConfusion contextValid
  | .active _, _ => rfl

/-- Construct Boolean type equality from its active-context obligation. -/
def ofActiveProof {context left right : Bool}
    (same : context = true → left = right) :
    BooleanTypeEquality context left right := by
  cases context with
  | false => exact .inactive left right
  | true =>
      cases same rfl
      exact .active left

def symmetric {context left right : Bool} :
    BooleanTypeEquality context left right →
      BooleanTypeEquality context right left
  | .inactive _ _ => .inactive _ _
  | .active type => .active type

def transitive {context left middle right : Bool} :
    BooleanTypeEquality context left middle →
      BooleanTypeEquality context middle right →
        BooleanTypeEquality context left right
  | .inactive _ _, .inactive _ _ => .inactive _ _
  | .active type, .active _ => .active type

end BooleanTypeEquality

/-- Read the concrete typing witness from the generic source-satisfaction
interface. -/
def readBooleanSourceTyping
    (theory : ReconstructibleTheory)
    {scope : Nat}
    {context : K1pContext theory.signature scope}
    {term : K1pRawTerm theory.signature scope}
    {type : K1pRawType theory.signature scope}
    (witness : SourceJudgmentSatisfaction
      (booleanValidityInterpretation theory) (.hasType context term type)) :
    BooleanTyping
      (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type) := by
  change BooleanTyping
    (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type) at witness
  exact witness

/-- Return a concrete typing witness through the generic interface. -/
def writeBooleanSourceTyping
    (theory : ReconstructibleTheory)
    {scope : Nat}
    {context : K1pContext theory.signature scope}
    {term : K1pRawTerm theory.signature scope}
    {type : K1pRawType theory.signature scope}
    (witness : BooleanTyping
      (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type)) :
    SourceJudgmentSatisfaction
      (booleanValidityInterpretation theory) (.hasType context term type) := by
  change BooleanTyping
    (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type)
  exact witness

def readBooleanSourceTypeEquality
    (theory : ReconstructibleTheory)
    {scope : Nat}
    {context : K1pContext theory.signature scope}
    {left right : K1pRawType theory.signature scope}
    (witness : SourceJudgmentSatisfaction
      (booleanValidityInterpretation theory) (.equalType context left right)) :
    BooleanTypeEquality
      (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right) := by
  change BooleanTypeEquality
    (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right) at witness
  exact witness

def writeBooleanSourceTypeEquality
    (theory : ReconstructibleTheory)
    {scope : Nat}
    {context : K1pContext theory.signature scope}
    {left right : K1pRawType theory.signature scope}
    (witness : BooleanTypeEquality
      (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right)) :
    SourceJudgmentSatisfaction
      (booleanValidityInterpretation theory) (.equalType context left right) := by
  change BooleanTypeEquality
    (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right)
  exact witness

def readBooleanSourceTermEquality
    (theory : ReconstructibleTheory)
    {scope : Nat}
    {context : K1pContext theory.signature scope}
    {left right : K1pRawTerm theory.signature scope}
    {type : K1pRawType theory.signature scope}
    (witness : SourceJudgmentSatisfaction
      (booleanValidityInterpretation theory)
      (.equalTerm context left right type)) :
    BooleanTyping
      (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type) := by
  change BooleanTyping
    (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type) at witness
  exact witness

def writeBooleanSourceTermEquality
    (theory : ReconstructibleTheory)
    {scope : Nat}
    {context : K1pContext theory.signature scope}
    {left right : K1pRawTerm theory.signature scope}
    {type : K1pRawType theory.signature scope}
    (witness : BooleanTyping
      (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
      (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type)) :
    SourceJudgmentSatisfaction (booleanValidityInterpretation theory)
      (.equalTerm context left right type) := by
  change BooleanTyping
    (sourceContextMeaning (booleanValiditySemanticAlgebra theory) context)
    (sourceTypeMeaning (booleanValiditySemanticAlgebra theory) type)
  exact witness

/-- The exhaustive correction of all 60 source-rule shapes. Every branch
receives the exact ordered premise list calculated by its code. -/
def booleanValidityRuleSound
    (theory : ReconstructibleTheory) :
    (code : K1pRuleCode theory.signature) →
      K1pSourceRuleSatisfaction (booleanValidityInterpretation theory) code
  | .contextEmpty => fun premises => by
      cases premises
      exact ()
  | .contextExtend _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, _⟩⟩
      exact ()
  | .typeEmpty _ | .typeUnit _ => fun premises => by
      rcases premises with ⟨_, _⟩
      exact ()
  | .typePi _ _ _ | .typeSigma _ _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, _⟩⟩⟩
      exact ()
  | .typeSum _ _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, _⟩⟩⟩
      exact ()
  | .typeIdentity _ _ _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩
      exact ()
  | .typeRelation _ _ _ => fun premises => by
      let _ := premises
      exact ()
  | .polynomialConstant _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, _⟩⟩
      exact ()
  | .polynomialRecursive _ => fun premises => by
      rcases premises with ⟨_, _⟩
      exact ()
  | .polynomialSum _ _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, _⟩⟩⟩
      exact ()
  | .polynomialProduct _ _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, _⟩⟩⟩
      exact ()
  | .typeW _ _ => fun premises => by
      rcases premises with ⟨_, ⟨_, _⟩⟩
      exact ()
  | .variable context index => fun premises => by
      rcases premises with ⟨_, ⟨_, _⟩⟩
      apply writeBooleanSourceTyping theory
      exact BooleanTyping.ofActiveProof
        (booleanSourceContextLookup theory context index)
  | .emptyElim context result absurd => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨absurdTyping, _⟩⟩⟩
      let absurdTyping := readBooleanSourceTyping theory absurdTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have emptyValid := BooleanTyping.valid absurdTyping contextValid
      rw [booleanSourceTypeMeaning_empty] at emptyValid
      exact Bool.noConfusion emptyValid
  | .unitIntro context => fun premises => by
      rcases premises with ⟨_, ⟨_, _⟩⟩
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro _
      exact booleanSourceTypeMeaning_unit theory _
  | .unitElim context result case scrutinee => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨caseTyping, ⟨_, _⟩⟩⟩⟩
      exact writeBooleanSourceTyping theory
        (readBooleanSourceTyping theory caseTyping)
  | .abstraction context domain codomain body => fun premises => by
      rcases premises with
        ⟨_, ⟨_, ⟨_, ⟨_, ⟨bodyTyping, _⟩⟩⟩⟩⟩
      let bodyTyping := readBooleanSourceTyping theory bodyTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      cases domainValue : sourceTypeMeaning
        (booleanValiditySemanticAlgebra theory) domain with
      | false =>
          rw [booleanSourceTypeMeaning_pi, domainValue]
          cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
            codomain <;> rfl
      | true =>
          have extendedValid :
              sourceContextMeaning (booleanValiditySemanticAlgebra theory)
                (context.append domain) = true := by
            rw [booleanSourceContextMeaning_append, contextValid, domainValue]
            rfl
          have codomainValid := BooleanTyping.valid bodyTyping extendedValid
          rw [booleanSourceTypeMeaning_pi, domainValue, codomainValid]
          rfl
  | .application context domain codomain function argument => fun premises => by
      rcases premises with
        ⟨_, ⟨_, ⟨functionTyping, ⟨argumentTyping, _⟩⟩⟩⟩
      let functionTyping := readBooleanSourceTyping theory functionTyping
      let argumentTyping := readBooleanSourceTyping theory argumentTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have domainValid := BooleanTyping.valid argumentTyping contextValid
      have codomainValid := BooleanTyping.valid functionTyping contextValid
      rw [booleanSourceTypeMeaning_pi, domainValid] at codomainValid
      rw [booleanSourceTypeMeaning_instantiate]
      exact codomainValid
  | .sigmaPair context domain codomain first second => fun premises => by
      rcases premises with
        ⟨_, ⟨_, ⟨firstTyping, ⟨secondTyping, _⟩⟩⟩⟩
      let firstTyping := readBooleanSourceTyping theory firstTyping
      let secondTyping := readBooleanSourceTyping theory secondTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have domainValid := BooleanTyping.valid firstTyping contextValid
      have codomainValid := BooleanTyping.valid secondTyping contextValid
      rw [booleanSourceTypeMeaning_instantiate] at codomainValid
      rw [booleanSourceTypeMeaning_sigma, domainValid, codomainValid]
      rfl
  | .sigmaFirst context domain codomain pair => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨pairTyping, _⟩⟩⟩
      let pairTyping := readBooleanSourceTyping theory pairTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have pairValid := BooleanTyping.valid pairTyping contextValid
      rw [booleanSourceTypeMeaning_sigma] at pairValid
      cases domainValue : sourceTypeMeaning
          (booleanValiditySemanticAlgebra theory) domain <;>
        cases codomainValue : sourceTypeMeaning (booleanValiditySemanticAlgebra theory)
          codomain
      · rw [domainValue, codomainValue] at pairValid
        exact Bool.noConfusion pairValid
      · rw [domainValue, codomainValue] at pairValid
        exact Bool.noConfusion pairValid
      · rfl
      · rfl
  | .sigmaSecond context domain codomain pair => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨pairTyping, _⟩⟩⟩
      let pairTyping := readBooleanSourceTyping theory pairTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have pairValid := BooleanTyping.valid pairTyping contextValid
      rw [booleanSourceTypeMeaning_sigma] at pairValid
      rw [booleanSourceTypeMeaning_instantiate]
      cases domainValue : sourceTypeMeaning
          (booleanValiditySemanticAlgebra theory) domain <;>
        cases codomainValue : sourceTypeMeaning
          (booleanValiditySemanticAlgebra theory) codomain
      · rw [domainValue, codomainValue] at pairValid
        exact Bool.noConfusion pairValid
      · rw [domainValue, codomainValue] at pairValid
      · rw [domainValue, codomainValue] at pairValid
        exact Bool.noConfusion pairValid
      · rfl
  | .sumLeft context left right value => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, ⟨valueTyping, _⟩⟩⟩⟩
      let valueTyping := readBooleanSourceTyping theory valueTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have leftValid := BooleanTyping.valid valueTyping contextValid
      rw [booleanSourceTypeMeaning_sum, leftValid]
      cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right <;> rfl
  | .sumRight context left right value => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, ⟨valueTyping, _⟩⟩⟩⟩
      let valueTyping := readBooleanSourceTyping theory valueTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have rightValid := BooleanTyping.valid valueTyping contextValid
      rw [booleanSourceTypeMeaning_sum, rightValid]
      cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left <;> rfl
  | .sumElim context left right result scrutinee leftCase rightCase =>
      fun premises => by
        rcases premises with
          ⟨_, ⟨_, ⟨_, ⟨scrutineeTyping,
            ⟨leftTyping, ⟨rightTyping, _⟩⟩⟩⟩⟩⟩
        let scrutineeTyping := readBooleanSourceTyping theory scrutineeTyping
        let leftTyping := readBooleanSourceTyping theory leftTyping
        let rightTyping := readBooleanSourceTyping theory rightTyping
        apply writeBooleanSourceTyping theory
        apply BooleanTyping.ofActiveProof
        intro contextValid
        have sumValid := BooleanTyping.valid scrutineeTyping contextValid
        cases leftValue : sourceTypeMeaning
            (booleanValiditySemanticAlgebra theory) left <;>
          cases rightValue : sourceTypeMeaning
            (booleanValiditySemanticAlgebra theory) right
        · rw [booleanSourceTypeMeaning_sum, leftValue, rightValue] at sumValid
          exact Bool.noConfusion sumValid
        · have branchContext : sourceContextMeaning
              (booleanValiditySemanticAlgebra theory)
              (context.append right) = true := by
            rw [booleanSourceContextMeaning_append, contextValid, rightValue]
            rfl
          have resultValid := BooleanTyping.valid rightTyping branchContext
          rw [booleanSourceTypeMeaning_rename] at resultValid
          exact resultValid
        · have branchContext : sourceContextMeaning
              (booleanValiditySemanticAlgebra theory)
              (context.append left) = true := by
            rw [booleanSourceContextMeaning_append, contextValid, leftValue]
            rfl
          have resultValid := BooleanTyping.valid leftTyping branchContext
          rw [booleanSourceTypeMeaning_rename] at resultValid
          exact resultValid
        · have branchContext : sourceContextMeaning
              (booleanValiditySemanticAlgebra theory)
              (context.append left) = true := by
            rw [booleanSourceContextMeaning_append, contextValid, leftValue]
            rfl
          have resultValid := BooleanTyping.valid leftTyping branchContext
          rw [booleanSourceTypeMeaning_rename] at resultValid
          exact resultValid
  | .refl context type value => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, ⟨valueTyping, _⟩⟩⟩⟩
      apply writeBooleanSourceTyping theory
      simpa only [booleanSourceTypeMeaning_identity] using
        (readBooleanSourceTyping theory valueTyping)
  | .identityElim context domain left right proof motive reflexiveCase =>
      fun premises => by
        rcases premises with
          ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_,
            ⟨reflexiveTyping, _⟩⟩⟩⟩⟩⟩⟩⟩
        let reflexiveTyping := readBooleanSourceTyping theory reflexiveTyping
        apply writeBooleanSourceTyping theory
        apply BooleanTyping.ofActiveProof
        intro contextValid
        have motiveValid := BooleanTyping.valid reflexiveTyping contextValid
        rw [K1pRuleSupport.identityReflexiveType,
          booleanSourceTypeMeaning_instantiateTwo] at motiveValid
        rw [K1pRuleSupport.identityResultType,
          booleanSourceTypeMeaning_instantiateTwo]
        exact motiveValid
  | .wSup context code layer => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, ⟨layerTyping, _⟩⟩⟩⟩
      let layerTyping := readBooleanSourceTyping theory layerTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have layerValid := BooleanTyping.valid layerTyping contextValid
      rw [booleanSourcePolynomialAction, booleanSourceTypeMeaning_w,
        BooleanPolynomial.action_leastFixedPoint] at layerValid
      rw [booleanSourceTypeMeaning_w]
      exact layerValid
  | .polynomialMap context code source target function layer =>
      fun premises => by
        rcases premises with
          ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨functionTyping,
            ⟨layerTyping, _⟩⟩⟩⟩⟩⟩⟩
        let functionTyping := readBooleanSourceTyping theory functionTyping
        let layerTyping := readBooleanSourceTyping theory layerTyping
        apply writeBooleanSourceTyping theory
        apply BooleanTyping.ofActiveProof
        intro contextValid
        have layerValid := BooleanTyping.valid layerTyping contextValid
        rw [booleanSourcePolynomialAction] at layerValid
        have sourceTarget :
            sourceTypeMeaning (booleanValiditySemanticAlgebra theory) source = true →
              sourceTypeMeaning (booleanValiditySemanticAlgebra theory) target = true := by
          intro sourceValid
          have functionValid := BooleanTyping.valid functionTyping contextValid
          rw [booleanSourceTypeMeaning_pi, sourceValid,
            booleanSourceTypeMeaning_rename] at functionValid
          exact functionValid
        rw [booleanSourcePolynomialAction]
        exact BooleanPolynomial.action_mono
          (sourcePolynomialMeaning (booleanValiditySemanticAlgebra theory) code)
          sourceTarget layerValid
  | .wRec context code result step tree => fun premises => by
      rcases premises with
        ⟨_, ⟨_, ⟨_, ⟨stepTyping, ⟨treeTyping, _⟩⟩⟩⟩⟩
      let stepTyping := readBooleanSourceTyping theory stepTyping
      let treeTyping := readBooleanSourceTyping theory treeTyping
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      cases resultValue : sourceTypeMeaning
        (booleanValiditySemanticAlgebra theory) result with
      | true => rfl
      | false =>
          have treeValid := BooleanTyping.valid treeTyping contextValid
          rw [booleanSourceTypeMeaning_w] at treeValid
          change (sourcePolynomialMeaning
            (booleanValiditySemanticAlgebra theory) code).atFalse = true
            at treeValid
          have stepValid := BooleanTyping.valid stepTyping contextValid
          rw [booleanSourceTypeMeaning_pi, booleanSourcePolynomialAction,
            booleanSourceTypeMeaning_rename, resultValue] at stepValid
          change ((!((sourcePolynomialMeaning
            (booleanValiditySemanticAlgebra theory) code).atFalse)) ||
              false) = true at stepValid
          rw [treeValid] at stepValid
          exact Bool.noConfusion stepValid
  | .typeReflexivity context type => fun premises => by
      rcases premises with ⟨_, _⟩
      apply writeBooleanSourceTypeEquality theory
      exact BooleanTypeEquality.ofActiveProof (fun _ => rfl)
  | .typeSymmetry context left right => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨same, _⟩⟩⟩
      apply writeBooleanSourceTypeEquality theory
      exact BooleanTypeEquality.symmetric
        (readBooleanSourceTypeEquality theory same)
  | .typeTransitivity context left middle right => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨leftMiddle, ⟨middleRight, _⟩⟩⟩⟩
      apply writeBooleanSourceTypeEquality theory
      exact BooleanTypeEquality.transitive
        (readBooleanSourceTypeEquality theory leftMiddle)
        (readBooleanSourceTypeEquality theory middleRight)
  | .termReflexivity context term type => fun premises => by
      rcases premises with ⟨typing, _⟩
      exact writeBooleanSourceTermEquality theory
        (readBooleanSourceTyping theory typing)
  | .termSymmetry context left right type => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨same, _⟩⟩⟩
      exact writeBooleanSourceTermEquality theory
        (readBooleanSourceTermEquality theory same)
  | .termTransitivity context left middle right type => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨leftMiddle, ⟨_, _⟩⟩⟩⟩
      exact writeBooleanSourceTermEquality theory
        (readBooleanSourceTermEquality theory leftMiddle)
  | .conversion context term source target => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨termTyping, ⟨sameType, _⟩⟩⟩⟩
      let termTyping := readBooleanSourceTyping theory termTyping
      let sameType := readBooleanSourceTypeEquality theory sameType
      apply writeBooleanSourceTyping theory
      apply BooleanTyping.ofActiveProof
      intro contextValid
      have sourceValid := BooleanTyping.valid termTyping contextValid
      have typeExact := BooleanTypeEquality.exact sameType contextValid
      rw [← typeExact]
      exact sourceValid
  | .typeSigmaCongruence context domain left right => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨same, _⟩⟩⟩
      let same := readBooleanSourceTypeEquality theory same
      apply writeBooleanSourceTypeEquality theory
      apply BooleanTypeEquality.ofActiveProof
      intro contextValid
      cases domainValue : sourceTypeMeaning
        (booleanValiditySemanticAlgebra theory) domain with
      | false =>
          rw [booleanSourceTypeMeaning_sigma, booleanSourceTypeMeaning_sigma,
            domainValue]
          cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left <;>
            cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right <;>
            rfl
      | true =>
          have extendedValid : sourceContextMeaning
              (booleanValiditySemanticAlgebra theory)
              (context.append domain) = true := by
            rw [booleanSourceContextMeaning_append, contextValid, domainValue]
            rfl
          have exact := BooleanTypeEquality.exact same extendedValid
          rw [booleanSourceTypeMeaning_sigma, booleanSourceTypeMeaning_sigma,
            domainValue, exact]
  | .sigmaPairCongruence _ _ _ _ _ _
  | .piAbstractionCongruence _ _ _ _ _
  | .piApplicationCongruence _ _ _ _ _ _
  | .sumLeftCongruence _ _ _ _ _
  | .sumRightCongruence _ _ _ _ _
  | .nondependentApplicationArgumentCongruence _ _ _ _ _ _ =>
      fun premises => by
        rcases premises with ⟨firstTyping, _⟩
        exact writeBooleanSourceTermEquality theory
          (readBooleanSourceTyping theory firstTyping)
  | .typePiCongruence context domain left right => fun premises => by
      rcases premises with ⟨_, ⟨_, ⟨_, ⟨same, _⟩⟩⟩⟩
      let same := readBooleanSourceTypeEquality theory same
      apply writeBooleanSourceTypeEquality theory
      apply BooleanTypeEquality.ofActiveProof
      intro contextValid
      cases domainValue : sourceTypeMeaning
        (booleanValiditySemanticAlgebra theory) domain with
      | false =>
          rw [booleanSourceTypeMeaning_pi, booleanSourceTypeMeaning_pi,
            domainValue]
          cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory) left <;>
            cases sourceTypeMeaning (booleanValiditySemanticAlgebra theory) right <;>
            rfl
      | true =>
          have extendedValid : sourceContextMeaning
              (booleanValiditySemanticAlgebra theory)
              (context.append domain) = true := by
            rw [booleanSourceContextMeaning_append, contextValid, domainValue]
            rfl
          have exact := BooleanTypeEquality.exact same extendedValid
          rw [booleanSourceTypeMeaning_pi, booleanSourceTypeMeaning_pi,
            domainValue, exact]
  | .betaUnit _ _ _
  | .betaPi _ _ _ _ _
  | .betaPiTypedEndpoints _ _ _ _ _
  | .betaSigmaFirst _ _ _ _ _
  | .betaSigmaSecond _ _ _ _ _
  | .betaSumLeft _ _ _ _ _ _ _
  | .betaSumRight _ _ _ _ _ _ _
  | .betaIdentity _ _ _ _ _
  | .betaW _ _ _ _ _
  | .betaPolynomialMapConstant _ _ _ _ _ _
  | .betaPolynomialMapRecursive _ _ _ _ _
  | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | .betaPolynomialMapSumRight _ _ _ _ _ _ _
  | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
      fun premises => by
        rcases premises with ⟨firstTyping, _⟩
        exact writeBooleanSourceTermEquality theory
          (readBooleanSourceTyping theory firstTyping)

/-- Published concrete source model. -/
@[reducible, noinline] def booleanValiditySourceModel
    (theory : ReconstructibleTheory) : K1pSourceModel theory where
  interpretation := booleanValidityInterpretation theory
  ruleSound := fun rule => booleanValidityRuleSound theory rule.1

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.action
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.constant
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.recursive
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.sum
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.product
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.leastFixedPoint
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.action_leastFixedPoint
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanPolynomial.action_mono
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanValiditySemanticAlgebra
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.BooleanTypeEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanValidityInterpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanSourceTypeMeaning_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanSourceTypeMeaning_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanSourcePolynomialAction
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanSourceContextLookup
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanValidityRuleSound
#print axioms ConstitutiveSearch.TheoryReconstruction.booleanValiditySourceModel
/- AXIOM_AUDIT_END -/
