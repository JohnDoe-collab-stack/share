import ConstitutiveCircularity.Foundation.PositiveGrammar
import ConstitutiveCircularity.Theory.Reconstruction.BindingSignature

/-!
# Positively enumerated formers of `K1p`

The former regime is an inductive enumeration, not an ambient predicate.  Its
binding profile is calculated for every code and is also exposed as a positive
grammar after forgetting binding depths.  The latter is the exact dependency
from P8 back to the generic mechanism extracted in P7.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- Every type, term and polynomial former of the first reconstructible
strictly-positive fragment. -/
inductive K1pFormerCode (signature : K1pBindingSignature) : Type
  | typeEmpty
  | typeUnit
  | typePi
  | typeSigma
  | typeSum
  | typeIdentity
  | typeRelation (symbol : Fin signature.relationCount)
  | typeW
  | termVariable
  | termEmptyElim
  | termUnit
  | termUnitElim
  | termAbstraction
  | termApplication
  | termPair
  | termFirst
  | termSecond
  | termLeft
  | termRight
  | termSumElim
  | termRefl
  | termIdentityElim
  | termWSup
  | termPolynomialMap
  | termWRec
  | polynomialConstant
  | polynomialRecursive
  | polynomialSum
  | polynomialProduct
  deriving DecidableEq

namespace K1pFormerCode

private def plain (sort : K1pSort) : BoundInput :=
  ⟨sort, 0⟩

private def under (binders : Nat) (sort : K1pSort) : BoundInput :=
  ⟨sort, binders⟩

/-- Ordered type/term inputs of a primitive relation.  This helper is public
because the exact scoped object grammar must refine the same authority rather
than rebuild a competing arity.  Each argument is received together with the
type that authorizes its term. -/
def relationInputs : Nat → List BoundInput
  | 0 => []
  | arity + 1 => plain .type :: plain .term :: relationInputs arity

/-- Exact ordered binding profile calculated from a former code. -/
def profile {signature : K1pBindingSignature} :
    K1pFormerCode signature → BindingProfile
  | .typeEmpty | .typeUnit => ⟨[], .type⟩
  | .typePi | .typeSigma =>
      ⟨[plain .type, under 1 .type], .type⟩
  | .typeSum => ⟨[plain .type, plain .type], .type⟩
  | .typeIdentity =>
      ⟨[plain .type, plain .term, plain .term], .type⟩
  | .typeRelation symbol =>
      ⟨relationInputs (signature.relationArity symbol), .type⟩
  | .typeW => ⟨[plain .polynomial], .type⟩
  | .termVariable => ⟨[], .term⟩
  | .termEmptyElim => ⟨[plain .type, plain .term], .term⟩
  | .termUnit => ⟨[], .term⟩
  | .termUnitElim =>
      ⟨[plain .type, plain .term, plain .term], .term⟩
  | .termAbstraction =>
      ⟨[plain .type, under 1 .term], .term⟩
  | .termApplication | .termPair =>
      ⟨[plain .term, plain .term], .term⟩
  | .termFirst | .termSecond => ⟨[plain .term], .term⟩
  | .termLeft | .termRight =>
      ⟨[plain .type, plain .term], .term⟩
  | .termSumElim =>
      ⟨[plain .type, plain .term, under 1 .term, under 1 .term], .term⟩
  | .termRefl => ⟨[plain .term], .term⟩
  | .termIdentityElim =>
      ⟨[under 2 .type, plain .term, plain .term,
        plain .term, plain .term], .term⟩
  | .termWSup => ⟨[plain .polynomial, plain .term], .term⟩
  | .termPolynomialMap =>
      ⟨[plain .polynomial, plain .type, plain .type,
        plain .term, plain .term], .term⟩
  | .termWRec =>
      ⟨[plain .polynomial, plain .type,
        plain .term, plain .term], .term⟩
  | .polynomialConstant => ⟨[plain .type], .polynomial⟩
  | .polynomialRecursive => ⟨[], .polynomial⟩
  | .polynomialSum =>
      ⟨[plain .polynomial, plain .polynomial], .polynomial⟩
  | .polynomialProduct =>
      ⟨[plain .type, under 1 .polynomial], .polynomial⟩

/-- Forget only binding depths, retaining the exact ordered categories as the
finite arity consumed by the generic positive grammar. -/
def positiveGrammar (signature : K1pBindingSignature) : PositiveGrammar where
  SortCode := K1pSort
  FormerCode := K1pFormerCode signature
  arity former := ⟨(former.profile.inputs.map BoundInput.sort)⟩
  output former := former.profile.output

end K1pFormerCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pFormerCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pFormerCode.relationInputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pFormerCode.profile
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pFormerCode.positiveGrammar
/- AXIOM_AUDIT_END -/
