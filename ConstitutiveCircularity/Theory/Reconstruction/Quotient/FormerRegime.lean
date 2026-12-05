import ConstitutiveCircularity.Foundation.PositiveGrammar
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Signature

/-!
# Positively enumerated formers of `K1q`

The regime repeats every `K1p` former structurally and adds exactly one type
former and five term formers for effective quotients.  Its profiles are a
finite positive authority; no ambient predicate can admit another former.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

/-- Exact former enumeration for the quotient extension. -/
inductive K1qFormerCode
    {base : ReconstructibleTheory}
    (signature : K1qSignature base) : Type
  | typeEmpty
  | typeUnit
  | typePi
  | typeSigma
  | typeSum
  | typeIdentity
  | typeRelation (symbol : Fin base.signature.relationCount)
  | typeW
  | typeQuotient (symbol : Fin signature.presentationCount)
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
  | termQuotientClass (symbol : Fin signature.presentationCount)
  | termQuotientLift (symbol : Fin signature.presentationCount)
  | termQuotientRead (symbol : Fin signature.presentationCount)
  | termQuotientElim (symbol : Fin signature.presentationCount)
  | termQuotientRelated (symbol : Fin signature.presentationCount)
  | polynomialConstant
  | polynomialRecursive
  | polynomialSum
  | polynomialProduct
  deriving DecidableEq

namespace K1qFormerCode

private def plain (sort : K1pSort) : BoundInput :=
  ⟨sort, 0⟩

private def under (binders : Nat) (sort : K1pSort) : BoundInput :=
  ⟨sort, binders⟩

/-- Exact ordered binding profile of every quotient former. -/
def profile
    {base : ReconstructibleTheory}
    {signature : K1qSignature base} :
    K1qFormerCode signature → BindingProfile
  | .typeEmpty | .typeUnit | .typeQuotient _ =>
      ⟨[], .type⟩
  | .typePi | .typeSigma =>
      ⟨[plain .type, under 1 .type], .type⟩
  | .typeSum =>
      ⟨[plain .type, plain .type], .type⟩
  | .typeIdentity =>
      ⟨[plain .type, plain .term, plain .term], .type⟩
  | .typeRelation symbol =>
      ⟨K1pFormerCode.relationInputs
        (base.signature.relationArity symbol), .type⟩
  | .typeW =>
      ⟨[plain .polynomial], .type⟩
  | .termVariable | .termUnit =>
      ⟨[], .term⟩
  | .termUnitElim =>
      ⟨[plain .type, plain .term, plain .term], .term⟩
  | .termEmptyElim =>
      ⟨[plain .type, plain .term], .term⟩
  | .termAbstraction =>
      ⟨[plain .type, under 1 .term], .term⟩
  | .termApplication | .termPair =>
      ⟨[plain .term, plain .term], .term⟩
  | .termFirst | .termSecond
  | .termQuotientClass _ | .termQuotientLift _ | .termQuotientRead _ =>
      ⟨[plain .term], .term⟩
  | .termLeft | .termRight =>
      ⟨[plain .type, plain .term], .term⟩
  | .termSumElim =>
      ⟨[plain .type, plain .term, under 1 .term, under 1 .term], .term⟩
  | .termRefl =>
      ⟨[plain .term], .term⟩
  | .termIdentityElim =>
      ⟨[under 2 .type, plain .term, plain .term,
        plain .term, plain .term], .term⟩
  | .termWSup =>
      ⟨[plain .polynomial, plain .term], .term⟩
  | .termPolynomialMap =>
      ⟨[plain .polynomial, plain .type, plain .type,
        plain .term, plain .term], .term⟩
  | .termWRec =>
      ⟨[plain .polynomial, plain .type, plain .term, plain .term], .term⟩
  | .termQuotientElim _ =>
      ⟨[plain .type, plain .term, plain .term, plain .term], .term⟩
  | .termQuotientRelated _ =>
      ⟨[plain .term, plain .term, plain .term], .term⟩
  | .polynomialConstant =>
      ⟨[plain .type], .polynomial⟩
  | .polynomialRecursive =>
      ⟨[], .polynomial⟩
  | .polynomialSum =>
      ⟨[plain .polynomial, plain .polynomial], .polynomial⟩
  | .polynomialProduct =>
      ⟨[plain .type, under 1 .polynomial], .polynomial⟩

/-- Positive grammar obtained by forgetting only binding depths. -/
def positiveGrammar
    {base : ReconstructibleTheory}
    (signature : K1qSignature base) : PositiveGrammar where
  SortCode := K1pSort
  FormerCode := K1qFormerCode signature
  arity former := ⟨(former.profile.inputs.map BoundInput.sort)⟩
  output former := former.profile.output

end K1qFormerCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qFormerCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qFormerCode.profile
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qFormerCode.positiveGrammar
/- AXIOM_AUDIT_END -/
