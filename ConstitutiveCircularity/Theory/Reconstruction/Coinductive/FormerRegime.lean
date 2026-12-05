import ConstitutiveCircularity.Foundation.PositiveGrammar
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Signature

/-!
# Exact former inventory of `K₁∞`

The enumeration repeats all 29 `K₁ᵖ` formers structurally and adds exactly
`ν`, `out` and canonical coiteration.  The finite family of coinductive
symbols is carried only by those three constructors.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

inductive K1InfinityFormerCode
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) : Type
  | typeEmpty
  | typeUnit
  | typePi
  | typeSigma
  | typeSum
  | typeIdentity
  | typeRelation (symbol : Fin base.signature.relationCount)
  | typeW
  | typeNu (symbol : Fin signature.coalgebraCount)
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
  | termOut (symbol : Fin signature.coalgebraCount)
  | termCoiter (symbol : Fin signature.coalgebraCount)
  | polynomialConstant
  | polynomialRecursive
  | polynomialSum
  | polynomialProduct
  deriving DecidableEq

namespace K1InfinityFormerCode

private def plain (sort : K1pSort) : BoundInput :=
  ⟨sort, 0⟩

private def under (binders : Nat) (sort : K1pSort) : BoundInput :=
  ⟨sort, binders⟩

/-- Exact ordered binding profile of every inherited and coinductive former. -/
def profile
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} :
    K1InfinityFormerCode signature → BindingProfile
  | .typeEmpty | .typeUnit | .typeNu _ => ⟨[], .type⟩
  | .typePi | .typeSigma =>
      ⟨[plain .type, under 1 .type], .type⟩
  | .typeSum => ⟨[plain .type, plain .type], .type⟩
  | .typeIdentity =>
      ⟨[plain .type, plain .term, plain .term], .type⟩
  | .typeRelation symbol =>
      ⟨K1pFormerCode.relationInputs
        (base.signature.relationArity symbol), .type⟩
  | .typeW => ⟨[plain .polynomial], .type⟩
  | .termVariable | .termUnit => ⟨[], .term⟩
  | .termEmptyElim => ⟨[plain .type, plain .term], .term⟩
  | .termUnitElim =>
      ⟨[plain .type, plain .term, plain .term], .term⟩
  | .termAbstraction =>
      ⟨[plain .type, under 1 .term], .term⟩
  | .termApplication | .termPair =>
      ⟨[plain .term, plain .term], .term⟩
  | .termFirst | .termSecond | .termOut _ =>
      ⟨[plain .term], .term⟩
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
      ⟨[plain .polynomial, plain .type, plain .term, plain .term], .term⟩
  | .termCoiter _ =>
      ⟨[plain .type, plain .term, plain .term], .term⟩
  | .polynomialConstant => ⟨[plain .type], .polynomial⟩
  | .polynomialRecursive => ⟨[], .polynomial⟩
  | .polynomialSum =>
      ⟨[plain .polynomial, plain .polynomial], .polynomial⟩
  | .polynomialProduct =>
      ⟨[plain .type, under 1 .polynomial], .polynomial⟩

def positiveGrammar
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) : PositiveGrammar where
  SortCode := K1pSort
  FormerCode := K1InfinityFormerCode signature
  arity former := ⟨former.profile.inputs.map BoundInput.sort⟩
  output former := former.profile.output

/-- Structural injection of the exact inherited former authority. -/
def ofK1p
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base) :
    K1pFormerCode base.signature → K1InfinityFormerCode signature
  | .typeEmpty => .typeEmpty
  | .typeUnit => .typeUnit
  | .typePi => .typePi
  | .typeSigma => .typeSigma
  | .typeSum => .typeSum
  | .typeIdentity => .typeIdentity
  | .typeRelation symbol => .typeRelation symbol
  | .typeW => .typeW
  | .termVariable => .termVariable
  | .termEmptyElim => .termEmptyElim
  | .termUnit => .termUnit
  | .termUnitElim => .termUnitElim
  | .termAbstraction => .termAbstraction
  | .termApplication => .termApplication
  | .termPair => .termPair
  | .termFirst => .termFirst
  | .termSecond => .termSecond
  | .termLeft => .termLeft
  | .termRight => .termRight
  | .termSumElim => .termSumElim
  | .termRefl => .termRefl
  | .termIdentityElim => .termIdentityElim
  | .termWSup => .termWSup
  | .termPolynomialMap => .termPolynomialMap
  | .termWRec => .termWRec
  | .polynomialConstant => .polynomialConstant
  | .polynomialRecursive => .polynomialRecursive
  | .polynomialSum => .polynomialSum
  | .polynomialProduct => .polynomialProduct

/-- Total positive classification of the image of the inherited authority. -/
def toK1p?
    {base : ReconstructibleTheory}
    {signature : K1InfinitySignature base} :
    K1InfinityFormerCode signature → Option (K1pFormerCode base.signature)
  | .typeEmpty => some .typeEmpty
  | .typeUnit => some .typeUnit
  | .typePi => some .typePi
  | .typeSigma => some .typeSigma
  | .typeSum => some .typeSum
  | .typeIdentity => some .typeIdentity
  | .typeRelation symbol => some (.typeRelation symbol)
  | .typeW => some .typeW
  | .typeNu _ => none
  | .termVariable => some .termVariable
  | .termEmptyElim => some .termEmptyElim
  | .termUnit => some .termUnit
  | .termUnitElim => some .termUnitElim
  | .termAbstraction => some .termAbstraction
  | .termApplication => some .termApplication
  | .termPair => some .termPair
  | .termFirst => some .termFirst
  | .termSecond => some .termSecond
  | .termLeft => some .termLeft
  | .termRight => some .termRight
  | .termSumElim => some .termSumElim
  | .termRefl => some .termRefl
  | .termIdentityElim => some .termIdentityElim
  | .termWSup => some .termWSup
  | .termPolynomialMap => some .termPolynomialMap
  | .termWRec => some .termWRec
  | .termOut _ | .termCoiter _ => none
  | .polynomialConstant => some .polynomialConstant
  | .polynomialRecursive => some .polynomialRecursive
  | .polynomialSum => some .polynomialSum
  | .polynomialProduct => some .polynomialProduct

@[simp] theorem toK1p_ofK1p
    {base : ReconstructibleTheory}
    (signature : K1InfinitySignature base)
    (former : K1pFormerCode base.signature) :
    toK1p? (ofK1p signature former) = some former := by
  cases former <;> rfl

end K1InfinityFormerCode
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormerCode
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormerCode.profile
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormerCode.positiveGrammar
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormerCode.ofK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormerCode.toK1p?
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormerCode.toK1p_ofK1p
/- AXIOM_AUDIT_END -/
