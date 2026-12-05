import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.FormerRegime
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.ObjectSort

/-!
# Exact formers of the constituted coinductive `K1Infinity` target

Every syntax former retains its exact output scope.  The only atom absent from
the recursive premises of the upstream syntax is a variable index; relation
symbols are already retained by `K1InfinityFormerCode.typeRelation`.  Context formers
are added positively instead of reconstructing contexts from a downstream
list representation.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Non-recursive atom retained by an exact syntax former. -/
def K1InfinityFormerAtom
    (signature : K1InfinityObjectSignature)
    (scope : Nat) : K1InfinityFormerCode signature.extension → Type
  | .termVariable => Fin scope
  | .typeEmpty | .typeUnit | .typePi | .typeSigma | .typeSum
  | .typeIdentity | .typeRelation _ | .typeW | .typeNu _ | .termEmptyElim
  | .termUnit | .termAbstraction | .termApplication | .termPair
  | .termUnitElim
  | .termFirst | .termSecond | .termLeft | .termRight | .termSumElim
  | .termRefl | .termIdentityElim | .termWSup | .termPolynomialMap
  | .termWRec | .termOut _ | .termCoiter _
  | .polynomialConstant | .polynomialRecursive
  | .polynomialSum | .polynomialProduct => Unit

/-- Closed exact former enumeration for contexts and intrinsically scoped
syntax.  No caller supplies an input list or output sort. -/
inductive K1InfinityObjectFormer (signature : K1InfinityObjectSignature) : Type
  | contextEmpty
  | contextExtend (scope : Nat)
  | syntax (scope : Nat) (former : K1InfinityFormerCode signature.extension)
      (atom : K1InfinityFormerAtom signature scope former)

namespace K1InfinityObjectFormer

/-- Scope one bound input exactly where its binding profile requires it. -/
def boundSort (scope : Nat) (input : BoundInput) : K1InfinityObjectSort :=
  K1InfinityObjectSort.atScope (scope + input.binders) input.sort

/-- Exact alternating object sorts received by a relation former. -/
def relationInputs (scope : Nat) : Nat → List K1InfinityObjectSort
  | 0 => []
  | arity + 1 =>
      .type scope :: .term scope :: relationInputs scope arity

/-- Ordered input sorts calculated from the closed former code. -/
def inputs {signature : K1InfinityObjectSignature} :
    K1InfinityObjectFormer signature → List K1InfinityObjectSort
  | .contextEmpty => []
  | .contextExtend scope => [.context scope, .type scope]
  | .syntax scope former _ =>
      former.profile.inputs.map (boundSort scope)

/-- Exact output sort calculated from the closed former code. -/
def output {signature : K1InfinityObjectSignature} :
    K1InfinityObjectFormer signature → K1InfinityObjectSort
  | .contextEmpty => .context 0
  | .contextExtend scope => .context (scope + 1)
  | .syntax scope former _ =>
      K1InfinityObjectSort.atScope scope former.profile.output

@[simp] theorem inputs_contextEmpty
    {signature : K1InfinityObjectSignature} :
    inputs (.contextEmpty : K1InfinityObjectFormer signature) = [] :=
  rfl

@[simp] theorem inputs_contextExtend
    {signature : K1InfinityObjectSignature} (scope : Nat) :
    inputs (.contextExtend scope : K1InfinityObjectFormer signature) =
      [.context scope, .type scope] :=
  rfl

@[simp] theorem inputs_syntax
    {signature : K1InfinityObjectSignature}
    (scope : Nat) (former : K1InfinityFormerCode signature.extension)
    (atom : K1InfinityFormerAtom signature scope former) :
    inputs (.syntax scope former atom) =
      former.profile.inputs.map (boundSort scope) :=
  rfl

/-- Scoping the upstream relation profile yields exactly the alternating
object-sort family used by the target grammar. -/
theorem relationInputs_exact (scope : Nat) :
    (arity : Nat) →
      (K1pFormerCode.relationInputs arity).map (boundSort scope) =
        relationInputs scope arity
  | 0 => rfl
  | arity + 1 => by
      change .type scope :: .term scope ::
          (K1pFormerCode.relationInputs arity).map (boundSort scope) =
        .type scope :: .term scope :: relationInputs scope arity
      rw [relationInputs_exact scope arity]

@[simp] theorem inputs_typeRelation
    {signature : K1InfinityObjectSignature}
    (scope : Nat) (symbol : Fin signature.base.signature.relationCount) :
    inputs (.syntax scope (.typeRelation symbol) ()) =
      relationInputs scope (signature.base.signature.relationArity symbol) :=
  relationInputs_exact scope (signature.base.signature.relationArity symbol)

@[simp] theorem output_contextEmpty
    {signature : K1InfinityObjectSignature} :
    output (.contextEmpty : K1InfinityObjectFormer signature) = .context 0 :=
  rfl

@[simp] theorem output_contextExtend
    {signature : K1InfinityObjectSignature} (scope : Nat) :
    output (.contextExtend scope : K1InfinityObjectFormer signature) =
      .context (scope + 1) :=
  rfl

@[simp] theorem output_syntax
    {signature : K1InfinityObjectSignature}
    (scope : Nat) (former : K1InfinityFormerCode signature.extension)
    (atom : K1InfinityFormerAtom signature scope former) :
    output (.syntax scope former atom) =
      K1InfinityObjectSort.atScope scope former.profile.output :=
  rfl

end K1InfinityObjectFormer
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityFormerAtom
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.boundSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.relationInputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.inputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.output
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.inputs_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.inputs_contextExtend
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.inputs_syntax
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.inputs_typeRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.relationInputs_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.output_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.output_contextExtend
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityObjectFormer.output_syntax
/- AXIOM_AUDIT_END -/
