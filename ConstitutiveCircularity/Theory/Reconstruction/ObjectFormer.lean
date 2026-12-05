import ConstitutiveCircularity.Theory.Reconstruction.FormerRegime
import ConstitutiveCircularity.Theory.Reconstruction.ObjectSort

/-!
# Exact formers of the constituted `K1p` target

Every syntax former retains its exact output scope.  The only atom absent from
the recursive premises of the upstream syntax is a variable index; relation
symbols are already retained by `K1pFormerCode.typeRelation`.  Context formers
are added positively instead of reconstructing contexts from a downstream
list representation.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Non-recursive atom retained by an exact syntax former. -/
def K1pFormerAtom
    (signature : K1pBindingSignature)
    (scope : Nat) : K1pFormerCode signature → Type
  | .termVariable => Fin scope
  | .typeEmpty | .typeUnit | .typePi | .typeSigma | .typeSum
  | .typeIdentity | .typeRelation _ | .typeW | .termEmptyElim
  | .termUnit | .termUnitElim | .termAbstraction | .termApplication | .termPair
  | .termFirst | .termSecond | .termLeft | .termRight | .termSumElim
  | .termRefl | .termIdentityElim | .termWSup | .termPolynomialMap
  | .termWRec | .polynomialConstant | .polynomialRecursive
  | .polynomialSum | .polynomialProduct => Unit

/-- Closed exact former enumeration for contexts and intrinsically scoped
syntax.  No caller supplies an input list or output sort. -/
inductive K1pObjectFormer (signature : K1pBindingSignature) : Type
  | contextEmpty
  | contextExtend (scope : Nat)
  | syntax (scope : Nat) (former : K1pFormerCode signature)
      (atom : K1pFormerAtom signature scope former)

namespace K1pObjectFormer

/-- Scope one bound input exactly where its binding profile requires it. -/
def boundSort (scope : Nat) (input : BoundInput) : K1pObjectSort :=
  K1pObjectSort.atScope (scope + input.binders) input.sort

/-- Exact alternating object sorts received by a relation former. -/
def relationInputs (scope : Nat) : Nat → List K1pObjectSort
  | 0 => []
  | arity + 1 =>
      .type scope :: .term scope :: relationInputs scope arity

/-- Ordered input sorts calculated from the closed former code. -/
def inputs {signature : K1pBindingSignature} :
    K1pObjectFormer signature → List K1pObjectSort
  | .contextEmpty => []
  | .contextExtend scope => [.context scope, .type scope]
  | .syntax scope former _ =>
      former.profile.inputs.map (boundSort scope)

/-- Exact output sort calculated from the closed former code. -/
def output {signature : K1pBindingSignature} :
    K1pObjectFormer signature → K1pObjectSort
  | .contextEmpty => .context 0
  | .contextExtend scope => .context (scope + 1)
  | .syntax scope former _ =>
      K1pObjectSort.atScope scope former.profile.output

@[simp] theorem inputs_contextEmpty
    {signature : K1pBindingSignature} :
    inputs (.contextEmpty : K1pObjectFormer signature) = [] :=
  rfl

@[simp] theorem inputs_contextExtend
    {signature : K1pBindingSignature} (scope : Nat) :
    inputs (.contextExtend scope : K1pObjectFormer signature) =
      [.context scope, .type scope] :=
  rfl

@[simp] theorem inputs_syntax
    {signature : K1pBindingSignature}
    (scope : Nat) (former : K1pFormerCode signature)
    (atom : K1pFormerAtom signature scope former) :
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
    {signature : K1pBindingSignature}
    (scope : Nat) (symbol : Fin signature.relationCount) :
    inputs (.syntax scope (.typeRelation symbol) ()) =
      relationInputs scope (signature.relationArity symbol) :=
  relationInputs_exact scope (signature.relationArity symbol)

@[simp] theorem output_contextEmpty
    {signature : K1pBindingSignature} :
    output (.contextEmpty : K1pObjectFormer signature) = .context 0 :=
  rfl

@[simp] theorem output_contextExtend
    {signature : K1pBindingSignature} (scope : Nat) :
    output (.contextExtend scope : K1pObjectFormer signature) =
      .context (scope + 1) :=
  rfl

@[simp] theorem output_syntax
    {signature : K1pBindingSignature}
    (scope : Nat) (former : K1pFormerCode signature)
    (atom : K1pFormerAtom signature scope former) :
    output (.syntax scope former atom) =
      K1pObjectSort.atScope scope former.profile.output :=
  rfl

end K1pObjectFormer
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pFormerAtom
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.boundSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.relationInputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.inputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.output
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.inputs_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.inputs_contextExtend
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.inputs_syntax
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.inputs_typeRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.relationInputs_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.output_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.output_contextExtend
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pObjectFormer.output_syntax
/- AXIOM_AUDIT_END -/
