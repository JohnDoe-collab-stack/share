import ConstitutiveCircularity.Theory.Reconstruction.Quotient.FormerRegime
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.ObjectSort

/-!
# Exact formers of the constituted `K1q` target

Every source constructor is represented by one positive former carrying only
its non-recursive atom.  Quotient symbols are retained by the quotient former
codes; no `K1qRawType`, `K1qRawTerm`, or source rule is stored in the target.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Non-recursive atom retained by an exact quotient-syntax former. -/
def K1qFormerAtom
    (signature : K1qObjectSignature)
    (scope : Nat) : K1qFormerCode signature.extension → Type
  | .termVariable => Fin scope
  | .typeEmpty | .typeUnit | .typePi | .typeSigma | .typeSum
  | .typeIdentity | .typeRelation _ | .typeW | .typeQuotient _
  | .termEmptyElim | .termUnit | .termUnitElim | .termAbstraction
  | .termApplication
  | .termPair | .termFirst | .termSecond | .termLeft | .termRight
  | .termSumElim | .termRefl | .termIdentityElim | .termWSup
  | .termPolynomialMap | .termWRec | .termQuotientClass _
  | .termQuotientLift _ | .termQuotientRead _ | .termQuotientElim _
  | .termQuotientRelated _ | .polynomialConstant | .polynomialRecursive
  | .polynomialSum | .polynomialProduct => Unit

/-- Closed exact former enumeration for contexts and quotient syntax. -/
inductive K1qObjectFormer (signature : K1qObjectSignature) : Type
  | contextEmpty
  | contextExtend (scope : Nat)
  | syntax (scope : Nat) (former : K1qFormerCode signature.extension)
      (atom : K1qFormerAtom signature scope former)

namespace K1qObjectFormer

def boundSort (scope : Nat) (input : BoundInput) : K1qObjectSort :=
  K1qObjectSort.atScope (scope + input.binders) input.sort

def relationInputs (scope : Nat) : Nat → List K1qObjectSort
  | 0 => []
  | arity + 1 =>
      .type scope :: .term scope :: relationInputs scope arity

def inputs {signature : K1qObjectSignature} :
    K1qObjectFormer signature → List K1qObjectSort
  | .contextEmpty => []
  | .contextExtend scope => [.context scope, .type scope]
  | .syntax scope former _ => former.profile.inputs.map (boundSort scope)

def output {signature : K1qObjectSignature} :
    K1qObjectFormer signature → K1qObjectSort
  | .contextEmpty => .context 0
  | .contextExtend scope => .context (scope + 1)
  | .syntax scope former _ =>
      K1qObjectSort.atScope scope former.profile.output

@[simp] theorem inputs_contextEmpty {signature : K1qObjectSignature} :
    inputs (.contextEmpty : K1qObjectFormer signature) = [] := rfl

@[simp] theorem inputs_contextExtend {signature : K1qObjectSignature}
    (scope : Nat) :
    inputs (.contextExtend scope : K1qObjectFormer signature) =
      [.context scope, .type scope] := rfl

@[simp] theorem inputs_syntax {signature : K1qObjectSignature}
    (scope : Nat) (former : K1qFormerCode signature.extension)
    (atom : K1qFormerAtom signature scope former) :
    inputs (.syntax scope former atom) =
      former.profile.inputs.map (boundSort scope) := rfl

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

@[simp] theorem inputs_typeRelation {signature : K1qObjectSignature}
    (scope : Nat) (symbol : Fin signature.base.signature.relationCount) :
    inputs (.syntax scope (.typeRelation symbol) ()) =
      relationInputs scope (signature.base.signature.relationArity symbol) :=
  relationInputs_exact scope (signature.base.signature.relationArity symbol)

@[simp] theorem output_contextEmpty {signature : K1qObjectSignature} :
    output (.contextEmpty : K1qObjectFormer signature) = .context 0 := rfl

@[simp] theorem output_contextExtend {signature : K1qObjectSignature}
    (scope : Nat) :
    output (.contextExtend scope : K1qObjectFormer signature) =
      .context (scope + 1) := rfl

@[simp] theorem output_syntax {signature : K1qObjectSignature}
    (scope : Nat) (former : K1qFormerCode signature.extension)
    (atom : K1qFormerAtom signature scope former) :
    output (.syntax scope former atom) =
      K1qObjectSort.atScope scope former.profile.output := rfl

end K1qObjectFormer
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qFormerAtom
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.boundSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.relationInputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.inputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.output
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.inputs_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.inputs_contextExtend
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.inputs_syntax
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.inputs_typeRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.relationInputs_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.output_contextEmpty
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.output_contextExtend
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qObjectFormer.output_syntax
/- AXIOM_AUDIT_END -/
