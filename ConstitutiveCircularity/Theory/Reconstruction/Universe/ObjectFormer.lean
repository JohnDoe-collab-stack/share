import ConstitutiveCircularity.Theory.Reconstruction.Universe.FormerRegime
import ConstitutiveCircularity.Theory.Reconstruction.Universe.ObjectSort

/-! # Exact formers of the constituted canonical-universe target -/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

def K1uFormerAtom
    (signature : K1uObjectSignature)
    (scope : Nat) : K1uFormerCode signature.extension → Type
  | .termVariable => Fin scope
  | .typeEmpty | .typeUnit | .typePi | .typeSigma | .typeSum
  | .typeIdentity | .typeRelation _ | .typeW | .typeUniverse _ | .typeEl _
  | .termEmptyElim | .termUnit | .termUnitElim | .termAbstraction
  | .termApplication
  | .termPair | .termFirst | .termSecond | .termLeft | .termRight
  | .termSumElim | .termRefl | .termIdentityElim | .termWSup
  | .termPolynomialMap | .termWRec | .termQuote _
  | .polynomialConstant | .polynomialRecursive | .polynomialSum
  | .polynomialProduct | .codeEmpty _ | .codeUnit _ | .codeSum _
  | .codePi _ | .codeSigma _ | .codeIdentity _ | .codeLift _
  | .codeLowerUniverse _ => Unit

inductive K1uObjectFormer (signature : K1uObjectSignature) : Type
  | contextEmpty
  | contextExtend (scope : Nat)
  | syntax (scope : Nat) (former : K1uFormerCode signature.extension)
      (atom : K1uFormerAtom signature scope former)

namespace K1uObjectFormer

def boundSort (scope : Nat) (input : K1uBoundInput) : K1uObjectSort :=
  K1uObjectSort.atScope (scope + input.binders) input.sort

def relationInputs (scope : Nat) : Nat → List K1uObjectSort
  | 0 => []
  | arity + 1 => .type scope :: .term scope :: relationInputs scope arity

def inputs {signature : K1uObjectSignature} :
    K1uObjectFormer signature → List K1uObjectSort
  | .contextEmpty => []
  | .contextExtend scope => [.context scope, .type scope]
  | .syntax scope former _ => former.profile.inputs.map (boundSort scope)

def output {signature : K1uObjectSignature} :
    K1uObjectFormer signature → K1uObjectSort
  | .contextEmpty => .context 0
  | .contextExtend scope => .context (scope + 1)
  | .syntax scope former _ => K1uObjectSort.atScope scope former.profile.output

@[simp] theorem inputs_contextEmpty {signature : K1uObjectSignature} :
    inputs (.contextEmpty : K1uObjectFormer signature) = [] := rfl

@[simp] theorem inputs_contextExtend {signature : K1uObjectSignature}
    (scope : Nat) :
    inputs (.contextExtend scope : K1uObjectFormer signature) =
      [.context scope, .type scope] := rfl

@[simp] theorem inputs_syntax {signature : K1uObjectSignature}
    (scope : Nat) (former : K1uFormerCode signature.extension)
    (atom : K1uFormerAtom signature scope former) :
    inputs (.syntax scope former atom) =
      former.profile.inputs.map (boundSort scope) := rfl

theorem relationInputs_exact (scope : Nat) :
    (arity : Nat) →
      (K1uFormerCode.relationInputs arity).map (boundSort scope) =
        relationInputs scope arity
  | 0 => rfl
  | arity + 1 => by
      change .type scope :: .term scope ::
          (K1uFormerCode.relationInputs arity).map (boundSort scope) =
        .type scope :: .term scope :: relationInputs scope arity
      rw [relationInputs_exact scope arity]

@[simp] theorem inputs_typeRelation {signature : K1uObjectSignature}
    (scope : Nat) (symbol : Fin signature.base.signature.relationCount) :
    inputs (.syntax scope (.typeRelation symbol) ()) =
      relationInputs scope (signature.base.signature.relationArity symbol) :=
  relationInputs_exact scope (signature.base.signature.relationArity symbol)

@[simp] theorem output_contextEmpty {signature : K1uObjectSignature} :
    output (.contextEmpty : K1uObjectFormer signature) = .context 0 := rfl

@[simp] theorem output_contextExtend {signature : K1uObjectSignature}
    (scope : Nat) :
    output (.contextExtend scope : K1uObjectFormer signature) =
      .context (scope + 1) := rfl

@[simp] theorem output_syntax {signature : K1uObjectSignature}
    (scope : Nat) (former : K1uFormerCode signature.extension)
    (atom : K1uFormerAtom signature scope former) :
    output (.syntax scope former atom) =
      K1uObjectSort.atScope scope former.profile.output := rfl

end K1uObjectFormer
end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uFormerAtom
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectFormer
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectFormer.boundSort
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectFormer.relationInputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectFormer.inputs
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectFormer.output
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectFormer.inputs_typeRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uObjectFormer.relationInputs_exact
/- AXIOM_AUDIT_END -/
