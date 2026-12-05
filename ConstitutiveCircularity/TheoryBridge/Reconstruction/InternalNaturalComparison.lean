import ConstitutiveCircularity.Runtime.ProducedNaturalPositiveGrammar
import ConstitutiveCircularity.Theory.Reconstruction.Derived.InternalNaturalComputation
import ConstitutiveCircularity.Theory.Reconstruction.RoundTrip
import ConstitutiveCircularity.Theory.Reconstruction.Model.Soundness

/-!
# Produced naturals as canonical internal `W (1 + X)` terms

This is the first downstream module allowed to see both authorities.  It
projects the already generated positive-grammar tree into the internal syntax;
it does not define a second natural carrier and it does not recurse through a
host numeric readout.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryBridge
namespace Reconstruction

open ConstitutiveReconstruction
open TheoryReconstruction
open TheoryReconstruction.K1pChecking

/-- Canonical term of an existing produced natural.  The recursion consumes
the produced carrier itself and never a host numeric readout. -/
def internalNaturalTermOfProduced
    (signature : K1pBindingSignature) (scope : Nat) :
    ProducedNatural → K1pRawTerm signature scope
  | .zeroC =>
      internalNaturalZero signature scope
  | .succC prior =>
      internalNaturalSuccessor
        (internalNaturalTermOfProduced signature scope prior)

/-- The canonical closed internal numeral calculated from a generated
`1 + X` formation tree through the pre-existing algebraic projection. -/
def internalNaturalTermOfTree
    (signature : K1pBindingSignature) (scope : Nat)
    (tree : ProducedNaturalGrammar.Tree) : K1pRawTerm signature scope :=
  internalNaturalTermOfProduced signature scope
    (ProducedNaturalGrammar.exactTransport.backward tree)

@[simp] theorem internalNaturalTermOfTree_zero
    (signature : K1pBindingSignature) (scope : Nat) :
    internalNaturalTermOfTree signature scope
        ProducedNaturalGrammar.zeroTree =
      internalNaturalZero signature scope :=
  rfl

@[simp] theorem internalNaturalTermOfTree_successor
    (signature : K1pBindingSignature) (scope : Nat)
    (prior : ProducedNaturalGrammar.Tree) :
    internalNaturalTermOfTree signature scope
        (ProducedNaturalGrammar.successorTree prior) =
      internalNaturalSuccessor
        (internalNaturalTermOfTree signature scope prior) :=
  rfl

/-- Typing is produced by induction over the received produced natural.  The
successor case consumes the recursively produced predecessor derivation. -/
def internalNaturalProducedTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context) :
    (source : ProducedNatural) →
      Derivation theory.signature
        (.hasType context
          (internalNaturalTermOfProduced theory.signature scope source)
          (internalNaturalType theory.signature scope))
  | .zeroC =>
      internalNaturalZeroTyping formation
  | .succC prior =>
      internalNaturalSuccessorTyping formation
        (internalNaturalProducedTyping formation prior)

/-- Typing of a generated tree is factored through the same pre-existing
algebraic projection as its term. -/
def internalNaturalTreeTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (tree : ProducedNaturalGrammar.Tree) :
    Derivation theory.signature
      (.hasType context
        (internalNaturalTermOfTree theory.signature scope tree)
        (internalNaturalType theory.signature scope)) :=
  internalNaturalProducedTyping formation
    (ProducedNaturalGrammar.exactTransport.backward tree)

@[simp] theorem internalNaturalTermOfProduced_zero
    (signature : K1pBindingSignature) (scope : Nat) :
    internalNaturalTermOfProduced signature scope .zeroC =
      internalNaturalZero signature scope :=
  rfl

@[simp] theorem internalNaturalTermOfProduced_successor
    (signature : K1pBindingSignature) (scope : Nat)
    (source : ProducedNatural) :
    internalNaturalTermOfProduced signature scope source.succC =
      internalNaturalSuccessor
        (internalNaturalTermOfProduced signature scope source) :=
  rfl

/-- The P10 route is the canonical constitution of the exact internal typing
derivation just produced. -/
def constitutedInternalNaturalProducedTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (source : ProducedNatural) :
    K1pConstitutedChecking.Derivation theory.signature
      (constituteJudgment
        (.hasType context
          (internalNaturalTermOfProduced theory.signature scope source)
          (internalNaturalType theory.signature scope))) :=
  constituteDerivation (internalNaturalProducedTyping formation source)

/-- Reflecting the constituted route returns the exact derivation produced
before constitution. -/
theorem reflect_constitutedInternalNaturalProducedTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    (formation : InternalNaturalFormationReceipt theory context)
    (source : ProducedNatural) :
    reflectDerivation
        (constitutedInternalNaturalProducedTyping formation source) =
      internalNaturalProducedTyping formation source :=
  reflect_constituteDerivation _

/-- The canonical term projection is injective on produced naturals. -/
theorem internalNaturalTermOfProduced_injective
    (signature : K1pBindingSignature) (scope : Nat) :
    Function.Injective (internalNaturalTermOfProduced signature scope) := by
  intro left
  induction left with
  | zeroC =>
      intro right same
      cases right with
      | zeroC => rfl
      | succC _ => cases same
  | succC prior inductionHypothesis =>
      intro right same
      cases right with
      | zeroC => cases same
      | succC rightPrior =>
          have layerExact :
              internalNaturalSuccessorLayer
                  (internalNaturalTermOfProduced signature scope prior) =
                internalNaturalSuccessorLayer
                  (internalNaturalTermOfProduced signature scope
                    rightPrior) := by
            injection same
          have priorExact :
              internalNaturalTermOfProduced signature scope prior =
                internalNaturalTermOfProduced signature scope rightPrior := by
            unfold internalNaturalSuccessorLayer at layerExact
            injection layerExact
          exact congrArg ProducedNatural.succC
            (inductionHypothesis priorExact)

/-- Consequently the canonical term projection is injective on generated
`1 + X` trees by the exact grammar round trip. -/
theorem internalNaturalTermOfTree_injective
    (signature : K1pBindingSignature) (scope : Nat) :
    Function.Injective (internalNaturalTermOfTree signature scope) := by
  intro left right same
  have producedExact :=
    internalNaturalTermOfProduced_injective signature scope same
  calc
    left = ProducedNaturalGrammar.exactTransport.forward
        (ProducedNaturalGrammar.exactTransport.backward left) :=
      (ProducedNaturalGrammar.exactTransport.backwardForward left).symm
    _ = ProducedNaturalGrammar.exactTransport.forward
        (ProducedNaturalGrammar.exactTransport.backward right) :=
      congrArg ProducedNaturalGrammar.exactTransport.forward producedExact
    _ = right :=
      ProducedNaturalGrammar.exactTransport.backwardForward right

/-- The generic grammar recursor remains the authoritative comparison with
`ProducedNatural.foldC`; the internal projection adds no host recursion. -/
theorem internalNaturalGrammarProject_eq_foldC
    {Motive : Type}
    (atZero : Motive) (atSucc : Motive → Motive)
    (source : ProducedNatural) :
    (ProducedNaturalGrammar.exactTransport.forward source).project
        (ProducedNaturalGrammar.foldAlgebra atZero atSucc) =
      source.foldC atZero atSucc :=
  ProducedNaturalGrammar.project_to_eq_foldC atZero atSucc source

/-- Canonical proposition-valued induction is obtained from the generated
`1 + X` tree and agrees, proof-for-proof up to the unique equality available
in `Prop`, with the established produced-natural induction principle.  The
grammar route is the producer here; the direct principle is used only as the
downstream comparison authority. -/
theorem internalNaturalGrammarInduction
    {Motive : ProducedNatural → Prop}
    (atZero : Motive .zeroC)
    (atSuccessor : (source : ProducedNatural) →
      Motive source → Motive source.succC)
    (source : ProducedNatural) : Motive source :=
  ProducedNaturalGrammar.inductionC_from_grammar
    atZero atSuccessor source

/-- Exact agreement of the grammar-generated induction and the existing
direct produced-natural induction. -/
theorem internalNaturalGrammarInduction_eq_inductionC
    {Motive : ProducedNatural → Prop}
    (atZero : Motive .zeroC)
    (atSuccessor : (source : ProducedNatural) →
      Motive source → Motive source.succC)
    (source : ProducedNatural) :
    internalNaturalGrammarInduction atZero atSuccessor source =
      ProducedNatural.inductionC atZero atSuccessor source :=
  Subsingleton.elim _ _

/-- The internal recursor specialized to one already produced canonical
numeral.  The source is consumed only through its canonical term projection. -/
def internalNaturalRecursorOfProduced
    {theory : ReconstructibleTheory} {scope : Nat}
    (result : K1pRawType theory.signature scope)
    (zeroCase successorCase : K1pRawTerm theory.signature scope)
    (source : ProducedNatural) : K1pRawTerm theory.signature scope :=
  .wRec (internalNaturalPolynomial theory.signature scope) result
    (internalNaturalStep result zeroCase successorCase)
    (internalNaturalTermOfProduced theory.signature scope source)

/-- The term-level fold used as the right endpoint of the pointwise internal
calculation.  Its recursion is the existing `ProducedNatural.foldC`, not a
host-natural readout and not a second natural implementation. -/
def internalNaturalFoldTerm
    {signature : K1pBindingSignature} {scope : Nat}
    (zeroCase successorCase : K1pRawTerm signature scope)
    (source : ProducedNatural) : K1pRawTerm signature scope :=
  source.foldC zeroCase (fun value => .application successorCase value)

/-- Exact authorities needed to compare the internal `W` recursor with the
existing produced-natural fold.  The receipt stores only the local zero and
successor calculations; the pointwise conclusion is derived below. -/
structure InternalNaturalFoldSyntaxReceipt
    (theory : ReconstructibleTheory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope)
    (zeroCase successorCase : K1pRawTerm theory.signature scope) : Type where
  formation : InternalNaturalFormationReceipt theory context
  resultFormation :
    Derivation theory.signature (.wellFormedType context result)
  zeroCaseTyping :
    Derivation theory.signature (.hasType context zeroCase result)
  successorCaseTyping :
    Derivation theory.signature
      (.hasType context successorCase
        (.pi result (result.rename (K1pRenaming.weaken scope))))
  stepTyping :
    Derivation theory.signature
      (.hasType context
        (internalNaturalStep result zeroCase successorCase)
        (.pi
          ((internalNaturalPolynomial theory.signature scope).action result)
          (result.rename (K1pRenaming.weaken scope))))
  zeroComputation :
    InternalNaturalZeroRecursorComputation theory context result
      zeroCase successorCase
  successorComputation : (source : ProducedNatural) →
    InternalNaturalSuccessorRecursorComputation theory context result
      zeroCase successorCase
      (internalNaturalTermOfProduced theory.signature scope source)

/-- Apply the received non-dependent successor case to a typed value.  The
result type is returned by the exact weakening/instantiation law, rather than
by an unrecorded conversion. -/
def InternalNaturalFoldSyntaxReceipt.successorApplicationTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase value : K1pRawTerm theory.signature scope}
    (receipt : InternalNaturalFoldSyntaxReceipt theory context result
      zeroCase successorCase)
    (valueTyping :
      Derivation theory.signature (.hasType context value result)) :
    Derivation theory.signature
      (.hasType context (.application successorCase value) result) :=
  let raw := theory.applyRule
    (.application context result
      (result.rename (K1pRenaming.weaken scope)) successorCase value)
    (.cons receipt.formation.contextFormation
      (.cons
        (transportK1pDerivation
          (congrArg (K1pJudgment.wellFormedType context)
            (K1pRawType.substitute_instantiate_after_weaken result value).symm)
          receipt.resultFormation)
        (.cons receipt.successorCaseTyping (.cons valueTyping .nil))))
  transportK1pDerivation
    (congrArg
      (fun type => K1pJudgment.hasType context
        (.application successorCase value) type)
      (K1pRawType.substitute_instantiate_after_weaken result value))
    raw

/-- Typing of the exact term-level fold, recursively consuming the preceding
typing authority at every successor. -/
def InternalNaturalFoldSyntaxReceipt.foldTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    (receipt : InternalNaturalFoldSyntaxReceipt theory context result
      zeroCase successorCase) :
    (source : ProducedNatural) →
      Derivation theory.signature
        (.hasType context
          (internalNaturalFoldTerm zeroCase successorCase source) result)
  | .zeroC => receipt.zeroCaseTyping
  | .succC prior =>
      receipt.successorApplicationTyping (receipt.foldTyping prior)

/-- Typing of the internal recursor at a canonical produced numeral. -/
def InternalNaturalFoldSyntaxReceipt.recursorTyping
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    (receipt : InternalNaturalFoldSyntaxReceipt theory context result
      zeroCase successorCase)
    (source : ProducedNatural) :
    Derivation theory.signature
      (.hasType context
        (internalNaturalRecursorOfProduced result zeroCase successorCase source)
        result) :=
  internalNaturalRecursorTyping receipt.formation receipt.resultFormation
    receipt.stepTyping (internalNaturalProducedTyping receipt.formation source)

/-- The local zero/successor calculations generate the full pointwise
syntactic fold equation.  The successor case transports the recursively
produced equality through the reified application congruence before applying
transitivity. -/
def InternalNaturalFoldSyntaxReceipt.recursorEqualsFold
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    (receipt : InternalNaturalFoldSyntaxReceipt theory context result
      zeroCase successorCase) :
    (source : ProducedNatural) →
      Derivation theory.signature
        (.equalTerm context
          (internalNaturalRecursorOfProduced result zeroCase successorCase
            source)
          (internalNaturalFoldTerm zeroCase successorCase source)
          result)
  | .zeroC => receipt.zeroComputation.normalized
  | .succC prior =>
      let priorExact := receipt.recursorEqualsFold prior
      let recursiveTyping := receipt.recursorTyping prior
      let foldTyping := receipt.foldTyping prior
      let recursiveApplicationTyping :=
        receipt.successorApplicationTyping recursiveTyping
      let foldApplicationTyping :=
        receipt.successorApplicationTyping foldTyping
      let applicationExact := theory.applyRule
        (.nondependentApplicationArgumentCongruence context result result
          successorCase
          (internalNaturalRecursorOfProduced result zeroCase successorCase
            prior)
          (internalNaturalFoldTerm zeroCase successorCase prior))
        (.cons recursiveApplicationTyping
          (.cons foldApplicationTyping
            (.cons receipt.successorCaseTyping (.cons priorExact .nil))))
      theory.applyRule
        (.termTransitivity context
          (internalNaturalRecursorOfProduced result zeroCase successorCase
            prior.succC)
          (.application successorCase
            (internalNaturalRecursorOfProduced result zeroCase successorCase
              prior))
          (internalNaturalFoldTerm zeroCase successorCase prior.succC)
          result)
        (.cons (receipt.recursorTyping prior.succC)
          (.cons foldApplicationTyping
            (.cons (receipt.successorComputation prior).normalized
              (.cons applicationExact .nil))))

universe v

/-- Proof-relevant semantic object of meanings of terms equipped with the
typing satisfaction that places them in the received result type.  Agreement
is the native agreement of term meanings; typing witnesses remain retained in
the carrier and are never proof-irrelevantly identified. -/
def internalNaturalTypedResultObject
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory) {scope : Nat}
    (context : K1pContext theory.signature scope)
    (result : K1pRawType theory.signature scope) : SemanticObject.{v} where
  Carrier :=
    Σ value :
        (model.interpretation.semanticAlgebra.Carrier (.term scope)).Carrier,
      model.interpretation.TermTyping
        (sourceContextMeaning model.interpretation.semanticAlgebra context)
        value
        (sourceTypeMeaning model.interpretation.semanticAlgebra result)
  Agreement := fun left right =>
    (model.interpretation.semanticAlgebra.Carrier (.term scope)).Agreement
      left.1 right.1
  reflexive := fun value =>
    (model.interpretation.semanticAlgebra.Carrier (.term scope)).reflexive
      value.1
  symmetric := fun same =>
    (model.interpretation.semanticAlgebra.Carrier (.term scope)).symmetric same
  transitive := fun first second =>
    (model.interpretation.semanticAlgebra.Carrier (.term scope)).transitive
      first second

/-- A typed syntactic term determines an inhabitant of the proof-relevant
semantic result object by soundness of the received model. -/
def internalNaturalTypedMeaning
    {theory : ReconstructibleTheory}
    (model : K1pSourceModel.{v} theory) {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {term : K1pRawTerm theory.signature scope}
    (typing : Derivation theory.signature (.hasType context term result)) :
    (internalNaturalTypedResultObject model context result).Carrier :=
  ⟨sourceTermMeaning model.interpretation.semanticAlgebra term,
    k1pSourceDerivationSatisfaction model typing⟩

/-- Semantic authorities for one received internal fold.  Only local case
agreement, exact transport, and reflection of a received equality
satisfaction are stored.  No pointwise fold conclusion is a field. -/
structure InternalNaturalFoldSemanticCertificate
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    (foldReceipt : InternalNaturalFoldSyntaxReceipt theory context result
      zeroCase successorCase)
    (model : K1pSourceModel.{v} theory)
    (host : SemanticObject.{v}) : Type (v + 1) where
  transport : ExactSemanticTransport
    (internalNaturalTypedResultObject model context result) host
  atZero : host.Carrier
  atSuccessor : host.Carrier → host.Carrier
  zeroAgreement : host.Agreement
    (transport.forward
      (internalNaturalTypedMeaning model foldReceipt.zeroCaseTyping))
    atZero
  successorAgreement :
    (value : K1pRawTerm theory.signature scope) →
    (valueTyping :
      Derivation theory.signature (.hasType context value result)) →
    (hostValue : host.Carrier) →
    host.Agreement
        (transport.forward (internalNaturalTypedMeaning model valueTyping))
        hostValue →
      host.Agreement
        (transport.forward
          (internalNaturalTypedMeaning model
            (foldReceipt.successorApplicationTyping valueTyping)))
        (atSuccessor hostValue)
  equalityReflection :
    {left right : K1pRawTerm theory.signature scope} →
    (leftTyping :
      Derivation theory.signature (.hasType context left result)) →
    (rightTyping :
      Derivation theory.signature (.hasType context right result)) →
    SourceJudgmentSatisfaction model.interpretation
        (.equalTerm context left right result) →
      (internalNaturalTypedResultObject model context result).Agreement
        (internalNaturalTypedMeaning model leftTyping)
        (internalNaturalTypedMeaning model rightTyping)

/-- The local semantic case data generate agreement between the transported
meaning of the internal term fold and the generic positive-grammar fold.  The
proof-relevant elimination authority is exactly
`eliminationC_from_grammar`; no truncation into `Prop` is performed. -/
def internalNaturalFoldTerm_semanticAgreement
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    {foldReceipt : InternalNaturalFoldSyntaxReceipt theory context result
      zeroCase successorCase}
    {model : K1pSourceModel.{v} theory}
    {host : SemanticObject.{v}}
    (certificate : InternalNaturalFoldSemanticCertificate foldReceipt model host)
    (source : ProducedNatural) :
    host.Agreement
      (certificate.transport.forward
        (internalNaturalTypedMeaning model (foldReceipt.foldTyping source)))
      ((ProducedNaturalGrammar.exactTransport.forward source).project
        (ProducedNaturalGrammar.foldAlgebra certificate.atZero
          certificate.atSuccessor)) :=
  ProducedNaturalGrammar.eliminationC_from_grammar
    certificate.zeroAgreement
    (fun prior priorAgreement =>
      certificate.successorAgreement
        (internalNaturalFoldTerm zeroCase successorCase prior)
        (foldReceipt.foldTyping prior)
        ((ProducedNaturalGrammar.exactTransport.forward prior).project
          (ProducedNaturalGrammar.foldAlgebra certificate.atZero
            certificate.atSuccessor))
        priorAgreement)
    source

/-- Full semantic comparison.  Soundness supplies the satisfaction of the
derived internal equality; the received reflection turns it into agreement of
the typed semantic object, exact transport carries that agreement to the host,
and the generic grammar theorem identifies the resulting fold with
`ProducedNatural.foldC`. -/
def internalNaturalRecursor_semanticAgreement
    {theory : ReconstructibleTheory} {scope : Nat}
    {context : K1pContext theory.signature scope}
    {result : K1pRawType theory.signature scope}
    {zeroCase successorCase : K1pRawTerm theory.signature scope}
    {foldReceipt : InternalNaturalFoldSyntaxReceipt theory context result
      zeroCase successorCase}
    {model : K1pSourceModel.{v} theory}
    {host : SemanticObject.{v}}
    (certificate : InternalNaturalFoldSemanticCertificate foldReceipt model host)
    (source : ProducedNatural) :
    host.Agreement
      (certificate.transport.forward
        (internalNaturalTypedMeaning model (foldReceipt.recursorTyping source)))
      (source.foldC certificate.atZero certificate.atSuccessor) := by
  let equality := foldReceipt.recursorEqualsFold source
  let equalitySatisfaction := k1pSourceDerivationSatisfaction model equality
  let internalAgreement := certificate.equalityReflection
    (foldReceipt.recursorTyping source) (foldReceipt.foldTyping source)
    equalitySatisfaction
  let transportedAgreement :=
    certificate.transport.forwardRespects internalAgreement
  let foldAgreement :=
    internalNaturalFoldTerm_semanticAgreement certificate source
  let grammarExact := ProducedNaturalGrammar.project_to_eq_foldC
    certificate.atZero certificate.atSuccessor source
  exact host.transitive transportedAgreement
    (Eq.mp
      (congrArg
        (fun right => host.Agreement
          (certificate.transport.forward
            (internalNaturalTypedMeaning model (foldReceipt.foldTyping source)))
          right)
        grammarExact)
      foldAgreement)

end Reconstruction
end TheoryBridge
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfTree
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfTree_zero
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfTree_successor
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTreeTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfProduced
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfProduced_zero
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfProduced_successor
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalProducedTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.constitutedInternalNaturalProducedTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.reflect_constitutedInternalNaturalProducedTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfTree_injective
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTermOfProduced_injective
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalGrammarProject_eq_foldC
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalGrammarInduction
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalGrammarInduction_eq_inductionC
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalRecursorOfProduced
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalFoldTerm
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.InternalNaturalFoldSyntaxReceipt
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.InternalNaturalFoldSyntaxReceipt.successorApplicationTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.InternalNaturalFoldSyntaxReceipt.foldTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.InternalNaturalFoldSyntaxReceipt.recursorTyping
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.InternalNaturalFoldSyntaxReceipt.recursorEqualsFold
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTypedResultObject
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalTypedMeaning
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.InternalNaturalFoldSemanticCertificate
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalFoldTerm_semanticAgreement
#print axioms ConstitutiveSearch.TheoryBridge.Reconstruction.internalNaturalRecursor_semanticAgreement
/- AXIOM_AUDIT_END -/
