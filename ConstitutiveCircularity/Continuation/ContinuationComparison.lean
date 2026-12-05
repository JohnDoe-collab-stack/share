import ConstitutiveCircularity.Continuation.ExecutedTrace

/-!
# Certified comparison of produced continuations

Two continuations are compared only after both complete executed runs have
been retained as canonical executed traces from their respective sources.
Terminal, behavioral, read, event-occurrence and authorization-witness
agreements remain separate authorities.
-/

set_option genInjectivity false
namespace ConstitutiveSearch.ContinuationSignatures
universe u v
variable {S I : Type u} {E O : Type v}

structure ProducedContinuationPair
    (contract : FutureContract S I E O) (leftSource rightSource : S) where
  left : ExecutedTracePackage contract leftSource
  right : ExecutedTracePackage contract rightSource

namespace ProducedContinuationPair
variable {contract : FutureContract S I E O} {leftSource rightSource : S}

def ofRuns
    (left : ExecutedRunPackage contract leftSource)
    (right : ExecutedRunPackage contract rightSource) :
    ProducedContinuationPair contract leftSource rightSource :=
  { left := left.toTrace
    right := right.toTrace }

def leftTerminal (pair : ProducedContinuationPair contract leftSource rightSource) : S :=
  pair.left.run.terminal

def rightTerminal (pair : ProducedContinuationPair contract leftSource rightSource) : S :=
  pair.right.run.terminal

def leftEdges (pair : ProducedContinuationPair contract leftSource rightSource) :
    List (ExecutedContinuationEdge contract) :=
  ExecutedContinuationTrace.edges pair.left.trace

def rightEdges (pair : ProducedContinuationPair contract leftSource rightSource) :
    List (ExecutedContinuationEdge contract) :=
  ExecutedContinuationTrace.edges pair.right.trace

def leftEdge (pair : ProducedContinuationPair contract leftSource rightSource)
    (position : Fin pair.leftEdges.length) : ExecutedContinuationEdge contract :=
  pair.leftEdges.get position

def rightEdge (pair : ProducedContinuationPair contract leftSource rightSource)
    (position : Fin pair.rightEdges.length) : ExecutedContinuationEdge contract :=
  pair.rightEdges.get position

end ProducedContinuationPair

structure TerminalAgreement
    {contract : FutureContract S I E O} {leftSource rightSource : S}
    (pair : ProducedContinuationPair contract leftSource rightSource) : Prop where
  exact : pair.leftTerminal = pair.rightTerminal

structure BehavioralAgreement
    {contract : FutureContract S I E O} {leftSource rightSource : S}
    (pair : ProducedContinuationPair contract leftSource rightSource) : Prop where
  exact : FutureEquivalent contract pair.leftTerminal pair.rightTerminal

structure ReadAgreement
    {contract : FutureContract S I E O} {leftSource rightSource : S}
    (pair : ProducedContinuationPair contract leftSource rightSource) : Prop where
  exact : contract.read pair.leftTerminal = contract.read pair.rightTerminal

structure EventCorrespondence
    {contract : FutureContract S I E O} {leftSource rightSource : S}
    (pair : ProducedContinuationPair contract leftSource rightSource) where
  occurrences : ExactTypeTransport
    (Fin pair.leftEdges.length) (Fin pair.rightEdges.length)
  forwardEventExact : (position : Fin pair.leftEdges.length) →
    (pair.leftEdge position).producedEvent =
      (pair.rightEdge (occurrences.forward position)).producedEvent

namespace EventCorrespondence
variable {contract : FutureContract S I E O} {leftSource rightSource : S}
  {pair : ProducedContinuationPair contract leftSource rightSource}

def reflexive {source : S} (trace : ExecutedTracePackage contract source) :
    EventCorrespondence
      { left := trace
        right := trace } :=
  { occurrences := ExactTypeTransport.reflexive _
    forwardEventExact := fun _ => rfl }

theorem backwardEventExact (correspondence : EventCorrespondence pair)
    (position : Fin pair.rightEdges.length) :
    (pair.leftEdge (correspondence.occurrences.backward position)).producedEvent =
      (pair.rightEdge position).producedEvent := by
  calc
    (pair.leftEdge (correspondence.occurrences.backward position)).producedEvent =
        (pair.rightEdge
          (correspondence.occurrences.forward
            (correspondence.occurrences.backward position))).producedEvent :=
      correspondence.forwardEventExact _
    _ = (pair.rightEdge position).producedEvent := by
      rw [correspondence.occurrences.backwardForward]

end EventCorrespondence

structure AdmissionCorrespondence
    {contract : FutureContract S I E O} {leftSource rightSource : S}
    (pair : ProducedContinuationPair contract leftSource rightSource) where
  occurrences : ExactTypeTransport
    (Fin pair.leftEdges.length) (Fin pair.rightEdges.length)
  witnesses : (position : Fin pair.leftEdges.length) →
    ExactTypeTransport
      (contract.Allow (pair.leftEdge position).source (pair.leftEdge position).input)
      (contract.Allow
        (pair.rightEdge (occurrences.forward position)).source
        (pair.rightEdge (occurrences.forward position)).input)
  forwardWitnessExact : (position : Fin pair.leftEdges.length) →
    (witnesses position).forward (pair.leftEdge position).authorized =
      (pair.rightEdge (occurrences.forward position)).authorized
  backwardWitnessCovered : (position : Fin pair.rightEdges.length) →
    let leftPosition := occurrences.backward position
    HEq (pair.rightEdge position).authorized
      ((witnesses leftPosition).forward
        (pair.leftEdge leftPosition).authorized)

namespace AdmissionCorrespondence
variable {contract : FutureContract S I E O} {source : S}

def reflexive (trace : ExecutedTracePackage contract source) :
    AdmissionCorrespondence
      { left := trace
        right := trace } :=
  { occurrences := ExactTypeTransport.reflexive _
    witnesses := fun position => ExactTypeTransport.reflexive
      (contract.Allow
        ((ProducedContinuationPair.leftEdge
          { left := trace
            right := trace } position)).source
        ((ProducedContinuationPair.leftEdge
          { left := trace
            right := trace } position)).input)
    forwardWitnessExact := fun _ => rfl
    backwardWitnessCovered := fun _ => HEq.rfl }

end AdmissionCorrespondence

namespace TerminalAgreement
variable {contract : FutureContract S I E O} {leftSource rightSource : S}
  {pair : ProducedContinuationPair contract leftSource rightSource}

theorem behavioral (agreement : TerminalAgreement pair) : BehavioralAgreement pair := by
  refine ⟨?_⟩
  intro requests
  rw [agreement.exact]

def join (agreement : TerminalAgreement pair) :
    Grouping.Join (ExecutedContinuationStep contract) leftSource rightSource :=
  { target := pair.leftTerminal
    left := pair.left.trace
    right := by
      rw [agreement.exact]
      exact pair.right.trace }

end TerminalAgreement

namespace BehavioralAgreement
variable {contract : FutureContract S I E O} {leftSource rightSource : S}
  {pair : ProducedContinuationPair contract leftSource rightSource}

theorem read (agreement : BehavioralAgreement pair) : ReadAgreement pair :=
  ⟨agreement.exact.read⟩

end BehavioralAgreement

end ConstitutiveSearch.ContinuationSignatures

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair.ofRuns
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair.leftTerminal
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair.rightTerminal
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair.leftEdges
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair.rightEdges
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair.leftEdge
#print axioms ConstitutiveSearch.ContinuationSignatures.ProducedContinuationPair.rightEdge
#print axioms ConstitutiveSearch.ContinuationSignatures.TerminalAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.BehavioralAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.ReadAgreement
#print axioms ConstitutiveSearch.ContinuationSignatures.EventCorrespondence
#print axioms ConstitutiveSearch.ContinuationSignatures.EventCorrespondence.reflexive
#print axioms ConstitutiveSearch.ContinuationSignatures.EventCorrespondence.backwardEventExact
#print axioms ConstitutiveSearch.ContinuationSignatures.AdmissionCorrespondence
#print axioms ConstitutiveSearch.ContinuationSignatures.AdmissionCorrespondence.reflexive
#print axioms ConstitutiveSearch.ContinuationSignatures.TerminalAgreement.behavioral
#print axioms ConstitutiveSearch.ContinuationSignatures.TerminalAgreement.join
#print axioms ConstitutiveSearch.ContinuationSignatures.BehavioralAgreement.read
/- AXIOM_AUDIT_END -/
