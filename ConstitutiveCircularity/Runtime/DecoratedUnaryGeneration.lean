import ConstitutiveCircularity.Runtime.ProducedNatural

/-!
# Unary generation with produced provenance

Every extension receives a label positively and stores that exact label in the
proof-relevant formation executed by the generated-history runtime.  The
undecorated history is then obtained by forgetting these retained formations,
not by pairing an independent number with an external tag.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

open StrongPerimetralTurning
open GeneratedHistoryRuntime
open ConstitutiveRuntimeAuthority

universe uLabel

/-- Positive provenance used to construct a canonical representative. -/
structure CanonicalProvenance (Label : Type uLabel) where
  value : Label

/-- Two positively supplied, constructively separated provenances. -/
structure SeparatedProvenancePair (Label : Type uLabel) where
  left : Label
  right : Label
  distinct : left ≠ right

/-- A decorated formation stores the label consumed at that production. -/
inductive DecoratedUnaryStep (Label : Type uLabel) : Unit → Unit → Type uLabel
  | formed (label : Label) : DecoratedUnaryStep Label () ()

def decoratedParameters (Label : Type uLabel) : Parameters where
  State := Unit
  Step := DecoratedUnaryStep Label
  origin := ()

/-- Canonically generated decorated histories.  The constructor itself is the
receipt for the received provenance. -/
inductive DecoratedProducedNatural (Label : Type uLabel) : Type uLabel
  | zeroD
  | extendWith (prior : DecoratedProducedNatural Label) (label : Label)

namespace DecoratedProducedNatural

variable {Label : Type uLabel}

/-- The exact state reached by the decorated production. -/
def reached : DecoratedProducedNatural Label →
    RuntimeState (decoratedParameters Label)
  | .zeroD => RuntimeState.root (decoratedParameters Label)
  | .extendWith prior label =>
      (ExecutedAdvance.ofStep prior.reached
        (DecoratedUnaryStep.formed label)).next

/-- The exact advance constructed from one received label. -/
def advance (source : DecoratedProducedNatural Label) (label : Label) :
    ExecutedAdvance source.reached :=
  ExecutedAdvance.ofStep source.reached
    (DecoratedUnaryStep.formed label)

@[simp] theorem reached_extendWith
    (source : DecoratedProducedNatural Label) (label : Label) :
    (source.extendWith label).reached = (source.advance label).next := rfl

/-- Forget only the decorations, retaining the production shape. -/
def forgetDecoration : DecoratedProducedNatural Label → ProducedNatural
  | .zeroD => .zeroC
  | .extendWith prior _ => prior.forgetDecoration.succC

@[simp] theorem forget_zero :
    (zeroD : DecoratedProducedNatural Label).forgetDecoration =
      ProducedNatural.zeroC := rfl

@[simp] theorem forget_extendWith
    (source : DecoratedProducedNatural Label) (label : Label) :
    (source.extendWith label).forgetDecoration =
      source.forgetDecoration.succC := rfl

/-- Forgetting decorations transports every actually produced occurrence to
the corresponding occurrence of the canonical unary generation.  At each
extension both transports consume the old/fresh decompositions of the two
stored advances. -/
def forgetOccurrenceTransport :
    (source : DecoratedProducedNatural Label) →
      ExactTypeTransport
        (History.Occurrence source.reached.history)
        (History.Occurrence source.forgetDecoration.reached.history)
  | .zeroD =>
      { forward := fun occurrence => nomatch occurrence
        backward := fun occurrence => nomatch occurrence
        forwardBackward := fun occurrence => nomatch occurrence
        backwardForward := fun occurrence => nomatch occurrence }
  | .extendWith prior label =>
      ExactTypeTransport.compose
        (ExactTypeTransport.reverse (prior.advance label).occurrenceSplit)
        (ExactTypeTransport.compose
          (ExactTypeTransport.sumUnit prior.forgetOccurrenceTransport)
          prior.forgetDecoration.generation.lastAdvance.occurrenceSplit)

@[simp] theorem forgetOccurrenceTransport_old
    (source : DecoratedProducedNatural Label)
    (label : Label)
    (old : History.Occurrence source.reached.history) :
    (source.extendWith label).forgetOccurrenceTransport.forward
        ((source.advance label).oldOccurrence old) =
      source.forgetDecoration.generation.lastAdvance.oldOccurrence
        (source.forgetOccurrenceTransport.forward old) :=
  rfl

@[simp] theorem forgetOccurrenceTransport_fresh
    (source : DecoratedProducedNatural Label)
    (label : Label) :
    (source.extendWith label).forgetOccurrenceTransport.forward
        (source.advance label).freshOccurrence =
      source.forgetDecoration.generation.lastAdvance.freshOccurrence :=
  rfl

/-- The fresh decorated occurrence stores exactly the provenance received by
`extendWith`, in the dependent formation retained by the runtime history. -/
theorem freshFormation_exact
    (source : DecoratedProducedNatural Label)
    (label : Label) :
    ((source.advance label).freshOccurrence).locatedStep =
      { source := ()
        target := ()
        step := DecoratedUnaryStep.formed label } :=
  rfl

/-- The most recently produced provenance, when one exists. -/
def latestLabel : DecoratedProducedNatural Label → Option Label
  | .zeroD => none
  | .extendWith _ label => some label

@[simp] theorem latestLabel_extendWith
    (source : DecoratedProducedNatural Label) (label : Label) :
    (source.extendWith label).latestLabel = some label := rfl

/-- Produce a canonical decorated representative of every produced natural. -/
def decorateCanonical (canonical : CanonicalProvenance Label) :
    ProducedNatural → DecoratedProducedNatural Label
  | .zeroC => .zeroD
  | .succC prior =>
      (decorateCanonical canonical prior).extendWith canonical.value

theorem forget_decorateCanonical
    (canonical : CanonicalProvenance Label) :
    (source : ProducedNatural) →
      (decorateCanonical canonical source).forgetDecoration = source
  | .zeroC => rfl
  | .succC prior => by
      change
        (decorateCanonical canonical prior).forgetDecoration.succC =
          prior.succC
      exact congrArg ProducedNatural.succC
        (forget_decorateCanonical canonical prior)

/-- The common authority preserves the exact location of every old decorated
formation. -/
theorem oldLocatedByAuthority
    (source : DecoratedProducedNatural Label)
    (label : Label)
    (old : History.Occurrence source.reached.history) :
    (GeneratedHistoryRuntime.authority (decoratedParameters Label)).located
        ((source.advance label).toAuthority.oldOccurrence old) =
      (GeneratedHistoryRuntime.authority (decoratedParameters Label)).located
        old :=
  (source.advance label).toAuthority.oldLocated old

/-- The fresh occurrence of the same decorated advance is distinct from every
retained occurrence. -/
theorem oldFreshDisjointByAuthority
    (source : DecoratedProducedNatural Label)
    (label : Label)
    (old : History.Occurrence source.reached.history) :
    (source.advance label).oldOccurrence old ≠
      (source.advance label).freshOccurrence :=
  (source.advance label).toAuthority.old_fresh_disjoint old

end DecoratedProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.CanonicalProvenance
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.SeparatedProvenancePair
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedUnaryStep
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.reached
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.advance
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.forgetDecoration
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.forgetOccurrenceTransport
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.forgetOccurrenceTransport_old
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.forgetOccurrenceTransport_fresh
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.freshFormation_exact
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.latestLabel
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.decorateCanonical
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.forget_decorateCanonical
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.oldLocatedByAuthority
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.DecoratedProducedNatural.oldFreshDisjointByAuthority
/- AXIOM_AUDIT_END -/
