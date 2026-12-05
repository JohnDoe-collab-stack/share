import ConstitutiveCircularity.Theory.Model.EnrichmentModelEquivalence

/-!
# Canonical model adequacy

An adequacy witness contains only an exact model transport.  Every satisfaction
exposed below is calculated from the two models and transported through that
same witness; callers cannot replace it with an independent proof.
-/

universe v

structure ModelAdequacy
    {presentation : ContextualPresentation}
    (source target : Model.{v} presentation) : Type v where
  transport : ExactModelTransport source target

namespace ModelAdequacy

def forwardCanonicalSatisfaction
    {presentation : ContextualPresentation}
    {source target : Model.{v} presentation}
    (adequacy : ModelAdequacy source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfaction target.interpretation derivation :=
  (adequacy.transport.satisfaction derivation).forward
    (derivationSatisfaction source derivation)

def backwardCanonicalSatisfaction
    {presentation : ContextualPresentation}
    {source target : Model.{v} presentation}
    (adequacy : ModelAdequacy source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfaction source.interpretation derivation :=
  (adequacy.transport.satisfaction derivation).backward
    (derivationSatisfaction target derivation)

def forwardExact
    {presentation : ContextualPresentation}
    {source target : Model.{v} presentation}
    (adequacy : ModelAdequacy source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionSelfAgreement target.interpretation derivation
      (adequacy.forwardCanonicalSatisfaction derivation)
      (derivationSatisfaction target derivation) :=
  adequacy.transport.soundnessForwardExact derivation

def backwardExact
    {presentation : ContextualPresentation}
    {source target : Model.{v} presentation}
    (adequacy : ModelAdequacy source target)
    {judgment : presentation.Judgment}
    (derivation : presentation.Derivation judgment) :
    DerivationSatisfactionSelfAgreement source.interpretation derivation
      (adequacy.backwardCanonicalSatisfaction derivation)
      (derivationSatisfaction source derivation) :=
  adequacy.transport.soundnessBackwardExact derivation

end ModelAdequacy

def sourceModelAdequacy
    (theory : FinitaryContextualTheory)
    (model : Model.{v} theory.toPresentation) :
    ModelAdequacy (reductModel theory (extendModel theory model)) model where
  transport := sourceRoundTrip theory model

def targetModelAdequacy
    (theory : FinitaryContextualTheory)
    (model : Model.{v} (constitute theory).presentation) :
    ModelAdequacy (extendModel theory (reductModel theory model)) model where
  transport := targetRoundTrip theory model

/- AXIOM_AUDIT_BEGIN -/
#print axioms ModelAdequacy
#print axioms ModelAdequacy.forwardCanonicalSatisfaction
#print axioms ModelAdequacy.backwardCanonicalSatisfaction
#print axioms ModelAdequacy.forwardExact
#print axioms ModelAdequacy.backwardExact
#print axioms sourceModelAdequacy
#print axioms targetModelAdequacy
/- AXIOM_AUDIT_END -/
