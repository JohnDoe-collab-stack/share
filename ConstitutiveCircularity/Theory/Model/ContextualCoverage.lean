import ConstitutiveCircularity.Theory.Construction.DerivationalCoverage
import ConstitutiveCircularity.Theory.Model.ModelAdequacy

/-!
# Uniform contextual coverage

This structure keeps one reflecting forward morphism and one recovery
morphism.  Every object, derivation and model round trip is indexed by those
same two morphisms.  Its derived conservative translation, model operations
and adequacy witnesses therefore cannot be assembled from unrelated data.
-/

universe v

structure ContextualCoverage
    (source target : ContextualPresentation) : Type (v + 1) where
  forward : ReflectingContextualTheoryMorphism source target
  backward : ContextualTheoryMorphism target source
  reflectDerivation :
    {judgment : source.Judgment} →
      target.Derivation
          (forward.toContextualTheoryMorphism.toTheoryMorphism.mapJudgment
            judgment) →
        source.Derivation judgment
  sourceJudgmentRoundTrip :
    (judgment : source.Judgment) →
      backward.toTheoryMorphism.mapJudgment
          (forward.toContextualTheoryMorphism.toTheoryMorphism.mapJudgment
            judgment) = judgment
  targetJudgmentRoundTrip :
    (judgment : target.Judgment) →
      forward.toContextualTheoryMorphism.toTheoryMorphism.mapJudgment
          (backward.toTheoryMorphism.mapJudgment judgment) = judgment
  sourceDerivationRoundTrip :
    {judgment : source.Judgment} →
    (derivation : source.Derivation judgment) →
      TheoryMorphism.transportDerivation
          (sourceJudgmentRoundTrip judgment)
          (backward.toTheoryMorphism.mapDerivation
            (forward.toContextualTheoryMorphism.toTheoryMorphism
              |>.mapDerivation derivation)) = derivation
  targetDerivationRoundTrip :
    {judgment : target.Judgment} →
    (derivation : target.Derivation judgment) →
      TheoryMorphism.transportDerivation
          (targetJudgmentRoundTrip judgment)
          (forward.toContextualTheoryMorphism.toTheoryMorphism.mapDerivation
            (backward.toTheoryMorphism.mapDerivation derivation)) = derivation
  sourceFormedContextRoundTrip :
    (formed : FormedContext source) →
      backward.mapFormedContext
          (forward.toContextualTheoryMorphism.mapFormedContext formed) = formed
  targetFormedContextRoundTrip :
    (formed : FormedContext target) →
      forward.toContextualTheoryMorphism.mapFormedContext
          (backward.mapFormedContext formed) = formed
  sourceFormedTypeRoundTrip :
    (formed : FormedType source) →
      backward.mapFormedType
          (forward.toContextualTheoryMorphism.mapFormedType formed) = formed
  targetFormedTypeRoundTrip :
    (formed : FormedType target) →
      forward.toContextualTheoryMorphism.mapFormedType
          (backward.mapFormedType formed) = formed
  sourceTypedTermRoundTrip :
    (typed : TypedTerm source) →
      backward.mapTypedTerm
          (forward.toContextualTheoryMorphism.mapTypedTerm typed) = typed
  targetTypedTermRoundTrip :
    (typed : TypedTerm target) →
      forward.toContextualTheoryMorphism.mapTypedTerm
          (backward.mapTypedTerm typed) = typed
  sourceTypedSubstitutionRoundTrip :
    (typed : TypedSubstitution source) →
      SameTypedSubstitution
        (backward.mapTypedSubstitution
          (forward.toContextualTheoryMorphism.mapTypedSubstitution typed))
        typed
  targetTypedSubstitutionRoundTrip :
    (typed : TypedSubstitution target) →
      SameTypedSubstitution
        (forward.toContextualTheoryMorphism.mapTypedSubstitution
          (backward.mapTypedSubstitution typed))
        typed
  sourceTypedRenamingRoundTrip :
    (typed : TypedRenamingData source) →
      SameTypedRenamingData
        (backward.mapTypedRenamingData
          (forward.toContextualTheoryMorphism.mapTypedRenamingData typed))
        typed
  targetTypedRenamingRoundTrip :
    (typed : TypedRenamingData target) →
      SameTypedRenamingData
        (forward.toContextualTheoryMorphism.mapTypedRenamingData
          (backward.mapTypedRenamingData typed))
        typed
  sourceModelRoundTrip :
    (model : Model.{v} source) →
      ExactModelTransport
        (modelReduct forward.toContextualTheoryMorphism
          (modelReduct backward model)) model
  targetModelRoundTrip :
    (model : Model.{v} target) →
      ExactModelTransport
        (modelReduct backward
          (modelReduct forward.toContextualTheoryMorphism model)) model

namespace ContextualCoverage

def conservativeTranslation
    {source target : ContextualPresentation}
    (coverage : ContextualCoverage.{v} source target) :
    ConservativeTranslation source.ruleSystem target.ruleSystem where
  forward := coverage.forward.toContextualTheoryMorphism.toTheoryMorphism
  reflectDerivation := coverage.reflectDerivation

def extendModel
    {source target : ContextualPresentation}
    (coverage : ContextualCoverage.{v} source target)
    (model : Model.{v} source) : Model.{v} target :=
  modelReduct coverage.backward model

def reductModel
    {source target : ContextualPresentation}
    (coverage : ContextualCoverage.{v} source target)
    (model : Model.{v} target) : Model.{v} source :=
  modelReduct coverage.forward.toContextualTheoryMorphism model

def sourceAdequacy
    {source target : ContextualPresentation}
    (coverage : ContextualCoverage.{v} source target)
    (model : Model.{v} source) :
    ModelAdequacy (coverage.reductModel (coverage.extendModel model)) model where
  transport := coverage.sourceModelRoundTrip model

def targetAdequacy
    {source target : ContextualPresentation}
    (coverage : ContextualCoverage.{v} source target)
    (model : Model.{v} target) :
    ModelAdequacy (coverage.extendModel (coverage.reductModel model)) model where
  transport := coverage.targetModelRoundTrip model

end ContextualCoverage

def contextualCoverage
    (theory : FinitaryContextualTheory) :
    ContextualCoverage.{v} theory.toPresentation
      (constitute theory).presentation where
  forward := constitutiveReflectingContextualMorphism theory
  backward := constitutiveDecodeContextualMorphism theory
  reflectDerivation := reflectConstitutiveDerivation
  sourceJudgmentRoundTrip := fun _ => rfl
  targetJudgmentRoundTrip := encodeDecodeConstitutiveJudgment
  sourceDerivationRoundTrip := constitutiveSourceDerivationRoundTrip
  targetDerivationRoundTrip := constitutiveDerivationRoundTrip
  sourceFormedContextRoundTrip :=
    sourceFormedContextRoundTrip theory
  targetFormedContextRoundTrip :=
    targetFormedContextRoundTrip theory
  sourceFormedTypeRoundTrip := sourceFormedTypeRoundTrip theory
  targetFormedTypeRoundTrip := targetFormedTypeRoundTrip theory
  sourceTypedTermRoundTrip := sourceTypedTermRoundTrip theory
  targetTypedTermRoundTrip := targetTypedTermRoundTrip theory
  sourceTypedSubstitutionRoundTrip :=
    sourceTypedSubstitutionRoundTripSame theory
  targetTypedSubstitutionRoundTrip :=
    targetTypedSubstitutionRoundTripSame theory
  sourceTypedRenamingRoundTrip := sourceTypedRenamingRoundTripSame theory
  targetTypedRenamingRoundTrip := targetTypedRenamingRoundTripSame theory
  sourceModelRoundTrip := sourceRoundTrip theory
  targetModelRoundTrip := targetRoundTrip theory

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContextualCoverage
#print axioms ContextualCoverage.conservativeTranslation
#print axioms ContextualCoverage.extendModel
#print axioms ContextualCoverage.reductModel
#print axioms ContextualCoverage.sourceAdequacy
#print axioms ContextualCoverage.targetAdequacy
#print axioms contextualCoverage
/- AXIOM_AUDIT_END -/
