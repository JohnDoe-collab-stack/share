import Init

namespace AbstractSegmentedTurning

universe
  uCarrier uExtension uRegime uInterpretation uAttempt

/- A boundary generator is deliberately independent of histories.  Its
   extension relation is required to be irreflexive, so the generated
   continuation is constructively distinct from the completed boundary. -/
structure BoundaryGenerator
    (Carrier : Type uCarrier)
    (Extension : Carrier → Carrier → Type uExtension) where
  boundary : Carrier
  continuation : Carrier
  generates : Extension boundary continuation
  extensionIrreflexive :
    (carrier : Carrier) → Extension carrier carrier → False

namespace BoundaryGenerator

theorem continuation_ne_boundary
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (generator : BoundaryGenerator Carrier Extension) :
    generator.continuation ≠ generator.boundary := by
  intro equality
  exact generator.extensionIrreflexive
    generator.boundary
    (cast
      (congrArg (Extension generator.boundary) equality)
      generator.generates)

end BoundaryGenerator

/- Exact classification is constructive: both directions are retained as
   transformations rather than collapsed into a bare logical equivalence. -/
structure ExactRegimeClassification
    {Carrier : Type uCarrier}
    (canonical : Carrier)
    (Regime : Carrier → Type uRegime) where
  regimeImpliesEquality :
    {candidate : Carrier} → Regime candidate → candidate = canonical
  equalityBuildsRegime :
    {candidate : Carrier} → candidate = canonical → Regime candidate

/- A regime is analyzed without assuming its maximality.  An admitted
   candidate yields either equality with the canonical boundary or an actual
   totalization attempt at an interpretation of that candidate.  The
   obstruction rejects the second branch. -/
set_option linter.checkUnivs false in
structure ObstructedRegime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (generator : BoundaryGenerator Carrier Extension) where
  Regime : Carrier → Type uRegime
  Interpretation : Carrier → Type uInterpretation
  Attempt :
    {candidate : Carrier} → Interpretation candidate → Type uAttempt
  canonicalRegime : Regime generator.boundary
  classifyOrTotalize :
    {candidate : Carrier} →
      Regime candidate →
        PLift (candidate = generator.boundary) ⊕
          (Σ interpretation : Interpretation candidate,
            Attempt interpretation)
  rejectTotalization :
    {candidate : Carrier} →
    (interpretation : Interpretation candidate) →
      Attempt interpretation → False

namespace ObstructedRegime

def exactClassification
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    (obstructed : ObstructedRegime generator) :
    ExactRegimeClassification generator.boundary obstructed.Regime :=
  { regimeImpliesEquality := by
      intro candidate regime
      cases obstructed.classifyOrTotalize regime with
      | inl equality => exact equality.down
      | inr totalized =>
          exact False.elim
            (obstructed.rejectTotalization totalized.1 totalized.2)
    equalityBuildsRegime := by
      intro candidate equality
      cases equality
      exact obstructed.canonicalRegime }

theorem continuation_outside_regime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    (obstructed : ObstructedRegime generator) :
    obstructed.Regime generator.continuation → False := by
  intro regime
  exact generator.continuation_ne_boundary
    (obstructed.exactClassification.regimeImpliesEquality regime)

theorem no_strict_regime_extension
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    (obstructed : ObstructedRegime generator) :
    (Σ candidate : Carrier,
      Extension generator.boundary candidate × obstructed.Regime candidate) →
      False := by
  rintro ⟨candidate, extension, regime⟩
  have equality :=
    obstructed.exactClassification.regimeImpliesEquality regime
  cases equality
  exact generator.extensionIrreflexive generator.boundary extension

end ObstructedRegime

end AbstractSegmentedTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms AbstractSegmentedTurning.BoundaryGenerator
#print axioms AbstractSegmentedTurning.BoundaryGenerator.continuation_ne_boundary
#print axioms AbstractSegmentedTurning.ExactRegimeClassification
#print axioms AbstractSegmentedTurning.ObstructedRegime
#print axioms AbstractSegmentedTurning.ObstructedRegime.exactClassification
#print axioms AbstractSegmentedTurning.ObstructedRegime.continuation_outside_regime
#print axioms AbstractSegmentedTurning.ObstructedRegime.no_strict_regime_extension
/- AXIOM_AUDIT_END -/
