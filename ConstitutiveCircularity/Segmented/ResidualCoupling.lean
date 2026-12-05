import ConstitutiveCircularity.Segmented.ResidualBoundary

namespace AbstractSegmentedTurning

universe
  uCarrier uExtension uInternal uResidual uOld uNew uCombined
  uRegime uInterpretation uAttempt uContext

/-! ## Residual coupling

A positive noncanonical boundary carries its own segmented extension and
strict extension witness.  Its interpretation is built from the unique
residual occurrence produced by that extension, and an admitted positive
boundary builds its attempted totalization from the same residual data.
-/
set_option linter.checkUnivs false in
structure CoreCoupledObstructedRegime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (generator : BoundaryGenerator Carrier Extension)
    (Context : Carrier → Type uContext)
    (NewOccurrence : {candidate : Carrier} → Context candidate → Type uNew)
    (InternalRole : Type uInternal)
    (ResidualRole : Type uResidual)
    (residual : SegmentedResidualRole.ContractibleRole ResidualRole) where
  Regime : Carrier → Type uRegime
  Interpretation : Carrier → Type uInterpretation
  Attempt :
    {candidate : Carrier} → Interpretation candidate → Type uAttempt
  canonicalRegime : Regime generator.boundary
  interpretResidual :
    {candidate : Carrier} →
    (boundary : CorePositiveResidualBoundary generator Context
      NewOccurrence InternalRole ResidualRole residual candidate) →
    (unique : SegmentedResidualRole.CoreUniqueResidualOccurrence
      boundary.core) →
      Interpretation candidate
  analyzeRegime :
    {candidate : Carrier} →
    (regime : Regime candidate) →
      PLift (candidate = generator.boundary) ⊕
        (Σ boundary : CorePositiveResidualBoundary generator Context
          NewOccurrence InternalRole ResidualRole residual candidate,
          Attempt
            (interpretResidual boundary
              boundary.uniqueResidualOccurrence))
  rejectTotalization :
    {candidate : Carrier} →
    (interpretation : Interpretation candidate) →
      Attempt interpretation → False

namespace CoreCoupledObstructedRegime

def exactClassification
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoreCoupledObstructedRegime generator Context
      NewOccurrence InternalRole ResidualRole residual) :
    ExactRegimeClassification generator.boundary coupled.Regime :=
  { regimeImpliesEquality := by
      intro candidate regime
      cases coupled.analyzeRegime regime with
      | inl equality => exact equality.down
      | inr residualBranch =>
          rcases residualBranch with ⟨boundary, attempt⟩
          let interpretation := coupled.interpretResidual boundary
            boundary.uniqueResidualOccurrence
          exact False.elim
            (coupled.rejectTotalization interpretation attempt)
    equalityBuildsRegime := by
      intro candidate equality
      cases equality
      exact coupled.canonicalRegime }

def toObstructedRegime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoreCoupledObstructedRegime generator Context
      NewOccurrence InternalRole ResidualRole residual) :
    ObstructedRegime generator :=
  { Regime := coupled.Regime
    Interpretation := coupled.Interpretation
    Attempt := coupled.Attempt
    canonicalRegime := coupled.canonicalRegime
    classifyOrTotalize := by
      intro candidate regime
      cases coupled.analyzeRegime regime with
      | inl equality => exact .inl equality
      | inr residualBranch =>
          rcases residualBranch with ⟨boundary, attempt⟩
          let interpretation := coupled.interpretResidual boundary
            boundary.uniqueResidualOccurrence
          exact .inr ⟨interpretation, attempt⟩
    rejectTotalization := coupled.rejectTotalization }

theorem admittedPositiveBoundary_rejected
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoreCoupledObstructedRegime generator Context
      NewOccurrence InternalRole ResidualRole residual)
    {candidate : Carrier}
    (boundary : CorePositiveResidualBoundary generator Context
      NewOccurrence InternalRole ResidualRole residual candidate)
    (attempt : coupled.Attempt
      (coupled.interpretResidual boundary
        boundary.uniqueResidualOccurrence)) :
    False :=
  coupled.rejectTotalization
    (coupled.interpretResidual boundary boundary.uniqueResidualOccurrence)
    attempt

theorem continuation_outside_regime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoreCoupledObstructedRegime generator Context
      NewOccurrence InternalRole ResidualRole residual) :
    coupled.Regime generator.continuation → False := by
  intro regime
  exact generator.continuation_ne_boundary
    (coupled.exactClassification.regimeImpliesEquality regime)

theorem no_strict_regime_extension
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoreCoupledObstructedRegime generator Context
      NewOccurrence InternalRole ResidualRole residual) :
    (Σ candidate : Carrier,
      Extension generator.boundary candidate × coupled.Regime candidate) →
      False := by
  rintro ⟨candidate, extension, regime⟩
  have equality := coupled.exactClassification.regimeImpliesEquality regime
  cases equality
  exact generator.extensionIrreflexive generator.boundary extension

end CoreCoupledObstructedRegime

set_option linter.checkUnivs false in
structure CoupledObstructedRegime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (generator : BoundaryGenerator Carrier Extension)
    (Context : Carrier → Type uContext)
    (NewOccurrence : {candidate : Carrier} → Context candidate → Type uNew)
    (CombinedOccurrence :
      {candidate : Carrier} → Context candidate → Type uCombined)
    (InternalRole : Type uInternal)
    (ResidualRole : Type uResidual)
    (OldOccurrence : Type uOld)
    (internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence)
    (residual : SegmentedResidualRole.ContractibleRole ResidualRole) where
  Regime : Carrier → Type uRegime
  Interpretation : Carrier → Type uInterpretation
  Attempt :
    {candidate : Carrier} → Interpretation candidate → Type uAttempt
  canonicalRegime : Regime generator.boundary
  interpretResidual :
    {candidate : Carrier} →
    (boundary : PositiveResidualBoundary generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual candidate) →
    (unique : SegmentedResidualRole.UniqueResidualOccurrence
      boundary.extension) →
      Interpretation candidate
  analyzeRegime :
    {candidate : Carrier} →
    (regime : Regime candidate) →
      PLift (candidate = generator.boundary) ⊕
        (Σ boundary : PositiveResidualBoundary generator Context
          NewOccurrence CombinedOccurrence
          InternalRole ResidualRole OldOccurrence internal residual candidate,
          Attempt
            (interpretResidual boundary
              boundary.uniqueResidualOccurrence))
  rejectTotalization :
    {candidate : Carrier} →
    (interpretation : Interpretation candidate) →
      Attempt interpretation → False

namespace CoupledObstructedRegime

def exactClassification
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {CombinedOccurrence :
      {candidate : Carrier} → Context candidate → Type uCombined}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {OldOccurrence : Type uOld}
    {internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoupledObstructedRegime generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual) :
    ExactRegimeClassification generator.boundary coupled.Regime :=
  { regimeImpliesEquality := by
      intro candidate regime
      cases coupled.analyzeRegime regime with
      | inl equality => exact equality.down
      | inr residualBranch =>
          rcases residualBranch with ⟨boundary, attempt⟩
          let interpretation := coupled.interpretResidual boundary
            boundary.uniqueResidualOccurrence
          exact False.elim
            (coupled.rejectTotalization interpretation attempt)
    equalityBuildsRegime := by
      intro candidate equality
      cases equality
      exact coupled.canonicalRegime }

def toObstructedRegime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {CombinedOccurrence :
      {candidate : Carrier} → Context candidate → Type uCombined}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {OldOccurrence : Type uOld}
    {internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoupledObstructedRegime generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual) :
    ObstructedRegime generator :=
  { Regime := coupled.Regime
    Interpretation := coupled.Interpretation
    Attempt := coupled.Attempt
    canonicalRegime := coupled.canonicalRegime
    classifyOrTotalize := by
      intro candidate regime
      cases coupled.analyzeRegime regime with
      | inl equality => exact .inl equality
      | inr residualBranch =>
          rcases residualBranch with ⟨boundary, attempt⟩
          let interpretation := coupled.interpretResidual boundary
            boundary.uniqueResidualOccurrence
          exact .inr
            ⟨interpretation, attempt⟩
    rejectTotalization := coupled.rejectTotalization }

theorem admittedPositiveBoundary_rejected
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {CombinedOccurrence :
      {candidate : Carrier} → Context candidate → Type uCombined}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {OldOccurrence : Type uOld}
    {internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoupledObstructedRegime generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual)
    {candidate : Carrier}
    (boundary : PositiveResidualBoundary generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual candidate)
    (attempt : coupled.Attempt
      (coupled.interpretResidual boundary
        boundary.uniqueResidualOccurrence)) :
    False :=
  coupled.rejectTotalization
    (coupled.interpretResidual boundary boundary.uniqueResidualOccurrence)
    attempt

theorem continuation_outside_regime
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {CombinedOccurrence :
      {candidate : Carrier} → Context candidate → Type uCombined}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {OldOccurrence : Type uOld}
    {internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoupledObstructedRegime generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual) :
    coupled.Regime generator.continuation → False := by
  intro regime
  exact generator.continuation_ne_boundary
    (coupled.exactClassification.regimeImpliesEquality regime)

theorem no_strict_regime_extension
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {CombinedOccurrence :
      {candidate : Carrier} → Context candidate → Type uCombined}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {OldOccurrence : Type uOld}
    {internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoupledObstructedRegime generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual) :
    (Σ candidate : Carrier,
      Extension generator.boundary candidate × coupled.Regime candidate) →
      False := by
  rintro ⟨candidate, extension, regime⟩
  have equality := coupled.exactClassification.regimeImpliesEquality regime
  cases equality
  exact generator.extensionIrreflexive generator.boundary extension

end CoupledObstructedRegime

/- The historical coupled regime can be viewed through the core interface
   without pretending that a core boundary reconstructs a rich boundary.
   The compatibility attempt explicitly carries the rich boundary needed by
   the historical interpretation. -/
def CoupledObstructedRegime.toCoreCoupled
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {CombinedOccurrence :
      {candidate : Carrier} → Context candidate → Type uCombined}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {OldOccurrence : Type uOld}
    {internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (coupled : CoupledObstructedRegime generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual) :
    CoreCoupledObstructedRegime generator Context
      NewOccurrence InternalRole ResidualRole residual :=
  { Regime := coupled.Regime
    Interpretation := fun _ => Unit
    Attempt := fun {candidate} _ =>
      Σ boundary : PositiveResidualBoundary generator Context
        NewOccurrence CombinedOccurrence
        InternalRole ResidualRole OldOccurrence internal residual candidate,
        coupled.Attempt
          (coupled.interpretResidual boundary
            boundary.uniqueResidualOccurrence)
    canonicalRegime := coupled.canonicalRegime
    interpretResidual := fun {_} _ _ => ()
    analyzeRegime := by
      intro candidate regime
      cases coupled.analyzeRegime regime with
      | inl equality => exact .inl equality
      | inr residualBranch =>
          rcases residualBranch with ⟨boundary, attempt⟩
          exact .inr ⟨boundary.toCoreBoundary, ⟨boundary, attempt⟩⟩
    rejectTotalization := by
      intro candidate interpretation attempt
      rcases attempt with ⟨boundary, richAttempt⟩
      exact coupled.rejectTotalization
        (coupled.interpretResidual boundary
          boundary.uniqueResidualOccurrence)
        richAttempt }

end AbstractSegmentedTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms AbstractSegmentedTurning.CoreCoupledObstructedRegime
#print axioms AbstractSegmentedTurning.CoreCoupledObstructedRegime.exactClassification
#print axioms AbstractSegmentedTurning.CoreCoupledObstructedRegime.toObstructedRegime
#print axioms AbstractSegmentedTurning.CoreCoupledObstructedRegime.admittedPositiveBoundary_rejected
#print axioms AbstractSegmentedTurning.CoreCoupledObstructedRegime.continuation_outside_regime
#print axioms AbstractSegmentedTurning.CoreCoupledObstructedRegime.no_strict_regime_extension
#print axioms AbstractSegmentedTurning.CoupledObstructedRegime
#print axioms AbstractSegmentedTurning.CoupledObstructedRegime.exactClassification
#print axioms AbstractSegmentedTurning.CoupledObstructedRegime.toObstructedRegime
#print axioms AbstractSegmentedTurning.CoupledObstructedRegime.admittedPositiveBoundary_rejected
#print axioms AbstractSegmentedTurning.CoupledObstructedRegime.continuation_outside_regime
#print axioms AbstractSegmentedTurning.CoupledObstructedRegime.no_strict_regime_extension
#print axioms AbstractSegmentedTurning.CoupledObstructedRegime.toCoreCoupled
/- AXIOM_AUDIT_END -/
