import ConstitutiveCircularity.Segmented.ResidualRole
import ConstitutiveCircularity.Segmented.Regime

namespace AbstractSegmentedTurning

universe
  uCarrier uExtension uInternal uResidual uOld uNew uCombined uContext

/- The weak occurrence layer carries only the residual-determination data
   consumed by the core turning theorem. -/
structure CoreSegmentedBoundary
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (_generator : BoundaryGenerator Carrier Extension)
    (InternalRole : Type uInternal)
    (ResidualRole : Type uResidual)
    (NewOccurrence : Type uNew)
    (residual : SegmentedResidualRole.ContractibleRole ResidualRole) where
  core :
    SegmentedResidualRole.ResidualDeterminationCore
      InternalRole ResidualRole NewOccurrence residual
  positive : SegmentedResidualRole.PositiveNewPart NewOccurrence

/- The rich occurrence layer remains available as the compatibility boundary
   for existing consumers. -/
structure SegmentedBoundary
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (_generator : BoundaryGenerator Carrier Extension)
    (InternalRole : Type uInternal)
    (ResidualRole : Type uResidual)
    (OldOccurrence : Type uOld)
    (NewOccurrence : Type uNew)
    (CombinedOccurrence : Type uCombined)
    (internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence)
    (residual : SegmentedResidualRole.ContractibleRole ResidualRole) where
  extension : SegmentedResidualRole.FaithfulExtension
    InternalRole ResidualRole OldOccurrence NewOccurrence CombinedOccurrence
    internal residual
  positive : SegmentedResidualRole.PositiveNewPart NewOccurrence

/- The boundary's residual core is obtained through the explicit adapter
   chain, while the rich boundary remains available to its consumers. -/
def SegmentedBoundary.toCoreBoundary
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {OldOccurrence : Type uOld}
    {NewOccurrence : Type uNew}
    {CombinedOccurrence : Type uCombined}
    {internal : SegmentedResidualRole.ExactInternalRealization
      InternalRole OldOccurrence}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    (segmented : SegmentedBoundary generator
      InternalRole ResidualRole OldOccurrence NewOccurrence CombinedOccurrence
      internal residual) :
    CoreSegmentedBoundary
      generator InternalRole ResidualRole NewOccurrence residual :=
  { core :=
      segmented.extension
        |>.toResidualUniquenessKernel
        |>.toDeterminationCore
    positive := segmented.positive }
/- The weak positive boundary used by the coupled core.  It retains only the
   candidate context, strict extension, residual core, and positive witness. -/
structure CorePositiveResidualBoundary
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    (generator : BoundaryGenerator Carrier Extension)
    (Context : Carrier → Type uContext)
    (NewOccurrence : {candidate : Carrier} → Context candidate → Type uNew)
    (InternalRole : Type uInternal)
    (ResidualRole : Type uResidual)
    (residual : SegmentedResidualRole.ContractibleRole ResidualRole)
    (candidate : Carrier) where
  context : Context candidate
  strict : Extension generator.boundary candidate
  core :
    SegmentedResidualRole.ResidualDeterminationCore
      InternalRole ResidualRole (NewOccurrence context) residual
  positive : SegmentedResidualRole.PositiveNewPart (NewOccurrence context)

namespace CorePositiveResidualBoundary

def uniqueResidualOccurrence
    {Carrier : Type uCarrier}
    {Extension : Carrier → Carrier → Type uExtension}
    {generator : BoundaryGenerator Carrier Extension}
    {Context : Carrier → Type uContext}
    {NewOccurrence :
      {candidate : Carrier} → Context candidate → Type uNew}
    {InternalRole : Type uInternal}
    {ResidualRole : Type uResidual}
    {residual : SegmentedResidualRole.ContractibleRole ResidualRole}
    {candidate : Carrier}
    (boundary : CorePositiveResidualBoundary generator Context
      NewOccurrence InternalRole ResidualRole residual candidate) :
    SegmentedResidualRole.CoreUniqueResidualOccurrence boundary.core :=
  SegmentedResidualRole.positiveCore_hasUniqueResidualOccurrence
    boundary.core boundary.positive

end CorePositiveResidualBoundary

structure PositiveResidualBoundary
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
    (residual : SegmentedResidualRole.ContractibleRole ResidualRole)
    (candidate : Carrier) where
  context : Context candidate
  strict : Extension generator.boundary candidate
  extension : SegmentedResidualRole.FaithfulExtension
    InternalRole ResidualRole OldOccurrence
    (NewOccurrence context) (CombinedOccurrence context) internal residual
  positive : SegmentedResidualRole.PositiveNewPart (NewOccurrence context)

def PositiveResidualBoundary.toCoreBoundary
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
    {candidate : Carrier}
    (boundary : PositiveResidualBoundary generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual candidate) :
    CorePositiveResidualBoundary generator Context
      NewOccurrence InternalRole ResidualRole residual candidate :=
  { context := boundary.context
    strict := boundary.strict
    core :=
      boundary.extension
        |>.toResidualUniquenessKernel
        |>.toDeterminationCore
    positive := boundary.positive }

namespace PositiveResidualBoundary

def uniqueResidualOccurrence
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
    {candidate : Carrier}
    (boundary : PositiveResidualBoundary generator Context
      NewOccurrence CombinedOccurrence
      InternalRole ResidualRole OldOccurrence internal residual candidate) :
    SegmentedResidualRole.UniqueResidualOccurrence boundary.extension :=
  SegmentedResidualRole.CoreUniqueResidualOccurrence.toRich
    (CorePositiveResidualBoundary.uniqueResidualOccurrence
      boundary.toCoreBoundary)

end PositiveResidualBoundary

end AbstractSegmentedTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms AbstractSegmentedTurning.CoreSegmentedBoundary
#print axioms AbstractSegmentedTurning.SegmentedBoundary
#print axioms AbstractSegmentedTurning.SegmentedBoundary.toCoreBoundary
#print axioms AbstractSegmentedTurning.CorePositiveResidualBoundary
#print axioms AbstractSegmentedTurning.CorePositiveResidualBoundary.uniqueResidualOccurrence
#print axioms AbstractSegmentedTurning.PositiveResidualBoundary
#print axioms AbstractSegmentedTurning.PositiveResidualBoundary.toCoreBoundary
#print axioms AbstractSegmentedTurning.PositiveResidualBoundary.uniqueResidualOccurrence
/- AXIOM_AUDIT_END -/
