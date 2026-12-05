import ConstitutiveCircularity.Foundation.PairTotalization
import ConstitutiveCircularity.Perimeter.Contraction

/-!
# Perimeter adapters to exact pair totalization

The existing explicit and implicit contraction kernels supply precisely the
maps and return laws consumed by the common pair interface.
-/

set_option autoImplicit false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

open ConstitutiveSearch.ConstitutiveReconstruction

universe uE uI uK uD uP uN uEnd uLoop

namespace CircularPresentation

def endpointSeparatedPair (P : CircularPresentation) :
    SeparatedPair P.Endpoint where
  left := P.leftEndpoint
  right := P.rightEndpoint
  distinct := P.endpointsSeparated

end CircularPresentation

namespace ExplicitContractionKernel

def exactPairTotalization
    {P : CircularPresentation}
    (kernel : ExplicitContractionKernel P) :
    ExactPairTotalization P.leftEndpoint P.rightEndpoint P.Explicit where
  totalize := fun _ => kernel.common
  realize := kernel.reconstruct
  identifies := rfl
  leftExact := kernel.reconstructsLeft
  rightExact := kernel.reconstructsRight

theorem rejectedBySeparatedEndpoints
    {P : CircularPresentation}
    (kernel : ExplicitContractionKernel P) : False :=
  P.endpointSeparatedPair.rejectExactPairTotalization
    kernel.exactPairTotalization

end ExplicitContractionKernel

namespace ImplicitContractionKernel

def exactPairTotalization
    {P : CircularPresentation}
    (kernel : ImplicitContractionKernel P) :
    ExactPairTotalization P.leftEndpoint P.rightEndpoint P.Implicit where
  totalize := kernel.absorb
  realize := kernel.reconstruct
  identifies := kernel.absorbsCoincide
  leftExact := kernel.leftRoundTrip
  rightExact := kernel.rightRoundTrip

theorem rejectedBySeparatedEndpoints
    {P : CircularPresentation}
    (kernel : ImplicitContractionKernel P) : False :=
  P.endpointSeparatedPair.rejectExactPairTotalization
    kernel.exactPairTotalization

end ImplicitContractionKernel

namespace ExplicitTotalization

def exactPairTotalization
    {P : CircularPresentation}
    (totalization : ExplicitTotalization P) :
    ExactPairTotalization P.leftEndpoint P.rightEndpoint P.Explicit :=
  totalization.toContractionKernel.exactPairTotalization

theorem rejectedBySeparatedEndpoints
    {P : CircularPresentation}
    (totalization : ExplicitTotalization P) : False :=
  totalization.toContractionKernel.rejectedBySeparatedEndpoints

end ExplicitTotalization

namespace ImplicitTotalization

def exactPairTotalization
    {P : CircularPresentation}
    (totalization : ImplicitTotalization P) :
    ExactPairTotalization P.leftEndpoint P.rightEndpoint P.Implicit :=
  totalization.toContractionKernel.exactPairTotalization

theorem rejectedBySeparatedEndpoints
    {P : CircularPresentation}
    (totalization : ImplicitTotalization P) : False :=
  totalization.toContractionKernel.rejectedBySeparatedEndpoints

end ImplicitTotalization
end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.CircularPresentation.endpointSeparatedPair
#print axioms StrongPerimetralTurning.ExplicitContractionKernel.exactPairTotalization
#print axioms StrongPerimetralTurning.ExplicitContractionKernel.rejectedBySeparatedEndpoints
#print axioms StrongPerimetralTurning.ImplicitContractionKernel.exactPairTotalization
#print axioms StrongPerimetralTurning.ImplicitContractionKernel.rejectedBySeparatedEndpoints
#print axioms StrongPerimetralTurning.ExplicitTotalization.exactPairTotalization
#print axioms StrongPerimetralTurning.ExplicitTotalization.rejectedBySeparatedEndpoints
#print axioms StrongPerimetralTurning.ImplicitTotalization.exactPairTotalization
#print axioms StrongPerimetralTurning.ImplicitTotalization.rejectedBySeparatedEndpoints
/- AXIOM_AUDIT_END -/
