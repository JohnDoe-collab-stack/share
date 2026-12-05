import ConstitutiveCircularity.Segmented.ConstitutedRegime
import ConstitutiveCircularity.Perimeter.Classification

/-!
# Based identity reflection of circular refinement admission

The proof-relevant `CircularRefinement` remains the rich admission object. Its
obstructed classification produces a canonical constituted receipt. These
receipts form a based identity system at the canonical perimeter deployment.
-/

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

abbrev ConstitutedCircularRefinement
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) : Type _ :=
  AbstractSegmentedTurning.ConstitutedRegime
    (perimetralObstructedRegime P) history

def constitutedOfCircularRefinement
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    ConstitutedCircularRefinement P history :=
  AbstractSegmentedTurning.ConstitutedRegime.classify
    (perimetralObstructedRegime P) refinement

def constitutedCircularRefinementRealization
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (constituted : ConstitutedCircularRefinement P history) :
    CircularRefinement P history :=
  AbstractSegmentedTurning.ConstitutedRegime.realize constituted

def constitutedCircularRefinementIdentityTransport
    (P : CircularPresentation)
    (history : RootedGeneratedHistory P) :
    ExactSortTransport
      (perimeterDeployment P = history)
      (ConstitutedCircularRefinement P history) :=
  AbstractSegmentedTurning.ConstitutedRegime.identityTransport
    (perimetralObstructedRegime P) history

def circularRefinementBasedIdentitySystem
    (P : CircularPresentation) :
    BasedIdentitySystem (perimeterDeployment P)
      (ConstitutedCircularRefinement P) :=
  AbstractSegmentedTurning.ConstitutedRegime.basedIdentitySystem
    (perimetralObstructedRegime P)

theorem constitutedOfCircularRefinement_historyExact
    {P : CircularPresentation}
    {history : RootedGeneratedHistory P}
    (refinement : CircularRefinement P history) :
    (constitutedCircularRefinementIdentityTransport P history).backward
        (constitutedOfCircularRefinement refinement) =
      (noIntermediateRefinement refinement).symm := by
  apply Subsingleton.elim

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.ConstitutedCircularRefinement
#print axioms StrongPerimetralTurning.constitutedOfCircularRefinement
#print axioms StrongPerimetralTurning.constitutedCircularRefinementRealization
#print axioms StrongPerimetralTurning.constitutedCircularRefinementIdentityTransport
#print axioms StrongPerimetralTurning.circularRefinementBasedIdentitySystem
#print axioms StrongPerimetralTurning.constitutedOfCircularRefinement_historyExact
/- AXIOM_AUDIT_END -/
