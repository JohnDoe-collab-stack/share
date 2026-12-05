import ConstitutiveCircularity.Perimeter.FreeConstruction

namespace StrongPerimetralTurning

/- Formation depth is a natural-number readout of an already constituted
   free core. It does not participate in the production of that core. -/
def formationDepth
    {P : CircularPresentation}
    {cursor : PerimeterCursor P}
    {difference : BoundaryDifferenceCode P cursor} :
    FreeConstitutionCore P cursor difference → Nat
  | .root => 0
  | .formed previous _ => formationDepth previous + 1

/- The depth carried by an already constituted positive state. -/
def positiveDepth
    {P : CircularPresentation}
    (state : PositiveConstitution P) : Nat :=
  formationDepth state.2.1.2

@[simp] theorem positiveDepth_canonicalTarget
    {P : CircularPresentation}
    (source : PositiveConstitution P) :
    positiveDepth (canonicalTarget source) = positiveDepth source + 1 :=
  rfl

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.formationDepth
#print axioms StrongPerimetralTurning.positiveDepth
#print axioms StrongPerimetralTurning.positiveDepth_canonicalTarget
/- AXIOM_AUDIT_END -/
