/-!
# Universe regime of the first source class

The source codes remain small and noncumulative.  Every passage into a larger
semantic universe is an explicit `ULift`, equipped with positive return laws.
-/

inductive UniverseRegime : Type
  | smallNoncumulative

universe u

def liftSmall {Carrier : Type} (value : Carrier) : ULift.{u} Carrier :=
  ULift.up value

def lowerSmall {Carrier : Type} (value : ULift.{u} Carrier) : Carrier :=
  value.down

theorem lowerSmall_liftSmall
    {Carrier : Type} (value : Carrier) :
    lowerSmall (liftSmall value : ULift.{u} Carrier) = value :=
  rfl

theorem liftSmall_lowerSmall
    {Carrier : Type} (value : ULift.{u} Carrier) :
    liftSmall (lowerSmall value) = value := by
  cases value
  rfl

/- AXIOM_AUDIT_BEGIN -/
#print axioms UniverseRegime
#print axioms liftSmall
#print axioms lowerSmall
#print axioms lowerSmall_liftSmall
#print axioms liftSmall_lowerSmall
/- AXIOM_AUDIT_END -/
