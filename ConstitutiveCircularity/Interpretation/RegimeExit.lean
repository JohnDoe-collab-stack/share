import ConstitutiveCircularity.Segmented.Regime

namespace AbstractSegmentedTurning

universe
  uCarrier uRegime uInterpretation
  uFaithful' uFaithful'' uRegime' uRegime''
  uImplementation uImplementation' uImplementation''

/- A regime exit is a typed diagnostic: the same candidate carries a positive
   witness of the selected faithful structure while its regime type is
   refuted. No particular notion of history, circularity, or boundary is
   assumed here. -/
structure RegimeExit
    {Carrier : Type uCarrier}
    (Faithful : Carrier → Type uInterpretation)
    (Regime : Carrier → Type uRegime) where
  candidate : Carrier
  faithful : Faithful candidate
  inadmissible : Regime candidate → False

namespace RegimeExit

/- Covariant transport of the positive witness family. -/
def mapFaithful
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Faithful' : Carrier → Type uFaithful'}
    {Regime : Carrier → Type uRegime}
    (exit : RegimeExit Faithful Regime)
    (map : (candidate : Carrier) → Faithful candidate → Faithful' candidate) :
    RegimeExit Faithful' Regime :=
  { candidate := exit.candidate
    faithful := map exit.candidate exit.faithful
    inadmissible := exit.inadmissible }

/- Contravariant transport of the refuted regime family. -/
def restrictRegime
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    {Regime' : Carrier → Type uRegime'}
    (exit : RegimeExit Faithful Regime)
    (restrict : (candidate : Carrier) → Regime' candidate → Regime candidate) :
    RegimeExit Faithful Regime' :=
  { candidate := exit.candidate
    faithful := exit.faithful
    inadmissible := fun regime' =>
      exit.inadmissible (restrict exit.candidate regime') }

/- A local regime exit refutes every proposed global lift from the faithful
   family to the regime family, at the candidate carried by the exit. -/
theorem refutesFaithfulToRegime
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : RegimeExit Faithful Regime)
    (lift : (candidate : Carrier) → Faithful candidate → Regime candidate) :
    False :=
  exit.inadmissible (lift exit.candidate exit.faithful)

@[simp] theorem mapFaithful_id
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : RegimeExit Faithful Regime) :
    exit.mapFaithful (fun _ faithful => faithful) = exit := by
  rfl

@[simp] theorem mapFaithful_comp
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Faithful' : Carrier → Type uFaithful'}
    {Faithful'' : Carrier → Type uFaithful''}
    {Regime : Carrier → Type uRegime}
    (exit : RegimeExit Faithful Regime)
    (first : (candidate : Carrier) → Faithful candidate → Faithful' candidate)
    (second : (candidate : Carrier) → Faithful' candidate → Faithful'' candidate) :
    (exit.mapFaithful first).mapFaithful second =
      exit.mapFaithful (fun candidate faithful =>
        second candidate (first candidate faithful)) := by
  rfl

@[simp] theorem restrictRegime_id
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : RegimeExit Faithful Regime) :
    exit.restrictRegime (fun _ regime => regime) = exit := by
  rfl

@[simp] theorem restrictRegime_comp
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    {Regime' : Carrier → Type uRegime'}
    {Regime'' : Carrier → Type uRegime''}
    (exit : RegimeExit Faithful Regime)
    (first : (candidate : Carrier) → Regime' candidate → Regime candidate)
    (second : (candidate : Carrier) → Regime'' candidate → Regime' candidate) :
    (exit.restrictRegime first).restrictRegime second =
      exit.restrictRegime (fun candidate regime =>
        first candidate (second candidate regime)) := by
  rfl

@[simp] theorem mapFaithful_restrictRegime
    {Carrier : Type uCarrier}
    {Faithful : Carrier → Type uInterpretation}
    {Faithful' : Carrier → Type uFaithful'}
    {Regime : Carrier → Type uRegime}
    {Regime' : Carrier → Type uRegime'}
    (exit : RegimeExit Faithful Regime)
    (map : (candidate : Carrier) → Faithful candidate → Faithful' candidate)
    (restrict : (candidate : Carrier) → Regime' candidate → Regime candidate) :
    (exit.mapFaithful map).restrictRegime restrict =
      (exit.restrictRegime restrict).mapFaithful map := by
  rfl

end RegimeExit

/- Uniform regime exit does not introduce a second diagnostic structure.  It
   specializes the positive family of `RegimeExit` to a dependent product over
   implementations, thereby fixing the candidate before implementation
   variation. -/
abbrev UniformRegimeExit
    {Carrier : Type uCarrier}
    (Implementation : Type uImplementation)
    (Faithful : Implementation → Carrier → Type uInterpretation)
    (Regime : Carrier → Type uRegime) :
    Type (max (max uImplementation uInterpretation) uCarrier) :=
  RegimeExit
    (fun candidate =>
      (implementation : Implementation) → Faithful implementation candidate)
    Regime

namespace UniformRegimeExit

/- Evaluate the universal positive fibre at one supplied implementation. -/
def atImplementation
    {Carrier : Type uCarrier}
    {Implementation : Type uImplementation}
    {Faithful : Implementation → Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : UniformRegimeExit Implementation Faithful Regime)
    (implementation : Implementation) :
    RegimeExit (Faithful implementation) Regime :=
  { candidate := exit.candidate
    faithful := exit.faithful implementation
    inadmissible := exit.inadmissible }

/- Reindex implementation parameters by precomposition. -/
def reindexImplementation
    {Carrier : Type uCarrier}
    {Implementation : Type uImplementation}
    {Implementation' : Type uImplementation'}
    {Faithful : Implementation → Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : UniformRegimeExit Implementation Faithful Regime)
    (reindex : Implementation' → Implementation) :
    UniformRegimeExit
      Implementation'
      (fun implementation' candidate =>
        Faithful (reindex implementation') candidate)
      Regime :=
  { candidate := exit.candidate
    faithful := fun implementation' => exit.faithful (reindex implementation')
    inadmissible := exit.inadmissible }

@[simp] theorem reindex_id
    {Carrier : Type uCarrier}
    {Implementation : Type uImplementation}
    {Faithful : Implementation → Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : UniformRegimeExit Implementation Faithful Regime) :
    reindexImplementation exit id = exit := by
  rfl

@[simp] theorem reindex_comp
    {Carrier : Type uCarrier}
    {Implementation : Type uImplementation}
    {Implementation' : Type uImplementation'}
    {Implementation'' : Type uImplementation''}
    {Faithful : Implementation → Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : UniformRegimeExit Implementation Faithful Regime)
    (first : Implementation' → Implementation)
    (second : Implementation'' → Implementation') :
    reindexImplementation (reindexImplementation exit first) second =
      reindexImplementation exit (first ∘ second) := by
  rfl

@[simp] theorem reindex_at
    {Carrier : Type uCarrier}
    {Implementation : Type uImplementation}
    {Implementation' : Type uImplementation'}
    {Faithful : Implementation → Carrier → Type uInterpretation}
    {Regime : Carrier → Type uRegime}
    (exit : UniformRegimeExit Implementation Faithful Regime)
    (reindex : Implementation' → Implementation)
    (implementation : Implementation') :
    atImplementation (reindexImplementation exit reindex) implementation =
      atImplementation exit (reindex implementation) := by
  rfl

end UniformRegimeExit

end AbstractSegmentedTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms AbstractSegmentedTurning.RegimeExit
#print axioms AbstractSegmentedTurning.RegimeExit.mapFaithful
#print axioms AbstractSegmentedTurning.RegimeExit.restrictRegime
#print axioms AbstractSegmentedTurning.RegimeExit.refutesFaithfulToRegime
#print axioms AbstractSegmentedTurning.RegimeExit.mapFaithful_id
#print axioms AbstractSegmentedTurning.RegimeExit.mapFaithful_comp
#print axioms AbstractSegmentedTurning.RegimeExit.restrictRegime_id
#print axioms AbstractSegmentedTurning.RegimeExit.restrictRegime_comp
#print axioms AbstractSegmentedTurning.RegimeExit.mapFaithful_restrictRegime
#print axioms AbstractSegmentedTurning.UniformRegimeExit
#print axioms AbstractSegmentedTurning.UniformRegimeExit.atImplementation
#print axioms AbstractSegmentedTurning.UniformRegimeExit.reindexImplementation
#print axioms AbstractSegmentedTurning.UniformRegimeExit.reindex_id
#print axioms AbstractSegmentedTurning.UniformRegimeExit.reindex_comp
#print axioms AbstractSegmentedTurning.UniformRegimeExit.reindex_at
/- AXIOM_AUDIT_END -/
