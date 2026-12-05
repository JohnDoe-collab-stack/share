import ConstitutiveCircularity.Foundation.History

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/- The canonical natural length of an already constituted history enters
   here. It measures the history; it does not generate its states, steps, or
   occurrences. -/
namespace History

def length
    {State : Type uA}
    {Step : State → State → Type uB}
    {source target : State} :
    History Step source target → Nat
  | .root => 0
  | .extend history _ => history.length + 1

@[simp] theorem length_root
    {State : Type uA}
    {Step : State → State → Type uB}
    {state : State} :
    length (.root : History Step state state) = 0 := rfl

@[simp] theorem length_extend
    {State : Type uA}
    {Step : State → State → Type uB}
    {source middle target : State}
    (history : History Step source middle)
    (step : Step middle target) :
    length (.extend history step) = length history + 1 := rfl

def length_append_exact
    {State : Type uA}
    {Step : State → State → Type uB}
    {source middle target : State}
    (firstHistory : History Step source middle)
    (continuation : History Step middle target) : PLift (
    length (append firstHistory continuation) =
      length firstHistory + length continuation) :=
  match continuation with
  | .root => ⟨rfl⟩
  | .extend previous step =>
      let inductionData := length_append_exact firstHistory previous
      ⟨(congrArg (fun value => value + 1) inductionData.down).trans
        (Nat.add_assoc _ _ 1)⟩

theorem length_append
    {State : Type uA}
    {Step : State → State → Type uB}
    {source middle target : State}
    (firstHistory : History Step source middle)
    (continuation : History Step middle target) :
    length (append firstHistory continuation) =
      length firstHistory + length continuation :=
  (length_append_exact firstHistory continuation).down

end History

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.History.length
#print axioms StrongPerimetralTurning.History.length_root
#print axioms StrongPerimetralTurning.History.length_extend
#print axioms StrongPerimetralTurning.History.length_append_exact
#print axioms StrongPerimetralTurning.History.length_append
/- AXIOM_AUDIT_END -/
