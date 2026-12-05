import FirstOrderCompleteness.Derivation.Context
import FirstOrderCompleteness.Semantics.Substitution

/-!
# Semantic satisfaction of finite contexts

Context satisfaction follows the positive list structure.  The lemmas below
consume occurrence witnesses and relate the eigenvariable-renamed context to
the original assignment.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation uCarrier

namespace Context

/-- Every formula of the finite context is satisfied by the assignment. -/
def Satisfied
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    (assignment : Assignment model bound) : Context L bound → Prop
  | [] => True
  | formula :: tail =>
      Formula.Satisfies assignment formula ∧ Satisfied assignment tail

theorem memberSatisfied
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    {assignment : Assignment model bound}
    {context : Context L bound}
    {formula : Formula L bound}
    (member : ContextMember formula context) :
    Satisfied assignment context → Formula.Satisfies assignment formula := by
  induction member with
  | here => exact fun satisfied => satisfied.1
  | there member ih => exact fun satisfied => ih satisfied.2

theorem renamedSuccessorSatisfied
    {L : Signature.{uFunction, uRelation}}
    {model : TarskiStructure.{uFunction, uRelation, uCarrier} L}
    {bound : Nat}
    (context : Context L bound)
    (assignment : Assignment model bound)
    (newest : model.Carrier) :
    Satisfied (Assignment.extend assignment newest)
        (rename Fin.succ context) ↔
      Satisfied assignment context := by
  induction context with
  | nil => exact Iff.rfl
  | cons formula tail ih =>
      have headRenamed := Formula.satisfies_rename formula Fin.succ
        (Assignment.extend assignment newest)
      have headAssignment := Formula.satisfies_eq_of_assignment formula
        (Assignment.pull Fin.succ (Assignment.extend assignment newest))
        assignment
        (fun index => rfl)
      exact and_congr (headRenamed.trans headAssignment) ih

end Context

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Context.Satisfied
#print axioms FirstOrderCompleteness.Context.memberSatisfied
#print axioms FirstOrderCompleteness.Context.renamedSuccessorSatisfied
/- AXIOM_AUDIT_END -/
