import FirstOrderCompleteness.Syntax.Substitution

/-!
# Positive finite contexts

Contexts are finite lists of formulas in one scope.  Occurrence is a
`Type`-valued witness, so use of an assumption is explicit data rather than a
mere proposition.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation

/-- A finite context of formulas sharing one variable scope. -/
abbrev Context
    (L : Signature.{uFunction, uRelation})
    (bound : Nat) :=
  List (Formula L bound)

/-- Positive occurrence of a formula in a finite context. -/
inductive ContextMember
    {L : Signature.{uFunction, uRelation}}
    {bound : Nat}
    (formula : Formula L bound) : Context L bound → Type (max uFunction uRelation) where
  | here {tail : Context L bound} : ContextMember formula (formula :: tail)
  | there
      {head : Formula L bound}
      {tail : Context L bound} :
      ContextMember formula tail → ContextMember formula (head :: tail)

namespace Context

/-- Rename every formula in a context. -/
def rename
    {L : Signature.{uFunction, uRelation}}
    {source target : Nat}
    (rho : BoundRenaming source target) :
    Context L source → Context L target
  | [] => []
  | formula :: tail => formula.rename rho :: rename rho tail

/-- Substitute every formula in a context. -/
def substitute
    {L : Signature.{uFunction, uRelation}}
    {source target : Nat}
    (sigma : BoundSubstitution L source target) :
    Context L source → Context L target
  | [] => []
  | formula :: tail => formula.substitute sigma :: substitute sigma tail

end Context

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Context
#print axioms FirstOrderCompleteness.ContextMember
#print axioms FirstOrderCompleteness.Context.rename
#print axioms FirstOrderCompleteness.Context.substitute
/- AXIOM_AUDIT_END -/
