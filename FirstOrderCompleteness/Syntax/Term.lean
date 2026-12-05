import FirstOrderCompleteness.Syntax.Signature

/-!
# Scoped first-order terms

Variables are represented by `Fin bound`.  Argument vectors are inductive and
carry their arity in their type, so a function symbol can only be applied to
the correct number of terms.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation

mutual

  /-- A first-order term whose free de Bruijn variables are below `bound`. -/
  inductive Term
      (L : Signature.{uFunction, uRelation})
      (bound : Nat) : Type (max uFunction uRelation) where
    | variable (index : Fin bound) : Term L bound
    | function
        {arity : Nat}
        (symbol : L.Function arity)
        (arguments : TermVector L bound arity) :
        Term L bound

  /-- A vector of terms with length fixed by its type. -/
  inductive TermVector
      (L : Signature.{uFunction, uRelation})
      (bound : Nat) : Nat → Type (max uFunction uRelation) where
    | nil : TermVector L bound 0
    | cons
        {arity : Nat}
        (head : Term L bound)
        (tail : TermVector L bound arity) :
        TermVector L bound (Nat.succ arity)

end

/-- A closed term has no free variable. -/
abbrev ClosedTerm (L : Signature.{uFunction, uRelation}) := Term L 0

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Term
#print axioms FirstOrderCompleteness.TermVector
#print axioms FirstOrderCompleteness.ClosedTerm
/- AXIOM_AUDIT_END -/
