/-!
# First-order signatures

A signature keeps function and relation symbols indexed by their arity.  The
arity is therefore part of the type of every symbol and cannot be forgotten by
later syntax.
-/

set_option autoImplicit false
set_option linter.checkUnivs false

namespace FirstOrderCompleteness

universe uFunction uRelation

/-- A many-sorted-by-arity first-order signature.  Terms themselves remain
    one-sorted; only the arity of symbols is represented in the index. -/
structure Signature where
  Function : Nat → Type uFunction
  Relation : Nat → Type uRelation

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Signature
/- AXIOM_AUDIT_END -/
