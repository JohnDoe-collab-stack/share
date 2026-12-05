import FirstOrderCompleteness.Syntax.Term

/-!
# Scoped first-order formulas

All connectives of classical first-order logic are represented explicitly.
Quantifiers extend the de Bruijn scope by one variable.  Atomic relations use
arity-indexed term vectors from the preceding syntactic layer.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation

/-- A first-order formula whose free variables are below `bound`. -/
inductive Formula
    (L : Signature.{uFunction, uRelation}) :
    Nat → Type (max uFunction uRelation) where
  | falsum {bound : Nat} : Formula L bound
  | equal {bound : Nat} (left right : Term L bound) : Formula L bound
  | relation
      {bound : Nat}
      {arity : Nat}
      (symbol : L.Relation arity)
      (arguments : TermVector L bound arity) :
      Formula L bound
  | conjunction {bound : Nat}
      (left right : Formula L bound) : Formula L bound
  | disjunction {bound : Nat}
      (left right : Formula L bound) : Formula L bound
  | implication {bound : Nat}
      (left right : Formula L bound) : Formula L bound
  | universal {bound : Nat}
      (body : Formula L (Nat.succ bound)) : Formula L bound
  | existential {bound : Nat}
      (body : Formula L (Nat.succ bound)) : Formula L bound

/-- A sentence is a formula with no free variable. -/
abbrev Sentence (L : Signature.{uFunction, uRelation}) := Formula L 0

namespace Formula

/-- Negation is implication into falsity. -/
def negation
    {L : Signature.{uFunction, uRelation}}
    {bound : Nat}
    (formula : Formula L bound) : Formula L bound :=
  implication formula falsum

/-- Truth is the negation of falsity. -/
def truth
    {L : Signature.{uFunction, uRelation}}
    {bound : Nat} : Formula L bound :=
  negation falsum

/-- Biconditional is the conjunction of both implications. -/
def biconditional
    {L : Signature.{uFunction, uRelation}}
    {bound : Nat}
    (left right : Formula L bound) : Formula L bound :=
  conjunction (implication left right) (implication right left)

end Formula

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Formula
#print axioms FirstOrderCompleteness.Sentence
#print axioms FirstOrderCompleteness.Formula.negation
#print axioms FirstOrderCompleteness.Formula.truth
#print axioms FirstOrderCompleteness.Formula.biconditional
/- AXIOM_AUDIT_END -/
