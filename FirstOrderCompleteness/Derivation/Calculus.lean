import FirstOrderCompleteness.Derivation.Context
import FirstOrderCompleteness.Semantics.Consequence

/-!
# Finite classical first-order derivations

The calculus is natural deduction over scoped formulas.  Classical reasoning
is represented by an explicit reductio constructor.  Quantifier rules encode
the eigenvariable condition through scoped renaming, and equality elimination
is the Leibniz substitution rule.
-/

set_option autoImplicit false

namespace FirstOrderCompleteness

universe uFunction uRelation uTheory

/-- Finite derivations for a positively presented theory. -/
inductive Derivation
    {L : Signature.{uFunction, uRelation}}
    (T : Theory.{uFunction, uRelation, uTheory} L) :
    {bound : Nat} → Context L bound → Formula L bound →
      Type (max uFunction uRelation uTheory) where
  | theory
      {bound : Nat}
      {context : Context L bound}
      {sentence : Sentence L} :
      T sentence →
      Derivation T context (Formula.weakenClosed sentence)
  | assumption
      {bound : Nat}
      {context : Context L bound}
      {formula : Formula L bound} :
      ContextMember formula context →
      Derivation T context formula
  | falsumElimination
      {bound : Nat}
      {context : Context L bound}
      {conclusion : Formula L bound} :
      Derivation T context .falsum →
      Derivation T context conclusion
  | conjunctionIntroduction
      {bound : Nat}
      {context : Context L bound}
      {left right : Formula L bound} :
      Derivation T context left →
      Derivation T context right →
      Derivation T context (.conjunction left right)
  | conjunctionEliminationLeft
      {bound : Nat}
      {context : Context L bound}
      {left right : Formula L bound} :
      Derivation T context (.conjunction left right) →
      Derivation T context left
  | conjunctionEliminationRight
      {bound : Nat}
      {context : Context L bound}
      {left right : Formula L bound} :
      Derivation T context (.conjunction left right) →
      Derivation T context right
  | disjunctionIntroductionLeft
      {bound : Nat}
      {context : Context L bound}
      {left right : Formula L bound} :
      Derivation T context left →
      Derivation T context (.disjunction left right)
  | disjunctionIntroductionRight
      {bound : Nat}
      {context : Context L bound}
      {left right : Formula L bound} :
      Derivation T context right →
      Derivation T context (.disjunction left right)
  | disjunctionElimination
      {bound : Nat}
      {context : Context L bound}
      {left right conclusion : Formula L bound} :
      Derivation T context (.disjunction left right) →
      Derivation T (left :: context) conclusion →
      Derivation T (right :: context) conclusion →
      Derivation T context conclusion
  | implicationIntroduction
      {bound : Nat}
      {context : Context L bound}
      {premise conclusion : Formula L bound} :
      Derivation T (premise :: context) conclusion →
      Derivation T context (.implication premise conclusion)
  | implicationElimination
      {bound : Nat}
      {context : Context L bound}
      {premise conclusion : Formula L bound} :
      Derivation T context (.implication premise conclusion) →
      Derivation T context premise →
      Derivation T context conclusion
  | classicalByContradiction
      {bound : Nat}
      {context : Context L bound}
      {conclusion : Formula L bound} :
      Derivation T (Formula.negation conclusion :: context) .falsum →
      Derivation T context conclusion
  | universalIntroduction
      {bound : Nat}
      {context : Context L bound}
      {body : Formula L (Nat.succ bound)} :
      Derivation T (Context.rename Fin.succ context) body →
      Derivation T context (.universal body)
  | universalElimination
      {bound : Nat}
      {context : Context L bound}
      {body : Formula L (Nat.succ bound)}
      (term : Term L bound) :
      Derivation T context (.universal body) →
      Derivation T context (body.instantiate term)
  | existentialIntroduction
      {bound : Nat}
      {context : Context L bound}
      {body : Formula L (Nat.succ bound)}
      (term : Term L bound) :
      Derivation T context (body.instantiate term) →
      Derivation T context (.existential body)
  | existentialElimination
      {bound : Nat}
      {context : Context L bound}
      {body : Formula L (Nat.succ bound)}
      {conclusion : Formula L bound} :
      Derivation T context (.existential body) →
      Derivation T
        (body :: Context.rename Fin.succ context)
        (conclusion.rename Fin.succ) →
      Derivation T context conclusion
  | equalityReflexivity
      {bound : Nat}
      {context : Context L bound}
      (term : Term L bound) :
      Derivation T context (.equal term term)
  | equalityElimination
      {bound : Nat}
      {context : Context L bound}
      {left right : Term L bound}
      (body : Formula L (Nat.succ bound)) :
      Derivation T context (.equal left right) →
      Derivation T context (body.instantiate left) →
      Derivation T context (body.instantiate right)

end FirstOrderCompleteness

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Derivation
/- AXIOM_AUDIT_END -/
