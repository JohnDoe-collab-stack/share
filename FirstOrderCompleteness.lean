import FirstOrderCompleteness.Syntax.Signature
import FirstOrderCompleteness.Syntax.Term
import FirstOrderCompleteness.Syntax.Formula
import FirstOrderCompleteness.Syntax.Renaming
import FirstOrderCompleteness.Syntax.Substitution
import FirstOrderCompleteness.Semantics.Structure
import FirstOrderCompleteness.Semantics.Evaluation
import FirstOrderCompleteness.Semantics.Consequence
import FirstOrderCompleteness.Semantics.Substitution
import FirstOrderCompleteness.Derivation.Context
import FirstOrderCompleteness.Semantics.Context
import FirstOrderCompleteness.Derivation.Calculus
import FirstOrderCompleteness.Derivation.Provable

/-!
# Autonomous first-order completeness syntax

This public root initially exposes the arity-correct, scoped syntax.  Later
constructive layers are appended here only after their own targeted checks.
-/

/- AXIOM_AUDIT_BEGIN -/
#print axioms FirstOrderCompleteness.Signature
#print axioms FirstOrderCompleteness.Term
#print axioms FirstOrderCompleteness.Formula
#print axioms FirstOrderCompleteness.Formula.rename
#print axioms FirstOrderCompleteness.Formula.substitute
#print axioms FirstOrderCompleteness.Formula.Satisfies
#print axioms FirstOrderCompleteness.TarskiConsequence
#print axioms FirstOrderCompleteness.TarskiConsequenceEvidence
#print axioms FirstOrderCompleteness.Formula.satisfies_substitute
#print axioms FirstOrderCompleteness.Context.Satisfied
#print axioms FirstOrderCompleteness.Derivation
#print axioms FirstOrderCompleteness.Provable
/- AXIOM_AUDIT_END -/
