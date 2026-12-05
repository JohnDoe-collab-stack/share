import ConstitutiveCircularity.Theory.Contextual.RawSyntax

/-!
# Scope-indexed contexts

A context of scope `n + 1` is formed only by extending a context of scope `n`
with a raw type living in that exact prior scope.
-/

inductive Context (signature : ContextualSignature) : Nat → Type
  | empty : Context signature 0
  | extend {scope : Nat} :
      Context signature scope → RawType signature scope →
        Context signature (scope + 1)

/- AXIOM_AUDIT_BEGIN -/
#print axioms Context
/- AXIOM_AUDIT_END -/
