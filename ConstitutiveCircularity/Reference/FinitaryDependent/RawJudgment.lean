import ConstitutiveCircularity.Reference.FinitaryDependent.RawSyntax

/-!
# Raw judgments of the independent named reference

The context carried by a raw judgment is the exact finite list of bindings.
Distinctness, scoping and typing are established by derivations rather than
hidden in the syntax of the judgment.
-/

namespace ConstitutiveCircularity.Reference.FinitaryDependent

inductive NamedJudgment : Type
  | wellFormedContext : List NamedBinding → NamedJudgment
  | wellFormedType : List NamedBinding → NamedType → NamedJudgment
  | hasType : List NamedBinding → NamedTerm → NamedType → NamedJudgment
  | equalType : List NamedBinding → NamedType → NamedType → NamedJudgment
  | equalTerm : List NamedBinding → NamedTerm → NamedTerm → NamedType →
      NamedJudgment
  deriving Repr

def NamedJudgment.context : NamedJudgment → List NamedBinding
  | .wellFormedContext context => context
  | .wellFormedType context _ => context
  | .hasType context _ _ => context
  | .equalType context _ _ => context
  | .equalTerm context _ _ _ => context

def NamedType.subjectTerms : NamedType → List NamedTerm
  | .base => []
  | .family argument => [argument]
  | .pi _ _ _ => []

def NamedJudgment.subjectTerms : NamedJudgment → List NamedTerm
  | .wellFormedContext _ => []
  | .wellFormedType _ type => type.subjectTerms
  | .hasType _ term _ => [term]
  | .equalType _ left right => left.subjectTerms ++ right.subjectTerms
  | .equalTerm _ left right _ => [left, right]

def NamedJudgment.isEquality : NamedJudgment → Bool
  | .equalType _ _ _ => true
  | .equalTerm _ _ _ _ => true
  | .wellFormedContext _ => false
  | .wellFormedType _ _ => false
  | .hasType _ _ _ => false

def contextJudgment (context : NamedContext) : NamedJudgment :=
  .wellFormedContext context.bindings

def typeJudgment (context : NamedContext) (type : NamedType) :
    NamedJudgment :=
  .wellFormedType context.bindings type

def typingJudgment (context : NamedContext) (term : NamedTerm)
    (type : NamedType) : NamedJudgment :=
  .hasType context.bindings term type

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedJudgment
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedJudgment.context
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedType.subjectTerms
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedJudgment.subjectTerms
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedJudgment.isEquality
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.contextJudgment
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.typeJudgment
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.typingJudgment
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
