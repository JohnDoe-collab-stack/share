import ConstitutiveCircularity.Reference.ReconstructiveDependent.Substitution

/-!
# Reified judgments of the independent reference

All judgment forms are positively enumerated.  Contexts, types, terms and
polynomial codes remain the exact intrinsically scoped objects produced
upstream; the judgment layer neither repairs nor reindexes them.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

/-- Judgments of the first reconstructible strictly-positive fragment. -/
inductive ReferenceJudgment (signature : ReferenceSignature) : Type
  | wellFormedContext {scope} :
      ReferenceContext signature scope → ReferenceJudgment signature
  | wellFormedType {scope} :
      ReferenceContext signature scope →
      ReferenceType signature scope → ReferenceJudgment signature
  | wellFormedPolynomial {scope} :
      ReferenceContext signature scope →
      ReferencePolynomial signature scope → ReferenceJudgment signature
  | hasType {scope} :
      ReferenceContext signature scope →
      ReferenceTerm signature scope →
      ReferenceType signature scope → ReferenceJudgment signature
  | equalType {scope} :
      ReferenceContext signature scope →
      ReferenceType signature scope →
      ReferenceType signature scope → ReferenceJudgment signature
  | equalTerm {scope} :
      ReferenceContext signature scope →
      ReferenceTerm signature scope →
      ReferenceTerm signature scope →
      ReferenceType signature scope → ReferenceJudgment signature

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceJudgment
/- AXIOM_AUDIT_END -/
