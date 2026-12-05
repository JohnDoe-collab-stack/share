import ConstitutiveCircularity.Reference.ReconstructiveDependent.RawSignature

/-!
# Independent intrinsically scoped formations

These four mutually generated families are authored before every import of the
canonical reconstruction.  They provide the checked, scope-indexed side of the
independent serialized reference.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

mutual
  /-- Intrinsically scoped type formations. -/
  inductive ReferenceType
      (signature : ReferenceSignature) : Nat → Type
    | empty {scope} : ReferenceType signature scope
    | unit {scope} : ReferenceType signature scope
    | pi {scope} :
        ReferenceType signature scope →
        ReferenceType signature (scope + 1) →
        ReferenceType signature scope
    | sigma {scope} :
        ReferenceType signature scope →
        ReferenceType signature (scope + 1) →
        ReferenceType signature scope
    | sum {scope} :
        ReferenceType signature scope →
        ReferenceType signature scope →
        ReferenceType signature scope
    | identity {scope} :
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceType signature scope
    | relation {scope}
        (symbol : Fin signature.relationCount) :
        ReferenceRelationArguments signature scope
          (signature.relationArity symbol) →
        ReferenceType signature scope
    | w {scope} :
        ReferencePolynomial signature scope →
        ReferenceType signature scope

  /-- Intrinsically scoped term formations.  Typing is supplied later by
  reified rules; scope correctness is already enforced here. -/
  inductive ReferenceTerm
      (signature : ReferenceSignature) : Nat → Type
    | variable {scope} : Fin scope → ReferenceTerm signature scope
    | emptyElim {scope} :
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | unitIntro {scope} : ReferenceTerm signature scope
    | unitElim {scope} :
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | abstraction {scope} :
        ReferenceType signature scope →
        ReferenceTerm signature (scope + 1) →
        ReferenceTerm signature scope
    | application {scope} :
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | pair {scope} :
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | first {scope} :
        ReferenceTerm signature scope → ReferenceTerm signature scope
    | second {scope} :
        ReferenceTerm signature scope → ReferenceTerm signature scope
    | left {scope} :
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | right {scope} :
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | sumElim {scope} :
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature (scope + 1) →
        ReferenceTerm signature (scope + 1) →
        ReferenceTerm signature scope
    | refl {scope} :
        ReferenceTerm signature scope → ReferenceTerm signature scope
    | identityElim {scope} :
        ReferenceType signature (scope + 2) →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | wSup {scope} :
        ReferencePolynomial signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | polynomialMap {scope} :
        ReferencePolynomial signature scope →
        ReferenceType signature scope →
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope
    | wRec {scope} :
        ReferencePolynomial signature scope →
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope →
        ReferenceTerm signature scope

  /-- A relation receives exactly its declared number of arguments.  Every
  argument retains its authorizing type next to its term. -/
  inductive ReferenceRelationArguments
      (signature : ReferenceSignature) : Nat → Nat → Type
    | nil {scope} : ReferenceRelationArguments signature scope 0
    | cons {scope arity} :
        ReferenceType signature scope →
        ReferenceTerm signature scope →
        ReferenceRelationArguments signature scope arity →
        ReferenceRelationArguments signature scope (arity + 1)

  /-- Finitary strictly-positive polynomial codes.  Recursive positions occur
  only through `recursive`; the dependent product body is formed under one
  explicitly bound variable. -/
  inductive ReferencePolynomial
      (signature : ReferenceSignature) : Nat → Type
    | constant {scope} :
        ReferenceType signature scope → ReferencePolynomial signature scope
    | recursive {scope} : ReferencePolynomial signature scope
    | sum {scope} :
        ReferencePolynomial signature scope →
        ReferencePolynomial signature scope →
        ReferencePolynomial signature scope
    | product {scope} :
        ReferenceType signature scope →
        ReferencePolynomial signature (scope + 1) →
        ReferencePolynomial signature scope
end

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferencePolynomial
/- AXIOM_AUDIT_END -/
