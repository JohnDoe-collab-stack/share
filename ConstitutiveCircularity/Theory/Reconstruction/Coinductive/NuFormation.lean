import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.SignaturePolynomialTransport

/-!
# Canonical formation and computation authorities for `nu`

Formation of a coinductive type consumes the transported signature-polynomial
receipt. Canonical coiteration consumes the resulting `nu` formation and the
ordered `CoiterationFormationReceipt`. The computation rule reuses the same
indexed carrier, step and seed authorities.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1InfinityChecking K1InfinityRuleSupport

/-- Canonical formation of `nu F` in a received formed context. -/
def formSignatureNu
    (theory : K1InfinityTheory)
    {scope : Nat} (context : K1InfinityContext theory.signature scope)
    (contextFormation :
      Derivation theory.signature (.wellFormedContext context))
    (symbol : Fin theory.signature.coalgebraCount) :
    Derivation theory.signature (.wellFormedType context (.nu symbol)) :=
  .apply
    (K1InfinityChecking.acceptedRule theory.signature
      (.typeNu context symbol))
    (.cons contextFormation
      (.cons
        (signaturePolynomialFormationAt theory context contextFormation symbol)
        .nil))

theorem formSignatureNu_check_exact
    (theory : K1InfinityTheory)
    {scope : Nat} (context : K1InfinityContext theory.signature scope)
    (contextFormation :
      Derivation theory.signature (.wellFormedContext context))
    (symbol : Fin theory.signature.coalgebraCount) :
    K1InfinityChecking.checkDerivation theory.signature
        ((theory.ruleSystem).encodeDerivationCode
          (formSignatureNu theory context contextFormation symbol)) =
      some ⟨.wellFormedType context (.nu symbol),
        formSignatureNu theory context contextFormation symbol⟩ :=
  K1InfinityChecking.checkDerivation_encode theory.signature _

/-- Canonical coiteration built from the exact receipt extracted for the same
carrier, step and seed. Its first two premises are the context and `nu`
formations produced by the preceding constitutive chain. -/
def canonicalCheckedCoiteration
    (theory : K1InfinityTheory)
    {scope : Nat} (context : K1InfinityContext theory.signature scope)
    (contextFormation :
      Derivation theory.signature (.wellFormedContext context))
    (symbol : Fin theory.signature.coalgebraCount)
    (carrier : K1InfinityRawType theory.signature scope)
    (step seed : K1InfinityRawTerm theory.signature scope)
    (receipt : CoiterationFormationReceipt context symbol carrier step seed) :
    Derivation theory.signature
        (.hasType context (.coiter symbol carrier step seed) (.nu symbol)) ×
      CoiterationFormationReceipt context symbol carrier step seed :=
  checkedCoiteration context symbol carrier step seed
    (.cons contextFormation
      (.cons (formSignatureNu theory context contextFormation symbol)
        (.cons receipt.carrierFormed
          (.cons receipt.stepTyped (.cons receipt.seedTyped .nil)))))

/-- The exact endpoint authorities required by the destructor/coiterator
computation rule. Their indices force the same symbol, carrier, step, seed and
polynomial action as the conclusion. -/
structure DestructorCoiterationEndpoints
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope) where
  leftTyped : Derivation signature
    (.hasType context (.out symbol (.coiter symbol carrier step seed))
      ((coinductivePolynomialAt context symbol).action (.nu symbol)))
  rightTyped : Derivation signature
    (.hasType context (betaRight context symbol carrier step seed)
      ((coinductivePolynomialAt context symbol).action (.nu symbol)))

/-- Apply the computation rule using the endpoint authorities and the same
ordered formation receipt. No layer result is accepted as a free annotation. -/
def canonicalDestructorCoiterationComputation
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope)
    (receipt : CoiterationFormationReceipt context symbol carrier step seed)
    (endpoints :
      DestructorCoiterationEndpoints context symbol carrier step seed) :
    Derivation signature
      (.equalTerm context
        (.out symbol (.coiter symbol carrier step seed))
        (betaRight context symbol carrier step seed)
        ((coinductivePolynomialAt context symbol).action (.nu symbol))) :=
  .apply
    (K1InfinityChecking.acceptedRule signature
      (.betaOutCoiter context symbol carrier step seed))
    (.cons endpoints.leftTyped
      (.cons endpoints.rightTyped
        (.cons receipt.carrierFormed
          (.cons receipt.stepTyped (.cons receipt.seedTyped .nil)))))

theorem canonicalDestructorCoiterationComputation_check_exact
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (symbol : Fin signature.coalgebraCount)
    (carrier : K1InfinityRawType signature scope)
    (step seed : K1InfinityRawTerm signature scope)
    (receipt : CoiterationFormationReceipt context symbol carrier step seed)
    (endpoints :
      DestructorCoiterationEndpoints context symbol carrier step seed) :
    K1InfinityChecking.checkDerivation signature
        ((k1InfinityRuleSystem signature).encodeDerivationCode
          (canonicalDestructorCoiterationComputation context symbol carrier
            step seed receipt endpoints)) =
      some ⟨_, canonicalDestructorCoiterationComputation context symbol carrier
        step seed receipt endpoints⟩ :=
  K1InfinityChecking.checkDerivation_encode signature _

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.formSignatureNu
#print axioms ConstitutiveSearch.TheoryReconstruction.formSignatureNu_check_exact
#print axioms ConstitutiveSearch.TheoryReconstruction.canonicalCheckedCoiteration
#print axioms ConstitutiveSearch.TheoryReconstruction.DestructorCoiterationEndpoints
#print axioms ConstitutiveSearch.TheoryReconstruction.canonicalDestructorCoiterationComputation
#print axioms ConstitutiveSearch.TheoryReconstruction.canonicalDestructorCoiterationComputation_check_exact
/- AXIOM_AUDIT_END -/
