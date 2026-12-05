import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.BaseConservativity
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.RenamingAdmissibility

/-!
# Transport of received signature polynomials

The closed P12 formation received in `K1InfinitySignature` is first transported
through the exact base theory morphism. A typed `K1Infinity` renaming then
consumes the formation of the target context. No checker is rerun and no
formation is reconstructed from the raw polynomial code alone.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1InfinityChecking K1InfinityRuleSupport

/-- Canonical checked formation of the empty `K1Infinity` context. -/
def emptyK1InfinityContextFormation
    {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    Derivation signature
      (.wellFormedContext (.empty : K1InfinityContext signature 0)) :=
  .apply (K1InfinityChecking.acceptedRule signature .contextEmpty) .nil

/-- The unique typed renaming from the empty context consumes the received
formation of its target. Its variable receipts are discharged by `Fin.elim0`. -/
def emptyK1InfinityTypedRenaming
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (contextFormation : Derivation signature (.wellFormedContext context)) :
    K1InfinityTypedRenaming signature
      (.empty : K1InfinityContext signature 0) context where
  map := fun index => Fin.elim0 index
  sourceFormation := emptyK1InfinityContextFormation signature
  targetFormation := contextFormation
  variableTyping := fun index => Fin.elim0 index

theorem emptyK1InfinityTypedRenaming_map
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    {scope : Nat} (context : K1InfinityContext signature scope)
    (contextFormation : Derivation signature (.wellFormedContext context)) :
    (emptyK1InfinityTypedRenaming context contextFormation).map =
      (fun index => Fin.elim0 index) :=
  rfl

/-- Exact injection of the formation receipt stored in the P12 signature. -/
def embeddedSignaturePolynomialFormation
    (theory : K1InfinityTheory)
    (symbol : Fin theory.signature.coalgebraCount) :
    Derivation theory.signature
      (.wellFormedPolynomial
        (.empty : K1InfinityContext theory.signature 0)
        (embedK1pInK1InfinityPolynomial theory.signature
          (theory.signature.polynomial symbol))) :=
  embedK1pInK1InfinityDerivation theory
    (theory.signature.polynomialFormed symbol)

/-- The polynomial calculated by the empty-to-context renaming is exactly the
polynomial selected by `coinductivePolynomialAt`. -/
theorem signaturePolynomialRenamingExact
    (theory : K1InfinityTheory)
    {scope : Nat} (context : K1InfinityContext theory.signature scope)
    (contextFormation :
      Derivation theory.signature (.wellFormedContext context))
    (symbol : Fin theory.signature.coalgebraCount) :
    (embedK1pInK1InfinityPolynomial theory.signature
        (theory.signature.polynomial symbol)).rename
        (emptyK1InfinityTypedRenaming context contextFormation).map =
      coinductivePolynomialAt context symbol := by
  rw [emptyK1InfinityTypedRenaming_map]
  unfold coinductivePolynomialAt basePolynomialAt
  exact (embedK1pInK1InfinityPolynomial_rename theory.signature
    (fun index => Fin.elim0 index)
    (theory.signature.polynomial symbol)).symm

/-- Transport a received closed polynomial formation into an arbitrary formed
`K1Infinity` context. The construction consumes both provenance authorities:
the original `polynomialFormed` receipt and the target context formation. -/
def signaturePolynomialFormationAt
    (theory : K1InfinityTheory)
    {scope : Nat} (context : K1InfinityContext theory.signature scope)
    (contextFormation :
      Derivation theory.signature (.wellFormedContext context))
    (symbol : Fin theory.signature.coalgebraCount) :
    Derivation theory.signature
      (.wellFormedPolynomial context (coinductivePolynomialAt context symbol)) :=
  let typed := emptyK1InfinityTypedRenaming context contextFormation
  let renamed := renameK1InfinityDerivationAt
    (judgment := .wellFormedPolynomial
      (.empty : K1InfinityContext theory.signature 0)
      (embedK1pInK1InfinityPolynomial theory.signature
        (theory.signature.polynomial symbol)))
    context typed (embeddedSignaturePolynomialFormation theory symbol)
  transportK1InfinityDerivation
    (congrArg (K1InfinityJudgment.wellFormedPolynomial context)
      (signaturePolynomialRenamingExact theory context contextFormation symbol))
    renamed

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.emptyK1InfinityContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.emptyK1InfinityTypedRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.emptyK1InfinityTypedRenaming_map
#print axioms ConstitutiveSearch.TheoryReconstruction.embeddedSignaturePolynomialFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.signaturePolynomialRenamingExact
#print axioms ConstitutiveSearch.TheoryReconstruction.signaturePolynomialFormationAt
/- AXIOM_AUDIT_END -/
