import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.Signature

/-! # Exact independent inventory of the 32 `K₁∞` syntax formers -/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

inductive ReferenceCoinductiveFormerCode
    (signature : ReferenceCoinductiveSignature) : Type
  | typeEmpty
  | typeUnit
  | typePi
  | typeSigma
  | typeSum
  | typeIdentity
  | typeRelation (symbol : Fin signature.base.relationCount)
  | typeW
  | typeNu (symbol : Fin signature.coalgebraCount)
  | termVariable
  | termEmptyElim
  | termUnit
  | termUnitElim
  | termAbstraction
  | termApplication
  | termPair
  | termFirst
  | termSecond
  | termLeft
  | termRight
  | termSumElim
  | termRefl
  | termIdentityElim
  | termWSup
  | termPolynomialMap
  | termWRec
  | termOut (symbol : Fin signature.coalgebraCount)
  | termCoiter (symbol : Fin signature.coalgebraCount)
  | polynomialConstant
  | polynomialRecursive
  | polynomialSum
  | polynomialProduct
  deriving DecidableEq

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveFormerCode
/- AXIOM_AUDIT_END -/
