import ConstitutiveCircularity.Theory.Reconstruction.Quotient.BaseRuleEmbedding

/-!
# Internal factorization witnesses for effective quotients

The two public constructors below do not turn judgmental equality into
identity.  They apply the two calculated quotient rules whose proof terms are
fixed by the presentation.  The beta term consumes the retained
right-inverse and completeness terms before applying `respects`; the
uniqueness term transports the received commutation witness by `J` along the
retained right-inverse path.

The formation and typing derivations are received in their exact calculated
order.  The later erasure translation must realize these two rules in `K1p`
from the derivations stored by the selected presentation.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

/-- Produce the internal identity witnessing beta on a quotient class. -/
def deriveQuotientClassBetaIdentity
    (theory : K1qTheory)
    {scope : Nat}
    (context : K1qContext theory.signature scope)
    (symbol : Fin theory.signature.presentationCount)
    (result : K1qRawType theory.signature scope)
    (map respects source : K1qRawTerm theory.signature scope)
    (contextFormation : K1qChecking.Derivation theory.signature
      (.wellFormedContext context))
    (identityFormation : K1qChecking.Derivation theory.signature
      (.wellFormedType context
        (.identity result
          (.quotientElim symbol result map respects
            (.quotientClass symbol source))
          (.application map source))))
    (resultFormation : K1qChecking.Derivation theory.signature
      (.wellFormedType context result))
    (mapTyping : K1qChecking.Derivation theory.signature
      (.hasType context map
        (quotientMapType theory.signature symbol result)))
    (respectsTyping : K1qChecking.Derivation theory.signature
      (.hasType context respects
        (quotientRespectsType theory.signature symbol result map)))
    (sourceTyping : K1qChecking.Derivation theory.signature
      (.hasType context source
        (k1qPresentationSource theory.signature symbol scope))) :
    K1qChecking.Derivation theory.signature
      (.hasType context
        (quotientClassBetaProof theory.signature symbol respects source)
        (.identity result
          (.quotientElim symbol result map respects
            (.quotientClass symbol source))
          (.application map source))) :=
  theory.applyRule
    (.quotientClassBetaIdentity context symbol result map respects source)
    (.cons contextFormation
      (.cons identityFormation
        (.cons resultFormation
          (.cons mapTyping
            (.cons respectsTyping (.cons sourceTyping .nil))))))

/-- Produce the internal pointwise uniqueness witness for a factorization. -/
def deriveQuotientFactorizationUnique
    (theory : K1qTheory)
    {scope : Nat}
    (context : K1qContext theory.signature scope)
    (symbol : Fin theory.signature.presentationCount)
    (result : K1qRawType theory.signature scope)
    (map candidate commutes normal : K1qRawTerm theory.signature scope)
    (contextFormation : K1qChecking.Derivation theory.signature
      (.wellFormedContext context))
    (identityFormation : K1qChecking.Derivation theory.signature
      (.wellFormedType context
        (.identity result (.application candidate normal)
          (quotientCanonicalFactorizationValue theory.signature symbol map
            normal))))
    (resultFormation : K1qChecking.Derivation theory.signature
      (.wellFormedType context result))
    (mapTyping : K1qChecking.Derivation theory.signature
      (.hasType context map
        (quotientMapType theory.signature symbol result)))
    (candidateTyping : K1qChecking.Derivation theory.signature
      (.hasType context candidate
        (quotientFactorizationCandidateType theory.signature symbol result)))
    (commutesTyping : K1qChecking.Derivation theory.signature
      (.hasType context commutes
        (quotientFactorizationCommutesType theory.signature symbol result map
          candidate)))
    (normalTyping : K1qChecking.Derivation theory.signature
      (.hasType context normal
        (k1qPresentationNormal theory.signature symbol scope))) :
    K1qChecking.Derivation theory.signature
      (.hasType context
        (quotientFactorizationUniqueProof theory.signature symbol result map
          candidate commutes normal)
        (.identity result (.application candidate normal)
          (quotientCanonicalFactorizationValue theory.signature symbol map
            normal))) :=
  theory.applyRule
    (.quotientFactorizationUnique context symbol result map candidate commutes
      normal)
    (.cons contextFormation
      (.cons identityFormation
        (.cons resultFormation
          (.cons mapTyping
            (.cons candidateTyping
              (.cons commutesTyping (.cons normalTyping .nil)))))))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.deriveQuotientClassBetaIdentity
#print axioms ConstitutiveSearch.TheoryReconstruction.deriveQuotientFactorizationUnique
/- AXIOM_AUDIT_END -/
