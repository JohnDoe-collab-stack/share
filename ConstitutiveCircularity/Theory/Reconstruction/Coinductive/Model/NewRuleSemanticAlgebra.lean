import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.ExtendedBaseRuleSemanticAlgebra

/-!
# Semantic operations for the seven genuinely coinductive rules

The meanings of `nu`, `out` and `coiter` are evaluations of their exact
positive formation trees.  The seven fields then consume the ordered premise
receipts of the corresponding new rule, one constructor at a time.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe v

/-- Meaning of one received coinductive type former. -/
def k1InfinityNuMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (symbol : Fin theory.signature.coalgebraCount) :
    (semantics.Carrier (.type scope)).Carrier :=
  k1InfinitySourceTypeMeaning semantics (.nu symbol)

/-- Meaning of one received destructor formation. -/
def k1InfinityOutMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (symbol : Fin theory.signature.coalgebraCount)
    (value : K1InfinityRawTerm theory.signature scope) :
    (semantics.Carrier (.term scope)).Carrier :=
  k1InfinitySourceTermMeaning semantics (.out symbol value)

/-- Meaning of one received coiteration formation. -/
def k1InfinityCoiterMeaning
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    {scope : Nat}
    (symbol : Fin theory.signature.coalgebraCount)
    (carrier : K1InfinityRawType theory.signature scope)
    (step seed : K1InfinityRawTerm theory.signature scope) :
    (semantics.Carrier (.term scope)).Carrier :=
  k1InfinitySourceTermMeaning semantics
    (.coiter symbol carrier step seed)

/-- Semantic operations for exactly the seven rule constructors introduced by
the coinductive extension. -/
structure K1InfinityNewRuleSemanticAlgebra
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory) where
  typeNuSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.signature.coalgebraCount) →
    K1InfinityRuleSatisfaction interpretation (.typeNu context symbol)
  outSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.signature.coalgebraCount) →
    (value : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation (.out context symbol value)
  coiterSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.signature.coalgebraCount) →
    (carrier : K1InfinityRawType theory.signature scope) →
    (step seed : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.coiter context symbol carrier step seed)
  betaOutCoiterSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.signature.coalgebraCount) →
    (carrier : K1InfinityRawType theory.signature scope) →
    (step seed : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.betaOutCoiter context symbol carrier step seed)
  outCongruenceSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.signature.coalgebraCount) →
    (left right : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.outCongruence context symbol left right)
  coiterStepCongruenceSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.signature.coalgebraCount) →
    (carrier : K1InfinityRawType theory.signature scope) →
    (left right seed : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.coiterStepCongruence context symbol carrier left right seed)
  coiterSeedCongruenceSatisfaction : {scope : Nat} →
    (context : K1InfinityContext theory.signature scope) →
    (symbol : Fin theory.signature.coalgebraCount) →
    (carrier : K1InfinityRawType theory.signature scope) →
    (step left right : K1InfinityRawTerm theory.signature scope) →
    K1InfinityRuleSatisfaction interpretation
      (.coiterSeedCongruence context symbol carrier step left right)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityNuMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityOutMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityCoiterMeaning
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityNewRuleSemanticAlgebra
/- AXIOM_AUDIT_END -/
