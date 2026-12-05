import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Model.EnvironmentAlgebra

/-!
# Proof-relevant interpretations of the six `K1Infinity` judgment forms

Every satisfaction family is indexed by semantic values calculated from exact
source or constituted formations.  Exact predicate families transport the
retained witnesses along proof-relevant semantic agreements.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe v

def k1InfinityContextTypeDomain
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (semantics.Carrier (.type scope))

def k1InfinityContextPolynomialDomain
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (semantics.Carrier (.polynomial scope))

def k1InfinityContextTermTypeDomain
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (SemanticObject.product
      (semantics.Carrier (.term scope))
      (semantics.Carrier (.type scope)))

def k1InfinityContextTypeEqualityDomain
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (SemanticObject.product
      (semantics.Carrier (.type scope))
      (semantics.Carrier (.type scope)))

def k1InfinityContextTermEqualityDomain
    {theory : K1InfinityTheory}
    (semantics : K1InfinitySemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (SemanticObject.product
      (semantics.Carrier (.term scope))
      (SemanticObject.product
        (semantics.Carrier (.term scope))
        (semantics.Carrier (.type scope))))

/-- Exact proof-relevant interpretation of the six judgment forms. -/
structure K1InfinityInterpretation
    (theory : K1InfinityTheory) where
  environment : K1InfinityEnvironmentAlgebra.{v} theory
  contextFormation :
    (scope : Nat) →
      ExactPredicateFamily (environment.semanticAlgebra.Carrier (.context scope))
  typeFormation :
    (scope : Nat) →
      ExactPredicateFamily
        (k1InfinityContextTypeDomain environment.semanticAlgebra scope)
  polynomialFormation :
    (scope : Nat) →
      ExactPredicateFamily
        (k1InfinityContextPolynomialDomain environment.semanticAlgebra scope)
  termTyping :
    (scope : Nat) →
      ExactPredicateFamily
        (k1InfinityContextTermTypeDomain environment.semanticAlgebra scope)
  typeEquality :
    (scope : Nat) →
      ExactPredicateFamily
        (k1InfinityContextTypeEqualityDomain environment.semanticAlgebra scope)
  termEquality :
    (scope : Nat) →
      ExactPredicateFamily
        (k1InfinityContextTermEqualityDomain environment.semanticAlgebra scope)

namespace K1InfinityInterpretation

def ContextFormation
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.environment.semanticAlgebra.Carrier (.context scope)).Carrier) :
    Type v :=
  (interpretation.contextFormation scope).Witness context

def TypeFormation
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.environment.semanticAlgebra.Carrier (.context scope)).Carrier)
    (type :
      (interpretation.environment.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.typeFormation scope).Witness (context, type)

def PolynomialFormation
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.environment.semanticAlgebra.Carrier (.context scope)).Carrier)
    (code :
      (interpretation.environment.semanticAlgebra.Carrier (.polynomial scope)).Carrier) :
    Type v :=
  (interpretation.polynomialFormation scope).Witness (context, code)

def TermTyping
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.environment.semanticAlgebra.Carrier (.context scope)).Carrier)
    (term :
      (interpretation.environment.semanticAlgebra.Carrier (.term scope)).Carrier)
    (type :
      (interpretation.environment.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.termTyping scope).Witness (context, (term, type))

def TypeEquality
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.environment.semanticAlgebra.Carrier (.context scope)).Carrier)
    (left right :
      (interpretation.environment.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.typeEquality scope).Witness (context, (left, right))

def TermEquality
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.environment.semanticAlgebra.Carrier (.context scope)).Carrier)
    (left right :
      (interpretation.environment.semanticAlgebra.Carrier (.term scope)).Carrier)
    (type :
      (interpretation.environment.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.termEquality scope).Witness
    (context, (left, (right, type)))

end K1InfinityInterpretation

/-- Satisfaction calculated from canonical source formations. -/
def K1InfinitySourceJudgmentSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory) :
    K1InfinityJudgment theory.signature → Type v
  | .wellFormedContext context =>
      interpretation.ContextFormation
        (k1InfinitySourceContextMeaning interpretation.environment.semanticAlgebra context)
  | .wellFormedType context type =>
      interpretation.TypeFormation
        (k1InfinitySourceContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinitySourceTypeMeaning interpretation.environment.semanticAlgebra type)
  | .wellFormedPolynomial context code =>
      interpretation.PolynomialFormation
        (k1InfinitySourceContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinitySourcePolynomialMeaning interpretation.environment.semanticAlgebra code)
  | .hasType context term type =>
      interpretation.TermTyping
        (k1InfinitySourceContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinitySourceTermMeaning interpretation.environment.semanticAlgebra term)
        (k1InfinitySourceTypeMeaning interpretation.environment.semanticAlgebra type)
  | .equalType context left right =>
      interpretation.TypeEquality
        (k1InfinitySourceContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinitySourceTypeMeaning interpretation.environment.semanticAlgebra left)
        (k1InfinitySourceTypeMeaning interpretation.environment.semanticAlgebra right)
  | .equalTerm context left right type =>
      interpretation.TermEquality
        (k1InfinitySourceContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinitySourceTermMeaning interpretation.environment.semanticAlgebra left)
        (k1InfinitySourceTermMeaning interpretation.environment.semanticAlgebra right)
        (k1InfinitySourceTypeMeaning interpretation.environment.semanticAlgebra type)

/-- Satisfaction calculated directly from retained target formations. -/
def K1InfinityTargetJudgmentSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory) :
    K1InfinityConstitutedJudgment theory.objectSignature → Type v
  | .wellFormedContext context =>
      interpretation.ContextFormation
        (k1InfinityTargetContextMeaning interpretation.environment.semanticAlgebra context)
  | .wellFormedType context type =>
      interpretation.TypeFormation
        (k1InfinityTargetContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinityTargetTypeMeaning interpretation.environment.semanticAlgebra type)
  | .wellFormedPolynomial context code =>
      interpretation.PolynomialFormation
        (k1InfinityTargetContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinityTargetPolynomialMeaning interpretation.environment.semanticAlgebra code)
  | .hasType context term type =>
      interpretation.TermTyping
        (k1InfinityTargetContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinityTargetTermMeaning interpretation.environment.semanticAlgebra term)
        (k1InfinityTargetTypeMeaning interpretation.environment.semanticAlgebra type)
  | .equalType context left right =>
      interpretation.TypeEquality
        (k1InfinityTargetContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinityTargetTypeMeaning interpretation.environment.semanticAlgebra left)
        (k1InfinityTargetTypeMeaning interpretation.environment.semanticAlgebra right)
  | .equalTerm context left right type =>
      interpretation.TermEquality
        (k1InfinityTargetContextMeaning interpretation.environment.semanticAlgebra context)
        (k1InfinityTargetTermMeaning interpretation.environment.semanticAlgebra left)
        (k1InfinityTargetTermMeaning interpretation.environment.semanticAlgebra right)
        (k1InfinityTargetTypeMeaning interpretation.environment.semanticAlgebra type)

/-- Exact source-to-target satisfaction transport for a constituted source
judgment. -/
def constituteK1InfinityJudgmentSatisfactionTransport
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (judgment : K1InfinityJudgment theory.signature) :
    ExactTypeTransport
      (K1InfinitySourceJudgmentSatisfaction interpretation judgment)
      (K1InfinityTargetJudgmentSatisfaction interpretation
        (constituteK1InfinityJudgment judgment)) := by
  cases judgment <;> exact ExactTypeTransport.reflexive _

/-- Exact target-to-source satisfaction transport for a projected target
judgment. -/
def projectK1InfinityJudgmentSatisfactionTransport
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    (judgment : K1InfinityConstitutedJudgment theory.objectSignature) :
    ExactTypeTransport
      (K1InfinityTargetJudgmentSatisfaction interpretation judgment)
      (K1InfinitySourceJudgmentSatisfaction interpretation
        (projectK1InfinityJudgment judgment)) :=
  let sourceToReconstituted :=
    constituteK1InfinityJudgmentSatisfactionTransport interpretation
      (projectK1InfinityJudgment judgment)
  let reconstitutedToTarget : ExactTypeTransport
      (K1InfinityTargetJudgmentSatisfaction interpretation
        (constituteK1InfinityJudgment (projectK1InfinityJudgment judgment)))
      (K1InfinityTargetJudgmentSatisfaction interpretation judgment) :=
    ExactTypeTransport.ofEquality
      (congrArg (K1InfinityTargetJudgmentSatisfaction interpretation)
        (constitute_projectK1InfinityJudgment judgment))
  ExactTypeTransport.reverse
    (ExactTypeTransport.compose sourceToReconstituted reconstitutedToTarget)

/-- Transport source satisfaction along exact equality of source judgments. -/
def transportK1InfinitySourceJudgmentSatisfaction
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {left right : K1InfinityJudgment theory.signature}
    (exact : left = right) :
    K1InfinitySourceJudgmentSatisfaction interpretation left →
      K1InfinitySourceJudgmentSatisfaction interpretation right :=
  exact ▸ id

theorem constituteK1InfinityJudgmentSatisfaction_natural
    {theory : K1InfinityTheory}
    (interpretation : K1InfinityInterpretation.{v} theory)
    {left right : K1InfinityJudgment theory.signature}
    (exact : left = right)
    (witness : K1InfinitySourceJudgmentSatisfaction interpretation left) :
    (constituteK1InfinityJudgmentSatisfactionTransport interpretation right).forward
        (transportCheckedSatisfaction exact witness) =
      transportCheckedSatisfaction
        (congrArg constituteK1InfinityJudgment exact)
        ((constituteK1InfinityJudgmentSatisfactionTransport interpretation
          left).forward witness) := by
  cases exact
  rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityContextTypeDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityContextPolynomialDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityContextTermTypeDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityContextTypeEqualityDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityContextTermEqualityDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInterpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInterpretation.ContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInterpretation.TypeFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInterpretation.PolynomialFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInterpretation.TermTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInterpretation.TypeEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityInterpretation.TermEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySourceJudgmentSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTargetJudgmentSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityJudgmentSatisfactionTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.projectK1InfinityJudgmentSatisfactionTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.transportK1InfinitySourceJudgmentSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteK1InfinityJudgmentSatisfaction_natural
/- AXIOM_AUDIT_END -/
