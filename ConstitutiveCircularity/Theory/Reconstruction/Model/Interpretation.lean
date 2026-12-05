import ConstitutiveCircularity.Theory.Reconstruction.ConstitutedJudgment
import ConstitutiveCircularity.Theory.Reconstruction.Model.SemanticAlgebra
import ConstitutiveCircularity.Theory.Model.CheckedRuleModel

/-!
# Proof-relevant interpretations of the six `K1p` judgment forms

Every satisfaction family is indexed by semantic values calculated from exact
source or constituted formations.  Exact predicate families transport the
retained witnesses along proof-relevant semantic agreements.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open ConstitutiveReconstruction

universe v

def k1pContextTypeDomain
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (semantics.Carrier (.type scope))

def k1pContextPolynomialDomain
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (semantics.Carrier (.polynomial scope))

def k1pContextTermTypeDomain
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (SemanticObject.product
      (semantics.Carrier (.term scope))
      (semantics.Carrier (.type scope)))

def k1pContextTypeEqualityDomain
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (SemanticObject.product
      (semantics.Carrier (.type scope))
      (semantics.Carrier (.type scope)))

def k1pContextTermEqualityDomain
    {theory : ReconstructibleTheory}
    (semantics : K1pSemanticAlgebra.{v} theory)
    (scope : Nat) : SemanticObject.{v} :=
  SemanticObject.product
    (semantics.Carrier (.context scope))
    (SemanticObject.product
      (semantics.Carrier (.term scope))
      (SemanticObject.product
        (semantics.Carrier (.term scope))
        (semantics.Carrier (.type scope))))

/-- Exact proof-relevant interpretation of the six judgment forms. -/
structure K1pInterpretation
    (theory : ReconstructibleTheory) where
  semanticAlgebra : K1pSemanticAlgebra.{v} theory
  contextFormation :
    (scope : Nat) →
      ExactPredicateFamily (semanticAlgebra.Carrier (.context scope))
  typeFormation :
    (scope : Nat) →
      ExactPredicateFamily
        (k1pContextTypeDomain semanticAlgebra scope)
  polynomialFormation :
    (scope : Nat) →
      ExactPredicateFamily
        (k1pContextPolynomialDomain semanticAlgebra scope)
  termTyping :
    (scope : Nat) →
      ExactPredicateFamily
        (k1pContextTermTypeDomain semanticAlgebra scope)
  typeEquality :
    (scope : Nat) →
      ExactPredicateFamily
        (k1pContextTypeEqualityDomain semanticAlgebra scope)
  termEquality :
    (scope : Nat) →
      ExactPredicateFamily
        (k1pContextTermEqualityDomain semanticAlgebra scope)

namespace K1pInterpretation

def ContextFormation
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.semanticAlgebra.Carrier (.context scope)).Carrier) :
    Type v :=
  (interpretation.contextFormation scope).Witness context

def TypeFormation
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.semanticAlgebra.Carrier (.context scope)).Carrier)
    (type :
      (interpretation.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.typeFormation scope).Witness (context, type)

def PolynomialFormation
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.semanticAlgebra.Carrier (.context scope)).Carrier)
    (code :
      (interpretation.semanticAlgebra.Carrier (.polynomial scope)).Carrier) :
    Type v :=
  (interpretation.polynomialFormation scope).Witness (context, code)

def TermTyping
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.semanticAlgebra.Carrier (.context scope)).Carrier)
    (term :
      (interpretation.semanticAlgebra.Carrier (.term scope)).Carrier)
    (type :
      (interpretation.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.termTyping scope).Witness (context, (term, type))

def TypeEquality
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.semanticAlgebra.Carrier (.context scope)).Carrier)
    (left right :
      (interpretation.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.typeEquality scope).Witness (context, (left, right))

def TermEquality
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {scope : Nat}
    (context :
      (interpretation.semanticAlgebra.Carrier (.context scope)).Carrier)
    (left right :
      (interpretation.semanticAlgebra.Carrier (.term scope)).Carrier)
    (type :
      (interpretation.semanticAlgebra.Carrier (.type scope)).Carrier) :
    Type v :=
  (interpretation.termEquality scope).Witness
    (context, (left, (right, type)))

end K1pInterpretation

/-- Satisfaction calculated from canonical source formations. -/
def SourceJudgmentSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory) :
    K1pJudgment theory.signature → Type v
  | .wellFormedContext context =>
      interpretation.ContextFormation
        (sourceContextMeaning interpretation.semanticAlgebra context)
  | .wellFormedType context type =>
      interpretation.TypeFormation
        (sourceContextMeaning interpretation.semanticAlgebra context)
        (sourceTypeMeaning interpretation.semanticAlgebra type)
  | .wellFormedPolynomial context code =>
      interpretation.PolynomialFormation
        (sourceContextMeaning interpretation.semanticAlgebra context)
        (sourcePolynomialMeaning interpretation.semanticAlgebra code)
  | .hasType context term type =>
      interpretation.TermTyping
        (sourceContextMeaning interpretation.semanticAlgebra context)
        (sourceTermMeaning interpretation.semanticAlgebra term)
        (sourceTypeMeaning interpretation.semanticAlgebra type)
  | .equalType context left right =>
      interpretation.TypeEquality
        (sourceContextMeaning interpretation.semanticAlgebra context)
        (sourceTypeMeaning interpretation.semanticAlgebra left)
        (sourceTypeMeaning interpretation.semanticAlgebra right)
  | .equalTerm context left right type =>
      interpretation.TermEquality
        (sourceContextMeaning interpretation.semanticAlgebra context)
        (sourceTermMeaning interpretation.semanticAlgebra left)
        (sourceTermMeaning interpretation.semanticAlgebra right)
        (sourceTypeMeaning interpretation.semanticAlgebra type)

/-- Satisfaction calculated directly from retained target formations. -/
def TargetJudgmentSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory) :
    K1pConstitutedJudgment theory.signature → Type v
  | .wellFormedContext context =>
      interpretation.ContextFormation
        (targetContextMeaning interpretation.semanticAlgebra context)
  | .wellFormedType context type =>
      interpretation.TypeFormation
        (targetContextMeaning interpretation.semanticAlgebra context)
        (targetTypeMeaning interpretation.semanticAlgebra type)
  | .wellFormedPolynomial context code =>
      interpretation.PolynomialFormation
        (targetContextMeaning interpretation.semanticAlgebra context)
        (targetPolynomialMeaning interpretation.semanticAlgebra code)
  | .hasType context term type =>
      interpretation.TermTyping
        (targetContextMeaning interpretation.semanticAlgebra context)
        (targetTermMeaning interpretation.semanticAlgebra term)
        (targetTypeMeaning interpretation.semanticAlgebra type)
  | .equalType context left right =>
      interpretation.TypeEquality
        (targetContextMeaning interpretation.semanticAlgebra context)
        (targetTypeMeaning interpretation.semanticAlgebra left)
        (targetTypeMeaning interpretation.semanticAlgebra right)
  | .equalTerm context left right type =>
      interpretation.TermEquality
        (targetContextMeaning interpretation.semanticAlgebra context)
        (targetTermMeaning interpretation.semanticAlgebra left)
        (targetTermMeaning interpretation.semanticAlgebra right)
        (targetTypeMeaning interpretation.semanticAlgebra type)

/-- Exact source-to-target satisfaction transport for a constituted source
judgment. -/
def constituteJudgmentSatisfactionTransport
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pJudgment theory.signature) :
    ExactTypeTransport
      (SourceJudgmentSatisfaction interpretation judgment)
      (TargetJudgmentSatisfaction interpretation
        (constituteJudgment judgment)) := by
  cases judgment <;> exact ExactTypeTransport.reflexive _

/-- Exact target-to-source satisfaction transport for a projected target
judgment. -/
def projectJudgmentSatisfactionTransport
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pConstitutedJudgment theory.signature) :
    ExactTypeTransport
      (TargetJudgmentSatisfaction interpretation judgment)
      (SourceJudgmentSatisfaction interpretation
        (projectJudgment judgment)) :=
  let sourceToReconstituted :=
    constituteJudgmentSatisfactionTransport interpretation
      (projectJudgment judgment)
  let reconstitutedToTarget : ExactTypeTransport
      (TargetJudgmentSatisfaction interpretation
        (constituteJudgment (projectJudgment judgment)))
      (TargetJudgmentSatisfaction interpretation judgment) :=
    ExactTypeTransport.ofEquality
      (congrArg (TargetJudgmentSatisfaction interpretation)
        (constitute_projectJudgment judgment))
  ExactTypeTransport.reverse
    (ExactTypeTransport.compose sourceToReconstituted reconstitutedToTarget)

/-- Transport source satisfaction along exact equality of source judgments. -/
def transportSourceJudgmentSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {left right : K1pJudgment theory.signature}
    (exact : left = right) :
    SourceJudgmentSatisfaction interpretation left →
      SourceJudgmentSatisfaction interpretation right :=
  exact ▸ id

theorem constituteJudgmentSatisfaction_natural
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    {left right : K1pJudgment theory.signature}
    (exact : left = right)
    (witness : SourceJudgmentSatisfaction interpretation left) :
    (constituteJudgmentSatisfactionTransport interpretation right).forward
        (transportCheckedSatisfaction exact witness) =
      transportCheckedSatisfaction
        (congrArg constituteJudgment exact)
        ((constituteJudgmentSatisfactionTransport interpretation
          left).forward witness) := by
  cases exact
  rfl

theorem exactTypeTransportOfEquality_forward
    {Index : Type}
    (Family : Index → Type v)
    {left right : Index}
    (exact : left = right)
    (witness : Family left) :
    (ExactTypeTransport.ofEquality (congrArg Family exact)).forward witness =
      transportCheckedSatisfaction exact witness := by
  cases exact
  rfl

/-- The source return is first proved with an independent returned index.  The
triangle equality makes the two target transports the image of the same
source equality, so the exact forward/backward law applies. -/
theorem sourceJudgmentSatisfactionTriangleReturn
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pJudgment theory.signature)
    {returned : K1pJudgment theory.signature}
    (returnedExact : returned = judgment)
    (targetExact :
      constituteJudgment returned = constituteJudgment judgment)
    (triangle :
      targetExact = congrArg constituteJudgment returnedExact)
    (witness : SourceJudgmentSatisfaction interpretation judgment) :
    let sourceToReconstituted :=
      constituteJudgmentSatisfactionTransport interpretation returned
    let reconstitutedToTarget : ExactTypeTransport
        (TargetJudgmentSatisfaction interpretation
          (constituteJudgment returned))
        (TargetJudgmentSatisfaction interpretation
          (constituteJudgment judgment)) :=
      ExactTypeTransport.ofEquality
        (congrArg (TargetJudgmentSatisfaction interpretation) targetExact)
    transportCheckedSatisfaction returnedExact
        ((ExactTypeTransport.reverse
          (ExactTypeTransport.compose sourceToReconstituted
            reconstitutedToTarget)).forward
          ((constituteJudgmentSatisfactionTransport interpretation
            judgment).forward witness)) =
      witness := by
  cases returnedExact
  have targetProofExact : targetExact = rfl := Subsingleton.elim _ _
  cases targetProofExact
  change
    (constituteJudgmentSatisfactionTransport interpretation judgment).backward
        ((constituteJudgmentSatisfactionTransport interpretation
          judgment).forward witness) =
      witness
  exact
    (constituteJudgmentSatisfactionTransport interpretation
      judgment).forwardBackward witness

/-- Projecting the satisfaction of a constituted source judgment and then
transporting its exact returned index recovers the received source witness. -/
theorem project_constituteJudgmentSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pJudgment theory.signature)
    (witness : SourceJudgmentSatisfaction interpretation judgment) :
    transportCheckedSatisfaction
        (project_constituteJudgment judgment)
        ((projectJudgmentSatisfactionTransport interpretation
          (constituteJudgment judgment)).forward
          ((constituteJudgmentSatisfactionTransport interpretation
            judgment).forward witness)) =
      witness := by
  let returned := projectJudgment (constituteJudgment judgment)
  let returnedExact : returned = judgment :=
    project_constituteJudgment judgment
  let targetExact :
      constituteJudgment returned = constituteJudgment judgment :=
    constitute_projectJudgment (constituteJudgment judgment)
  have triangle :
      targetExact = congrArg constituteJudgment returnedExact :=
    Subsingleton.elim _ _
  exact sourceJudgmentSatisfactionTriangleReturn interpretation judgment
    returnedExact targetExact triangle witness

/-- The canonical source satisfaction loop induced by constitution,
projection, and the exact returned source index. -/
def sourceJudgmentSatisfactionLoopTransport
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pJudgment theory.signature) :
    ExactTypeTransport
      (SourceJudgmentSatisfaction interpretation judgment)
      (SourceJudgmentSatisfaction interpretation judgment) :=
  ExactTypeTransport.compose
    (constituteJudgmentSatisfactionTransport interpretation judgment)
    (ExactTypeTransport.compose
      (projectJudgmentSatisfactionTransport interpretation
        (constituteJudgment judgment))
      (ExactTypeTransport.ofEquality
        (congrArg (SourceJudgmentSatisfaction interpretation)
          (project_constituteJudgment judgment))))

theorem sourceJudgmentSatisfactionLoop_forward
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pJudgment theory.signature)
    (witness : SourceJudgmentSatisfaction interpretation judgment) :
    (sourceJudgmentSatisfactionLoopTransport interpretation
      judgment).forward witness = witness := by
  unfold sourceJudgmentSatisfactionLoopTransport
  change
    (ExactTypeTransport.ofEquality
      (congrArg (SourceJudgmentSatisfaction interpretation)
        (project_constituteJudgment judgment))).forward
        ((projectJudgmentSatisfactionTransport interpretation
          (constituteJudgment judgment)).forward
          ((constituteJudgmentSatisfactionTransport interpretation
            judgment).forward witness)) = witness
  rw [exactTypeTransportOfEquality_forward]
  exact project_constituteJudgmentSatisfaction interpretation
    judgment witness

theorem sourceJudgmentSatisfactionLoop_backward
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pJudgment theory.signature)
    (witness : SourceJudgmentSatisfaction interpretation judgment) :
    (sourceJudgmentSatisfactionLoopTransport interpretation
      judgment).backward witness = witness :=
  ExactTypeTransport.backward_eq_of_forward_eq
    (sourceJudgmentSatisfactionLoopTransport interpretation judgment)
    (ExactTypeTransport.reflexive _)
    (sourceJudgmentSatisfactionLoop_forward interpretation judgment)
    witness

/-- Constituting a projected target satisfaction and applying the retained
target equality is exactly the backward/forward return of the same composite
transport. -/
theorem constitute_projectJudgmentSatisfaction
    {theory : ReconstructibleTheory}
    (interpretation : K1pInterpretation.{v} theory)
    (judgment : K1pConstitutedJudgment theory.signature)
    (witness : TargetJudgmentSatisfaction interpretation judgment) :
    let projected :=
      (projectJudgmentSatisfactionTransport interpretation judgment).forward
        witness
    let reconstituted :=
      (constituteJudgmentSatisfactionTransport interpretation
        (projectJudgment judgment)).forward projected
    transportCheckedSatisfaction (constitute_projectJudgment judgment)
      reconstituted = witness := by
  let sourceToReconstituted :=
    constituteJudgmentSatisfactionTransport interpretation
      (projectJudgment judgment)
  let reconstitutedToTarget : ExactTypeTransport
      (TargetJudgmentSatisfaction interpretation
        (constituteJudgment (projectJudgment judgment)))
      (TargetJudgmentSatisfaction interpretation judgment) :=
    ExactTypeTransport.ofEquality
      (congrArg (TargetJudgmentSatisfaction interpretation)
        (constitute_projectJudgment judgment))
  let composite := ExactTypeTransport.compose
    sourceToReconstituted reconstitutedToTarget
  calc
    transportCheckedSatisfaction (constitute_projectJudgment judgment)
        (sourceToReconstituted.forward (composite.backward witness)) =
      reconstitutedToTarget.forward
        (sourceToReconstituted.forward (composite.backward witness)) := by
          exact (exactTypeTransportOfEquality_forward
            (TargetJudgmentSatisfaction interpretation)
            (constitute_projectJudgment judgment)
            (sourceToReconstituted.forward
              (composite.backward witness))).symm
    _ = witness := composite.backwardForward witness

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pContextTypeDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pContextPolynomialDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pContextTermTypeDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pContextTypeEqualityDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pContextTermEqualityDomain
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pInterpretation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pInterpretation.ContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pInterpretation.TypeFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pInterpretation.PolynomialFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pInterpretation.TermTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pInterpretation.TypeEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pInterpretation.TermEquality
#print axioms ConstitutiveSearch.TheoryReconstruction.SourceJudgmentSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.TargetJudgmentSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteJudgmentSatisfactionTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.projectJudgmentSatisfactionTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.transportSourceJudgmentSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.constituteJudgmentSatisfaction_natural
#print axioms ConstitutiveSearch.TheoryReconstruction.exactTypeTransportOfEquality_forward
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceJudgmentSatisfactionTriangleReturn
#print axioms ConstitutiveSearch.TheoryReconstruction.project_constituteJudgmentSatisfaction
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceJudgmentSatisfactionLoopTransport
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceJudgmentSatisfactionLoop_forward
#print axioms ConstitutiveSearch.TheoryReconstruction.sourceJudgmentSatisfactionLoop_backward
#print axioms ConstitutiveSearch.TheoryReconstruction.constitute_projectJudgmentSatisfaction
/- AXIOM_AUDIT_END -/
