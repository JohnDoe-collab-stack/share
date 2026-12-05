import ConstitutiveCircularity.Theory.Reconstruction.FormationInversion
import ConstitutiveCircularity.Theory.Reconstruction.Compatibility.K0ImageSubstitution

/-!
# Derived compilation of contextual `K₀` rules

The first compiler component closes the non-definitionally identical family
premise case. A source family formation stores only the typing of each
argument. The proof-relevant target relation stores both formation and typing
at every position. Formation is extracted from the exact received typing, and
the original typing derivation is retained immediately after it.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

/-- Constructor equation exposed without simplifying proof-relevant list
indices through an ambient tactic. -/
theorem familyTypingPremisesAt_cons
    {signature : ContextualSignature} {scope length : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount)
    (head : RawTerm signature scope)
    (tail : RawTermVector signature scope length)
    (parameterBase : Fin (length + 1) → Fin signature.baseTypeCount) :
    familyTypingPremisesAt context symbol (.cons head tail) parameterBase =
      .hasType (rawContextCode context) head
          (.base (parameterBase ⟨0, Nat.zero_lt_succ _⟩)) ::
        familyTypingPremisesAt context symbol tail
          (fun index =>
            parameterBase
              ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩) :=
  rfl

/-- Reindexing a relation arity changes only the index, not the calculated
ordered formation premises. -/
theorem K1pRelationArguments.formationPremises_transport
    {signature : K1pBindingSignature} {scope left right : Nat}
    (exact : left = right)
    (arguments : K1pRelationArguments signature scope left)
    (context : K1pContext signature scope) :
    (exact ▸ arguments).formationPremises context =
      arguments.formationPremises context := by
  cases exact
  rfl

/-- Congruence of a typing judgment without proposition extensionality. -/
theorem k1pTypingExact
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    {leftTerm rightTerm : K1pRawTerm signature scope}
    {leftType rightType : K1pRawType signature scope}
    (termExact : leftTerm = rightTerm)
    (typeExact : leftType = rightType) :
    K1pJudgment.hasType context leftTerm leftType =
      K1pJudgment.hasType context rightTerm rightType := by
  cases termExact
  cases typeExact
  rfl

/-- Congruence of a term-equality judgment. -/
theorem k1pTermEqualityExact
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    {leftSource rightSource leftTarget rightTarget :
      K1pRawTerm signature scope}
    {leftType rightType : K1pRawType signature scope}
    (sourceExact : leftSource = rightSource)
    (targetExact : leftTarget = rightTarget)
    (typeExact : leftType = rightType) :
    K1pJudgment.equalTerm context leftSource leftTarget leftType =
      K1pJudgment.equalTerm context rightSource rightTarget rightType := by
  cases sourceExact
  cases targetExact
  cases typeExact
  rfl

/-- Compile the argument premises of a source family, retaining their exact
order and extracting each target type formation from the received argument
typing. -/
def compileK0FamilyPremisesAt
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount) :
    {length : Nat} →
    (arguments : RawTermVector signature scope length) →
    (parameterBase : Fin length → Fin signature.baseTypeCount) →
    DerivationList (k0TargetSignature signature)
        (encodeK0JudgmentList
          (familyTypingPremisesAt context symbol arguments parameterBase)) →
      DerivationList (k0TargetSignature signature)
        ((encodeK0FamilyArgumentsAt parameterBase arguments).formationPremises
          (encodeK0Context context))
  | _, .nil, _parameterBase, .nil => .nil
  | _, .cons head tail, parameterBase, premises =>
      let shiftedParameter : Fin _ → Fin signature.baseTypeCount :=
        fun index =>
          parameterBase ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩
      let aligned : DerivationList (k0TargetSignature signature)
          (encodeK0Judgment
              (.hasType (rawContextCode context) head
                (.base (parameterBase ⟨0, Nat.zero_lt_succ _⟩))) ::
            encodeK0JudgmentList
              (familyTypingPremisesAt context symbol tail shiftedParameter)) :=
        CheckedRuleSystem.DerivationList.transport
          (system := k1pRuleSystem (k0TargetSignature signature))
          (congrArg encodeK0JudgmentList
            (familyTypingPremisesAt_cons context symbol head tail
              parameterBase))
          premises
      match aligned with
      | .cons headTyping tailTypings =>
      let headFormation :=
        (k1pFormationInversion (k0TargetSignature signature)).typeOfTyping
          headTyping
      .cons headFormation
        (.cons headTyping
          (compileK0FamilyPremisesAt context symbol tail
            shiftedParameter
            tailTypings))

/-- Specialization to the exact arity and parameter-base function carried by
the received source family symbol. -/
def compileK0FamilyPremises
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount)
    (arguments :
      RawTermVector signature scope (signature.typeFamilyArity symbol))
    (premises : DerivationList (k0TargetSignature signature)
      (encodeK0JudgmentList
        (familyTypingPremises context symbol arguments))) :
    DerivationList (k0TargetSignature signature)
      (K1pRelationArguments.formationPremises (encodeK0Context context)
        (encodeK0FamilyArgumentsAt
          (signature.typeFamilyParameterBase symbol) arguments)) :=
  compileK0FamilyPremisesAt context symbol arguments
    (signature.typeFamilyParameterBase symbol) premises

/-- Derived target application for one source family-formation rule.  The
context authority and every source argument typing are consumed exactly once;
the additional target formations are extracted from those typings. -/
def compileK0FamilyFormation
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.typeFamilyCount)
    (arguments :
      RawTermVector signature scope (signature.typeFamilyArity symbol))
    (contextFormation : Derivation (k0TargetSignature signature)
      (.wellFormedContext (encodeK0Context context)))
    (argumentTypings : DerivationList (k0TargetSignature signature)
      (encodeK0JudgmentList
        (familyTypingPremises context symbol arguments))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context)
          (.family symbol arguments))) :=
  .apply
    (K1pChecking.acceptedRule (k0TargetSignature signature)
      (.typeRelation (encodeK0Context context)
        (k0FamilyRelation signature symbol)
        (Eq.symm (k0TargetSignature_familyArity signature symbol) ▸
          encodeK0FamilyArgumentsAt
            (signature.typeFamilyParameterBase symbol) arguments)))
    (.cons contextFormation
      (CheckedRuleSystem.DerivationList.transport
        (system := k1pRuleSystem (k0TargetSignature signature))
        (K1pRelationArguments.formationPremises_transport
          (Eq.symm (k0TargetSignature_familyArity signature symbol))
          (encodeK0FamilyArgumentsAt
            (signature.typeFamilyParameterBase symbol) arguments)
          (encodeK0Context context)).symm
        (compileK0FamilyPremises context symbol arguments argumentTypings)))

/-- The empty source context compiles to the unique empty target-context rule. -/
def compileK0EmptyContextFormation
    (signature : ContextualSignature) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedContext
          (rawContextCode (Context.empty : Context signature 0)))) :=
  .apply (K1pChecking.acceptedRule _ .contextEmpty) .nil

/-- Context extension consumes the two encoded formation authorities in the
same order as the source rule. -/
def compileK0ContextExtension
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (type : RawType signature scope)
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context))))
    (typeFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) type))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedContext (rawContextCode (.extend context type)))) :=
  .apply
    (K1pChecking.acceptedRule _
      (.contextExtend (encodeK0Context context) (encodeK0Type type)))
    (.cons contextFormation (.cons typeFormation .nil))

/-- A source base symbol is the corresponding nullary proof-relevant target
relation. -/
def compileK0BaseFormation
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (symbol : Fin signature.baseTypeCount)
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context)))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) (.base symbol))) :=
  .apply
    (K1pChecking.acceptedRule _
      (.typeRelation (encodeK0Context context)
        (k0BaseRelation signature symbol)
        (Eq.symm (k0TargetSignature_baseArity signature symbol) ▸
          K1pRelationArguments.nil)))
    (CheckedRuleSystem.DerivationList.transport
      (system := k1pRuleSystem (k0TargetSignature signature))
      (congrArg (List.cons (.wellFormedContext (encodeK0Context context)))
        (K1pRelationArguments.formationPremises_transport
          (Eq.symm (k0TargetSignature_baseArity signature symbol))
          K1pRelationArguments.nil (encodeK0Context context))).symm
      (.cons contextFormation .nil))

/-- Source `Π` formation is definitionally the target `Π` formation once
its three received premises have been encoded. -/
def compileK0PiFormation
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (domain : RawType signature scope)
    (codomain : RawType signature (scope + 1))
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context))))
    (domainFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) domain)))
    (codomainFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode (.extend context domain))
          codomain))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) (.pi domain codomain))) :=
  .apply
    (K1pChecking.acceptedRule _
      (.typePi (encodeK0Context context) (encodeK0Type domain)
        (encodeK0Type codomain)))
    (.cons contextFormation
      (.cons domainFormation (.cons codomainFormation .nil)))

/-- The source variable rule is transported only along the exact encoded
lookup equation. -/
def compileK0VariableTyping
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) (index : Fin scope)
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context))))
    (typeFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context)
          (context.lookupType index)))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) (.var index)
          (context.lookupType index))) :=
  let raw : Derivation (k0TargetSignature signature)
      (.hasType (encodeK0Context context) (.variable index)
        ((encodeK0Context context).lookup index)) :=
    .apply
      (K1pChecking.acceptedRule _
        (.variable (encodeK0Context context) index))
      (.cons contextFormation
        (.cons
          (transportK1pDerivation
            (congrArg
              (K1pJudgment.wellFormedType (encodeK0Context context))
              (encodeK0Context_lookup context index))
            typeFormation)
          .nil))
  transportK1pDerivation
    (congrArg
      (fun expected => K1pJudgment.hasType (encodeK0Context context)
        (.variable index) expected)
      (encodeK0Context_lookup context index).symm)
    raw

/-- Abstraction compilation obtains the target's additional codomain
formation from the exact received body typing. -/
def compileK0AbstractionTyping
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (domain : RawType signature scope)
    (body : RawTerm signature (scope + 1))
    (codomain : RawType signature (scope + 1))
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context))))
    (piFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) (.pi domain codomain))))
    (domainFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) domain)))
    (bodyTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode (.extend context domain)) body codomain))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) (.abstraction domain body)
          (.pi domain codomain))) :=
  let codomainFormation :=
    (k1pFormationInversion (k0TargetSignature signature)).typeOfTyping
      bodyTyping
  .apply
    (K1pChecking.acceptedRule _
      (.abstraction (encodeK0Context context) (encodeK0Type domain)
        (encodeK0Type codomain) (encodeK0Term body)))
    (.cons contextFormation
      (.cons piFormation
        (.cons domainFormation
          (.cons codomainFormation (.cons bodyTyping .nil)))))

/-- Application compilation transports the received result-type formation
along the already established top-instantiation equation, then applies the
target rule to the original function and argument typings. -/
def compileK0ApplicationTyping
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (function argument : RawTerm signature scope)
    (domain : RawType signature scope)
    (codomain : RawType signature (scope + 1))
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context))))
    (resultFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context)
          (substituteType (instantiateTop argument) codomain))))
    (functionTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) function (.pi domain codomain))))
    (argumentTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) argument domain))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context)
          (.application function argument)
          (substituteType (instantiateTop argument) codomain))) :=
  let resultExact := encodeK0Type_instantiateTop codomain argument
  let targetResultFormation := transportK1pDerivation
    (congrArg (K1pJudgment.wellFormedType (encodeK0Context context))
      resultExact)
    resultFormation
  let raw :=
    .apply
      (K1pChecking.acceptedRule _
        (.application (encodeK0Context context) (encodeK0Type domain)
          (encodeK0Type codomain) (encodeK0Term function)
          (encodeK0Term argument)))
      (.cons contextFormation
        (.cons targetResultFormation
          (.cons functionTyping (.cons argumentTyping .nil))))
  transportK1pDerivation
    (congrArg
      (fun expected => K1pJudgment.hasType (encodeK0Context context)
        (.application (encodeK0Term function) (encodeK0Term argument))
        expected)
      resultExact).symm
    raw

/-- Substitution compilation first reconstructs the positive image receipt
from the exact recursive source premises, then invokes the generic admissible
substitution theorem on the received term typing.  The two source formation
premises remain visible in the resulting derivation: the substituted type
formation produces its reflexive equality, and conversion consumes that
equality together with the received source-context authority. -/
def compileK0SubstitutionTyping
    {signature : ContextualSignature}
    (source target : RawContextCode signature)
    (substitution : RawSubstitutionCode signature source target)
    (term : RawTermCode signature target)
    (type : RawTypeCode signature target)
    (sourceFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext source)))
    (substitutedTypeFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType source
          (substituteType (fun index => substitution.termAt index) type))))
    (termTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.hasType target term type)))
    (substitutionPremises : DerivationList (k0TargetSignature signature)
      (encodeK0JudgmentList
        (substitutionTypingPremises source substitution))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType source
          (substituteTerm (fun index => substitution.termAt index) term)
          (substituteType (fun index => substitution.termAt index) type))) :=
  let targetFormation :=
    (k1pFormationInversion (k0TargetSignature signature)).contextOfTyping
      termTyping
  let receipt : K0ImageSubstitution source target substitution :=
    K0ImageSubstitution.ofEncodedPremises targetFormation sourceFormation
      substitutionPremises
  let substituted := substituteDerivationAt
    (judgment := .hasType (encodeK0Context target.context)
      (encodeK0Term term) (encodeK0Type type))
    (encodeK0Context source.context) receipt.toTyped termTyping
  let termExact :=
    (encodeK0Term_substitute
      (fun index => substitution.termAt index) term).symm
  let typeExact :=
    (encodeK0Type_substitute
      (fun index => substitution.termAt index) type).symm
  let aligned := transportK1pDerivation
    (k1pTypingExact (encodeK0Context source.context) termExact typeExact)
    substituted
  let encodedTerm := encodeK0Term
    (substituteTerm (fun index => substitution.termAt index) term)
  let encodedType := encodeK0Type
    (substituteType (fun index => substitution.termAt index) type)
  let reflexive : Derivation (k0TargetSignature signature)
      (.equalType (encodeK0Context source.context) encodedType encodedType) :=
    .apply
      (K1pChecking.acceptedRule _
        (.typeReflexivity (encodeK0Context source.context) encodedType))
      (.cons substitutedTypeFormation .nil)
  .apply
    (K1pChecking.acceptedRule _
      (.conversion (encodeK0Context source.context) encodedTerm encodedType
        encodedType))
    (.cons sourceFormation
      (.cons substitutedTypeFormation
        (.cons aligned (.cons reflexive .nil))))

/-- Source beta uses the dedicated target rule with the same four typed
endpoint premises.  It never routes through the stronger `betaPi` rule. -/
def compileK0Beta
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (domain : RawType signature scope)
    (codomain : RawType signature (scope + 1))
    (body : RawTerm signature (scope + 1))
    (argument : RawTerm signature scope)
    (sourceTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context)
          (betaSourceTerm domain body argument)
          (betaTargetType codomain argument))))
    (targetTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context)
          (betaTargetTerm body argument)
          (betaTargetType codomain argument))))
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context))))
    (resultFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context)
          (betaTargetType codomain argument)))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context)
          (betaSourceTerm domain body argument)
          (betaTargetTerm body argument)
          (betaTargetType codomain argument))) :=
  let termExact := encodeK0Term_instantiateTop body argument
  let typeExact := encodeK0Type_instantiateTop codomain argument
  let targetSourceTyping := transportK1pDerivation
    (congrArg
      (fun expected => K1pJudgment.hasType (encodeK0Context context)
        (.application (.abstraction (encodeK0Type domain)
          (encodeK0Term body)) (encodeK0Term argument)) expected)
      typeExact)
    sourceTyping
  let targetTargetTyping := transportK1pDerivation
    (k1pTypingExact (encodeK0Context context) termExact typeExact)
    targetTyping
  let targetResultFormation := transportK1pDerivation
    (congrArg (K1pJudgment.wellFormedType (encodeK0Context context))
      typeExact)
    resultFormation
  let raw :=
    .apply
      (K1pChecking.acceptedRule _
        (.betaPiTypedEndpoints (encodeK0Context context)
          (encodeK0Type domain) (encodeK0Type codomain)
          (encodeK0Term body) (encodeK0Term argument)))
      (.cons targetSourceTyping
        (.cons targetTargetTyping
          (.cons contextFormation (.cons targetResultFormation .nil))))
  let expectedToTarget := k1pTermEqualityExact
    (encodeK0Context context) rfl termExact typeExact
  transportK1pDerivation expectedToTarget.symm raw

/-- The three type-equality closure rules preserve the received premise order
exactly. -/
def compileK0TypeReflexivity
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) (type : RawType signature scope)
    (formation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedType (rawContextCode context) type))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalType (rawContextCode context) type type)) :=
  .apply (K1pChecking.acceptedRule _
    (.typeReflexivity (encodeK0Context context) (encodeK0Type type)))
    (.cons formation .nil)

def compileK0TypeSymmetry
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left right : RawType signature scope)
    (rightFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedType (rawContextCode context) right)))
    (leftFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedType (rawContextCode context) left)))
    (equality : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.equalType (rawContextCode context) left right))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalType (rawContextCode context) right left)) :=
  .apply (K1pChecking.acceptedRule _
    (.typeSymmetry (encodeK0Context context) (encodeK0Type left)
      (encodeK0Type right)))
    (.cons rightFormation (.cons leftFormation (.cons equality .nil)))

def compileK0TypeTransitivity
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left middle right : RawType signature scope)
    (leftFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedType (rawContextCode context) left)))
    (rightFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedType (rawContextCode context) right)))
    (first : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.equalType (rawContextCode context) left middle)))
    (second : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.equalType (rawContextCode context) middle right))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalType (rawContextCode context) left right)) :=
  .apply (K1pChecking.acceptedRule _
    (.typeTransitivity (encodeK0Context context) (encodeK0Type left)
      (encodeK0Type middle) (encodeK0Type right)))
    (.cons leftFormation
      (.cons rightFormation (.cons first (.cons second .nil))))

/-- The three term-equality closure rules likewise consume their endpoint
typings before the equality premises. -/
def compileK0TermReflexivity
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (term : RawTerm signature scope) (type : RawType signature scope)
    (typing : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.hasType (rawContextCode context) term type))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) term term type)) :=
  .apply (K1pChecking.acceptedRule _
    (.termReflexivity (encodeK0Context context) (encodeK0Term term)
      (encodeK0Type type)))
    (.cons typing .nil)

def compileK0TermSymmetry
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left right : RawTerm signature scope) (type : RawType signature scope)
    (rightTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.hasType (rawContextCode context) right type)))
    (leftTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.hasType (rawContextCode context) left type)))
    (equality : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) left right type))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) right left type)) :=
  .apply (K1pChecking.acceptedRule _
    (.termSymmetry (encodeK0Context context) (encodeK0Term left)
      (encodeK0Term right) (encodeK0Type type)))
    (.cons rightTyping (.cons leftTyping (.cons equality .nil)))

def compileK0TermTransitivity
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left middle right : RawTerm signature scope)
    (type : RawType signature scope)
    (leftTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.hasType (rawContextCode context) left type)))
    (rightTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.hasType (rawContextCode context) right type)))
    (first : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) left middle type)))
    (second : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) middle right type))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) left right type)) :=
  .apply (K1pChecking.acceptedRule _
    (.termTransitivity (encodeK0Context context) (encodeK0Term left)
      (encodeK0Term middle) (encodeK0Term right) (encodeK0Type type)))
    (.cons leftTyping
      (.cons rightTyping (.cons first (.cons second .nil))))

/-- Conversion consumes the source typing and type equality after the two
explicit target formation authorities. -/
def compileK0Conversion
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) (term : RawTerm signature scope)
    (sourceType targetType : RawType signature scope)
    (contextFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment (.wellFormedContext (rawContextCode context))))
    (targetFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) targetType)))
    (typing : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) term sourceType)))
    (equality : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalType (rawContextCode context) sourceType targetType))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) term targetType)) :=
  .apply (K1pChecking.acceptedRule _
    (.conversion (encodeK0Context context) (encodeK0Term term)
      (encodeK0Type sourceType) (encodeK0Type targetType)))
    (.cons contextFormation
      (.cons targetFormation (.cons typing (.cons equality .nil))))

/-- `Π`-formation congruence uses the dedicated P12 target rule with the
same four encoded premises. -/
def compileK0PiCongruence
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) (domain : RawType signature scope)
    (left right : RawType signature (scope + 1))
    (leftPiFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) (.pi domain left))))
    (rightPiFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) (.pi domain right))))
    (domainFormation : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.wellFormedType (rawContextCode context) domain)))
    (codomainEquality : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalType (rawContextCode (.extend context domain)) left right))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalType (rawContextCode context) (.pi domain left)
          (.pi domain right))) :=
  .apply (K1pChecking.acceptedRule _
    (.typePiCongruence (encodeK0Context context) (encodeK0Type domain)
      (encodeK0Type left) (encodeK0Type right)))
    (.cons leftPiFormation
      (.cons rightPiFormation
        (.cons domainFormation (.cons codomainEquality .nil))))

/-- Abstraction congruence uses the target rule with identical endpoint
typings and the received body equality. -/
def compileK0AbstractionCongruence
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope) (domain : RawType signature scope)
    (left right : RawTerm signature (scope + 1))
    (codomain : RawType signature (scope + 1))
    (leftTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) (.abstraction domain left)
          (.pi domain codomain))))
    (rightTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) (.abstraction domain right)
          (.pi domain codomain))))
    (bodyEquality : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode (.extend context domain)) left right
          codomain))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) (.abstraction domain left)
          (.abstraction domain right) (.pi domain codomain))) :=
  .apply (K1pChecking.acceptedRule _
    (.piAbstractionCongruence (encodeK0Context context)
      (encodeK0Type domain) (encodeK0Term left) (encodeK0Term right)
      (encodeK0Type codomain)))
    (.cons leftTyping (.cons rightTyping (.cons bodyEquality .nil)))

/-- Application congruence transports only the instantiated result type; the
function equality and argument typing are consumed unchanged. -/
def compileK0ApplicationCongruence
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left right argument : RawTerm signature scope)
    (domain : RawType signature scope)
    (codomain : RawType signature (scope + 1))
    (leftTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) (.application left argument)
          (substituteType (instantiateTop argument) codomain))))
    (rightTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) (.application right argument)
          (substituteType (instantiateTop argument) codomain))))
    (functionEquality : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context) left right
          (.pi domain codomain))))
    (argumentTyping : Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.hasType (rawContextCode context) argument domain))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment
        (.equalTerm (rawContextCode context)
          (.application left argument) (.application right argument)
          (substituteType (instantiateTop argument) codomain))) :=
  let resultExact := encodeK0Type_instantiateTop codomain argument
  let targetLeftTyping := transportK1pDerivation
    (k1pTypingExact (encodeK0Context context) rfl resultExact) leftTyping
  let targetRightTyping := transportK1pDerivation
    (k1pTypingExact (encodeK0Context context) rfl resultExact) rightTyping
  let raw :=
    CheckedRuleSystem.Derivation.apply
      (K1pChecking.acceptedRule _
        (.piApplicationCongruence (encodeK0Context context)
          (encodeK0Term left) (encodeK0Term right) (encodeK0Term argument)
          (encodeK0Type domain) (encodeK0Type codomain)))
      (.cons targetLeftTyping
        (.cons targetRightTyping
          (.cons functionEquality (.cons argumentTyping .nil))))
  transportK1pDerivation
    (k1pTermEqualityExact (encodeK0Context context) rfl rfl
      resultExact).symm
    raw

/-- Total compiler for one raw contextual rule code.  Every constructor
consumes its encoded premise list in the source order and delegates to the
corresponding derived target construction above. -/
def compileK0RuleCode
    {signature : ContextualSignature}
    (code : RawRuleCode signature)
    (premises : DerivationList (k0TargetSignature signature)
      (encodeK0JudgmentList (rawRulePremises code))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment (rawRuleConclusion code)) :=
  match code with
  | .beta payload =>
      match premises with
      | .cons sourceTyping
          (.cons targetTyping
            (.cons contextFormation (.cons resultFormation .nil))) =>
          compileK0Beta payload.context payload.domain payload.codomain
            payload.body payload.argument sourceTyping targetTyping
            contextFormation resultFormation
  | .nonBeta nonBeta =>
      match nonBeta with
      | .emptyContextFormation =>
          match premises with
          | .nil => compileK0EmptyContextFormation signature
      | .extendContextFormation context type =>
          match premises with
          | .cons contextFormation (.cons typeFormation .nil) =>
              compileK0ContextExtension context type contextFormation
                typeFormation
      | .baseTypeFormation context symbol =>
          match premises with
          | .cons contextFormation .nil =>
              compileK0BaseFormation context symbol contextFormation
      | .familyTypeFormation context symbol arguments =>
          match premises with
          | .cons contextFormation argumentTypings =>
              compileK0FamilyFormation context symbol arguments
                contextFormation argumentTypings
      | .piTypeFormation context domain codomain =>
          match premises with
          | .cons contextFormation
              (.cons domainFormation (.cons codomainFormation .nil)) =>
              compileK0PiFormation context domain codomain contextFormation
                domainFormation codomainFormation
      | .variableTyping context index =>
          match premises with
          | .cons contextFormation (.cons typeFormation .nil) =>
              compileK0VariableTyping context index contextFormation
                typeFormation
      | .abstractionTyping context domain body codomain =>
          match premises with
          | .cons contextFormation
              (.cons piFormation
                (.cons domainFormation (.cons bodyTyping .nil))) =>
              compileK0AbstractionTyping context domain body codomain
                contextFormation piFormation domainFormation bodyTyping
      | .applicationTyping context function argument domain codomain =>
          match premises with
          | .cons contextFormation
              (.cons resultFormation
                (.cons functionTyping (.cons argumentTyping .nil))) =>
              compileK0ApplicationTyping context function argument domain
                codomain contextFormation resultFormation functionTyping
                argumentTyping
      | .substitutionTyping source target substitution term type =>
          match premises with
          | .cons sourceFormation
              (.cons substitutedTypeFormation
                (.cons termTyping substitutionPremises)) =>
              compileK0SubstitutionTyping source target substitution term type
                sourceFormation substitutedTypeFormation termTyping
                substitutionPremises
      | .piCongruence context domain left right =>
          match premises with
          | .cons leftPiFormation
              (.cons rightPiFormation
                (.cons domainFormation (.cons codomainEquality .nil))) =>
              compileK0PiCongruence context domain left right leftPiFormation
                rightPiFormation domainFormation codomainEquality
      | .abstractionCongruence context domain left right codomain =>
          match premises with
          | .cons leftTyping
              (.cons rightTyping (.cons bodyEquality .nil)) =>
              compileK0AbstractionCongruence context domain left right codomain
                leftTyping rightTyping bodyEquality
      | .applicationCongruence context left right argument domain codomain =>
          match premises with
          | .cons leftTyping
              (.cons rightTyping
                (.cons functionEquality (.cons argumentTyping .nil))) =>
              compileK0ApplicationCongruence context left right argument domain
                codomain leftTyping rightTyping functionEquality argumentTyping
      | .typeReflexivity context type =>
          match premises with
          | .cons formation .nil =>
              compileK0TypeReflexivity context type formation
      | .termReflexivity context term type =>
          match premises with
          | .cons typing .nil =>
              compileK0TermReflexivity context term type typing
      | .typeSymmetry context left right =>
          match premises with
          | .cons rightFormation
              (.cons leftFormation (.cons equality .nil)) =>
              compileK0TypeSymmetry context left right rightFormation
                leftFormation equality
      | .termSymmetry context left right type =>
          match premises with
          | .cons rightTyping (.cons leftTyping (.cons equality .nil)) =>
              compileK0TermSymmetry context left right type rightTyping
                leftTyping equality
      | .typeTransitivity context left middle right =>
          match premises with
          | .cons leftFormation
              (.cons rightFormation (.cons first (.cons second .nil))) =>
              compileK0TypeTransitivity context left middle right leftFormation
                rightFormation first second
      | .termTransitivity context left middle right type =>
          match premises with
          | .cons leftTyping
              (.cons rightTyping (.cons first (.cons second .nil))) =>
              compileK0TermTransitivity context left middle right type
                leftTyping rightTyping first second
      | .conversion context term sourceType targetType =>
          match premises with
          | .cons contextFormation
              (.cons targetFormation (.cons typing (.cons equality .nil))) =>
              compileK0Conversion context term sourceType targetType
                contextFormation targetFormation typing equality

/-- Compile one accepted source rule.  Acceptance is consumed by the source
derivation that supplies this rule; the target fragment supports the complete
raw contextual rule code through `compileK0RuleCode`. -/
def compileK0Rule
    {signature : ContextualSignature}
    (rule : (rawRuleSystem signature).Rule)
    (premises : DerivationList (k0TargetSignature signature)
      (encodeK0JudgmentList ((rawRuleSystem signature).premises rule))) :
    Derivation (k0TargetSignature signature)
      (encodeK0Judgment ((rawRuleSystem signature).conclusion rule)) :=
  match rule with
  | ⟨code, _accepted⟩ => compileK0RuleCode code premises

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0FamilyPremisesAt
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0FamilyPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.familyTypingPremisesAt_cons
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.formationPremises_transport
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pTypingExact
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pTermEqualityExact
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0FamilyFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0EmptyContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0ContextExtension
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0BaseFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0PiFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0VariableTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0AbstractionTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0ApplicationTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0SubstitutionTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0Beta
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0TypeReflexivity
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0TypeSymmetry
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0TypeTransitivity
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0TermReflexivity
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0TermSymmetry
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0TermTransitivity
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0Conversion
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0PiCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0AbstractionCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0ApplicationCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0RuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.compileK0Rule
/- AXIOM_AUDIT_END -/
