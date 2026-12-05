import ConstitutiveCircularity.Theory.Reconstruction.FormationInversion
import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.WeakeningAdmissibility

/-!
# Typed substitution admissibility

A typed substitution retains the exact formed source and target contexts and
one typing derivation for every variable image.  Its lift consumes authorities
produced by generalized weakening; the complete derivation action is defined
from those receipts.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

variable {base : ReconstructibleTheory}

open K1InfinityChecking

/-- A proof-relevant simultaneous substitution. -/
structure K1InfinityTypedSubstitution
    (signature : K1InfinitySignature base)
    {sourceScope targetScope : Nat}
    (sourceContext : K1InfinityContext signature sourceScope)
    (targetContext : K1InfinityContext signature targetScope) : Type where
  map : K1InfinitySubstitution signature sourceScope targetScope
  sourceFormation :
    Derivation signature (.wellFormedContext sourceContext)
  targetFormation :
    Derivation signature (.wellFormedContext targetContext)
  variableTyping : (index : Fin sourceScope) →
    Derivation signature
      (.hasType targetContext (map index)
        ((sourceContext.lookup index).substitute map))

/-- A closed substitution request for the exact context intrinsically carried
by one judgment. -/
inductive K1InfinitySubstitutionRequest
    (signature : K1InfinitySignature base) : K1InfinityJudgment signature → Type
  | at {judgment : K1InfinityJudgment signature} {targetScope : Nat}
      (targetContext : K1InfinityContext signature targetScope)
      (typed : K1InfinityTypedSubstitution signature judgment.context targetContext) :
      K1InfinitySubstitutionRequest signature judgment

/-- Exact target judgment calculated by a typed substitution request. -/
def K1InfinitySubstitutionRequest.target
    {signature : K1InfinitySignature base} {judgment : K1InfinityJudgment signature} :
    K1InfinitySubstitutionRequest signature judgment → K1InfinityJudgment signature
  | .at targetContext typed =>
      (judgment.view.substitute targetContext typed.map).judgment

/-- Ordered typed-substitution requests aligned with an exact premise list. -/
inductive K1InfinitySubstitutionRequestList
    (signature : K1InfinitySignature base) :
    List (K1InfinityJudgment signature) → Type
  | nil : K1InfinitySubstitutionRequestList signature []
  | cons {head : K1InfinityJudgment signature}
      {tail : List (K1InfinityJudgment signature)} :
      K1InfinitySubstitutionRequest signature head →
      K1InfinitySubstitutionRequestList signature tail →
      K1InfinitySubstitutionRequestList signature (head :: tail)

/-- Pointwise target judgments of an ordered substitution request list. -/
def K1InfinitySubstitutionRequestList.targets
    {signature : K1InfinitySignature base} :
    {judgments : List (K1InfinityJudgment signature)} →
      K1InfinitySubstitutionRequestList signature judgments →
        List (K1InfinityJudgment signature)
  | _, .nil => []
  | _, .cons head tail => head.target :: tail.targets

/-- A derivation capability is deliberately polymorphic in the target
context and typed substitution.  This is what permits a rule branch to invoke
the recursive result under a freshly constructed lifted receipt. -/
def K1InfinitySubstitutionCapability
    (signature : K1InfinitySignature base)
    (judgment : K1InfinityJudgment signature) : Type :=
  (request : K1InfinitySubstitutionRequest signature judgment) →
    Derivation signature request.target

/-- Recursive capabilities aligned with every derivation in a premise list. -/
inductive K1InfinitySubstitutionCapabilityList
    (signature : K1InfinitySignature base) :
    List (K1InfinityJudgment signature) → Type
  | nil : K1InfinitySubstitutionCapabilityList signature []
  | cons {head : K1InfinityJudgment signature}
      {tail : List (K1InfinityJudgment signature)} :
      K1InfinitySubstitutionCapability signature head →
      K1InfinitySubstitutionCapabilityList signature tail →
      K1InfinitySubstitutionCapabilityList signature (head :: tail)

/-- Apply aligned recursive capabilities to aligned typed requests. -/
def K1InfinitySubstitutionCapabilityList.apply
    {signature : K1InfinitySignature base} :
    {judgments : List (K1InfinityJudgment signature)} →
      K1InfinitySubstitutionCapabilityList signature judgments →
      (requests : K1InfinitySubstitutionRequestList signature judgments) →
        DerivationList signature requests.targets
  | _, .nil, .nil => .nil
  | _, .cons head tail, .cons headRequest tailRequests =>
      .cons (head headRequest) (tail.apply tailRequests)

/-- Hereditary authority of a formed context.  At an extension it retains the
exact stored formation of the last declaration together with its recursive
substitution capability.  Binder branches consume this data directly. -/
inductive K1InfinityContextSubstitutionAuthority
    (signature : K1InfinitySignature base) :
    {scope : Nat} → K1InfinityContext signature scope → Type
  | empty
      (formation : Derivation signature
        (.wellFormedContext (.empty : K1InfinityContext signature 0)))
      (variableTyping : (index : Fin 0) →
        Derivation signature
          (.hasType (.empty : K1InfinityContext signature 0) (.variable index)
            ((.empty : K1InfinityContext signature 0).lookup index))) :
      K1InfinityContextSubstitutionAuthority signature .empty
  | extend {scope : Nat} {context : K1InfinityContext signature scope}
      {type : K1InfinityRawType signature scope}
      (formation : Derivation signature
        (.wellFormedContext (context.append type)))
      (initial : K1InfinityContextSubstitutionAuthority signature context)
      (typeFormation : Derivation signature
        (.wellFormedType context type))
      (typeCapability : K1InfinitySubstitutionCapability signature
        (.wellFormedType context type))
      (variableTyping : (index : Fin (scope + 1)) →
        Derivation signature
          (.hasType (context.append type) (.variable index)
            ((context.append type).lookup index))) :
      K1InfinityContextSubstitutionAuthority signature (context.append type)

/-- The variable receipts produced together with the hereditary context
authority. -/
def K1InfinityContextSubstitutionAuthority.variableTyping
    {signature : K1InfinitySignature base} {scope : Nat}
    {context : K1InfinityContext signature scope} :
    K1InfinityContextSubstitutionAuthority signature context →
      (index : Fin scope) →
        Derivation signature
          (.hasType context (.variable index) (context.lookup index))
  | .empty _formation receipts => receipts
  | .extend _formation _initial _typeFormation _typeCapability receipts =>
      receipts

/-- A recursive substitution result together with the exact hereditary
formation authority of the context carried by its source judgment. -/
structure K1InfinitySubstitutionClosure
    (signature : K1InfinitySignature base)
    (judgment : K1InfinityJudgment signature) : Type where
  capability : K1InfinitySubstitutionCapability signature judgment
  contextAuthority :
    K1InfinityContextSubstitutionAuthority signature judgment.context

/-- Hereditary closures aligned with an exact premise list. -/
inductive K1InfinitySubstitutionClosureList
    (signature : K1InfinitySignature base) :
    List (K1InfinityJudgment signature) → Type
  | nil : K1InfinitySubstitutionClosureList signature []
  | cons {head : K1InfinityJudgment signature}
      {tail : List (K1InfinityJudgment signature)} :
      K1InfinitySubstitutionClosure signature head →
      K1InfinitySubstitutionClosureList signature tail →
      K1InfinitySubstitutionClosureList signature (head :: tail)

/-- Forget only the hereditary context component, retaining the ordered
recursive capabilities. -/
def K1InfinitySubstitutionClosureList.capabilities
    {signature : K1InfinitySignature base} :
    {judgments : List (K1InfinityJudgment signature)} →
      K1InfinitySubstitutionClosureList signature judgments →
        K1InfinitySubstitutionCapabilityList signature judgments
  | _, .nil => .nil
  | _, .cons head tail =>
      .cons head.capability tail.capabilities

private def firstK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {head : K1InfinityJudgment signature} {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature (head :: tail) →
      K1InfinitySubstitutionClosure signature head
  | .cons head _ => head

private def secondK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {first second : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature (first :: second :: tail) →
      K1InfinitySubstitutionClosure signature second
  | .cons _ (.cons second _) => second

private def thirdK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {first second third : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature
      (first :: second :: third :: tail) →
      K1InfinitySubstitutionClosure signature third
  | .cons _ (.cons _ (.cons third _)) => third

private def fourthK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {first second third fourth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature
      (first :: second :: third :: fourth :: tail) →
      K1InfinitySubstitutionClosure signature fourth
  | .cons _ (.cons _ (.cons _ (.cons fourth _))) => fourth

private def fifthK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {first second third fourth fifth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: tail) →
      K1InfinitySubstitutionClosure signature fifth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons fifth _)))) => fifth

private def sixthK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {first second third fourth fifth sixth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: tail) →
      K1InfinitySubstitutionClosure signature sixth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons sixth _))))) => sixth

private def seventhK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {first second third fourth fifth sixth seventh : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: seventh ::
        tail) → K1InfinitySubstitutionClosure signature seventh
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons seventh _)))))) => seventh

private def eighthK1InfinitySubstitutionClosure
    {signature : K1InfinitySignature base}
    {first second third fourth fifth sixth seventh eighth :
      K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: seventh ::
        eighth :: tail) → K1InfinitySubstitutionClosure signature eighth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons _ (.cons eighth _))))))) => eighth

private def firstK1InfinitySubstitutionCapability
    {signature : K1InfinitySignature base}
    {head : K1InfinityJudgment signature} {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionCapabilityList signature (head :: tail) →
      K1InfinitySubstitutionCapability signature head
  | .cons head _ => head

private def secondK1InfinitySubstitutionCapability
    {signature : K1InfinitySignature base}
    {first second : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionCapabilityList signature (first :: second :: tail) →
      K1InfinitySubstitutionCapability signature second
  | .cons _ (.cons second _) => second

private def thirdK1InfinitySubstitutionCapability
    {signature : K1InfinitySignature base}
    {first second third : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionCapabilityList signature
      (first :: second :: third :: tail) →
      K1InfinitySubstitutionCapability signature third
  | .cons _ (.cons _ (.cons third _)) => third

private def fourthK1InfinitySubstitutionCapability
    {signature : K1InfinitySignature base}
    {first second third fourth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionCapabilityList signature
      (first :: second :: third :: fourth :: tail) →
      K1InfinitySubstitutionCapability signature fourth
  | .cons _ (.cons _ (.cons _ (.cons fourth _))) => fourth

private def fifthK1InfinitySubstitutionCapability
    {signature : K1InfinitySignature base}
    {first second third fourth fifth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionCapabilityList signature
      (first :: second :: third :: fourth :: fifth :: tail) →
      K1InfinitySubstitutionCapability signature fifth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons fifth _)))) => fifth

private def sixthK1InfinitySubstitutionCapability
    {signature : K1InfinitySignature base}
    {first second third fourth fifth sixth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    K1InfinitySubstitutionCapabilityList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: tail) →
      K1InfinitySubstitutionCapability signature sixth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons sixth _))))) => sixth

private def secondK1InfinityPremiseDerivation
    {signature : K1InfinitySignature base}
    {first second : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    DerivationList signature (first :: second :: tail) →
      Derivation signature second
  | .cons _ (.cons second _) => second

private def thirdK1InfinityDerivation
    {signature : K1InfinitySignature base}
    {first second third : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    DerivationList signature (first :: second :: third :: tail) →
      Derivation signature third
  | .cons _ (.cons _ (.cons third _)) => third

private def fourthK1InfinityDerivation
    {signature : K1InfinitySignature base}
    {first second third fourth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    DerivationList signature (first :: second :: third :: fourth :: tail) →
      Derivation signature fourth
  | .cons _ (.cons _ (.cons _ (.cons fourth _))) => fourth

private def fifthK1InfinityDerivation
    {signature : K1InfinitySignature base}
    {first second third fourth fifth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    DerivationList signature
      (first :: second :: third :: fourth :: fifth :: tail) →
      Derivation signature fifth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons fifth _)))) => fifth

private def sixthK1InfinityDerivation
    {signature : K1InfinitySignature base}
    {first second third fourth fifth sixth : K1InfinityJudgment signature}
    {tail : List (K1InfinityJudgment signature)} :
    DerivationList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: tail) →
      Derivation signature sixth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons sixth _))))) => sixth

/-- Closed classifier for rules whose complete premise list stays in the
context of their conclusion. -/
def K1InfinityRuleCode.hasOnlySameContextPremises
    {signature : K1InfinitySignature base} : K1InfinityRuleCode signature → Bool
  | .contextEmpty | .contextExtend _ _ | .variable _ _
  | .typePi _ _ _ | .typeSigma _ _ _ | .polynomialProduct _ _ _
  | .abstraction _ _ _ _ | .sumElim _ _ _ _ _ _ _
  | .identityElim _ _ _ _ _ _ _ | .typeSigmaCongruence _ _ _ _
  | .typePiCongruence _ _ _ _ | .piAbstractionCongruence _ _ _ _ _
  | .betaPi _ _ _ _ _ | .betaSumLeft _ _ _ _ _ _ _
  | .betaSumRight _ _ _ _ _ _ _ | .betaIdentity _ _ _ _ _ => false
  | .typeEmpty _ | .typeUnit _ | .typeSum _ _ _
  | .typeIdentity _ _ _ _ | .typeRelation _ _ _
  | .polynomialConstant _ _ | .polynomialRecursive _
  | .polynomialSum _ _ _ | .typeW _ _ | .emptyElim _ _ _
  | .unitIntro _ | .unitElim _ _ _ _ | .application _ _ _ _ _
  | .sigmaPair _ _ _ _ _
  | .sigmaFirst _ _ _ _ | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _
  | .sumRight _ _ _ _ | .refl _ _ _ | .wSup _ _ _
  | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
  | .typeReflexivity _ _ | .typeSymmetry _ _ _
  | .typeTransitivity _ _ _ _ | .termReflexivity _ _ _
  | .termSymmetry _ _ _ _ | .termTransitivity _ _ _ _ _
  | .conversion _ _ _ _ | .sigmaPairCongruence _ _ _ _ _ _
  | .piApplicationCongruence _ _ _ _ _ _
  | .sumLeftCongruence _ _ _ _ _ | .sumRightCongruence _ _ _ _ _
  | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
  | .betaUnit _ _ _ | .betaPiTypedEndpoints _ _ _ _ _
  | .betaSigmaFirst _ _ _ _ _
  | .betaSigmaSecond _ _ _ _ _ | .betaW _ _ _ _ _
  | .betaPolynomialMapConstant _ _ _ _ _ _
  | .betaPolynomialMapRecursive _ _ _ _ _
  | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | .betaPolynomialMapSumRight _ _ _ _ _ _ _
  | .betaPolynomialMapProduct _ _ _ _ _ _ _
  | .typeNu _ _ | .out _ _ _ | .coiter _ _ _ _ _
  | .betaOutCoiter _ _ _ _ _ | .outCongruence _ _ _ _
  | .coiterStepCongruence _ _ _ _ _ _
  | .coiterSeedCongruence _ _ _ _ _ _ => true

/-- Requests for all relation-argument formation premises in their retained
context. -/
def K1InfinityRelationArguments.substitutionRequests
    {signature : K1InfinitySignature base} {scope targetScope arity : Nat}
    {context : K1InfinityContext signature scope}
    {target : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedSubstitution signature context target) :
    (arguments : K1InfinityRelationArguments signature scope arity) →
      K1InfinitySubstitutionRequestList signature
        (arguments.formationPremises context)
  | .nil => .nil
  | .cons _ _ tail =>
      .cons (.at target typed)
        (.cons (.at target typed) (tail.substitutionRequests typed))

/-- Exhaustive same-context request table.  Its domain excludes exactly the
rules with a genuine binder and the three direct-authority rules. -/
def K1InfinityRuleCode.sameContextRequests
    {signature : K1InfinitySignature base} {targetScope : Nat}
    (code : K1InfinityRuleCode signature)
    (same : code.hasOnlySameContextPremises = true)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature code.conclusion.context target) :
    K1InfinitySubstitutionRequestList signature code.premises :=
  match code with
  | .typeEmpty _ | .typeUnit _ | .polynomialRecursive _
  | .typeReflexivity _ _ | .termReflexivity _ _ _ =>
      .cons (.at target typed) .nil
  | .polynomialConstant _ _ | .typeW _ _ | .unitIntro _ =>
      .cons (.at target typed) (.cons (.at target typed) .nil)
  | .typeNu _ _ =>
      .cons (.at target typed) (.cons (.at target typed) .nil)
  | .typeSum _ _ _ | .polynomialSum _ _ _
  | .emptyElim _ _ _ | .typeSymmetry _ _ _
  | .termSymmetry _ _ _ _
  | .sigmaFirst _ _ _ _ | .sigmaSecond _ _ _ _
  | .sigmaPairCongruence _ _ _ _ _ _
  | .sumLeftCongruence _ _ _ _ _ | .sumRightCongruence _ _ _ _ _
  | .out _ _ _ | .outCongruence _ _ _ _ =>
      .cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed) .nil))
  | .typeIdentity _ _ _ _ | .application _ _ _ _ _
  | .sigmaPair _ _ _ _ _ | .sumLeft _ _ _ _ | .sumRight _ _ _ _
  | .refl _ _ _ | .wSup _ _ _
  | .typeTransitivity _ _ _ _ | .termTransitivity _ _ _ _ _
  | .conversion _ _ _ _
  | .piApplicationCongruence _ _ _ _ _ _
  | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
  | .betaPiTypedEndpoints _ _ _ _ _ | .betaSigmaFirst _ _ _ _ _
  | .betaSigmaSecond _ _ _ _ _ | .unitElim _ _ _ _
  | .betaUnit _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed) .nil)))
  | .coiterStepCongruence _ _ _ _ _ _
  | .coiterSeedCongruence _ _ _ _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed) .nil)))
  | .typeRelation _context _ arguments =>
      .cons (.at target typed) (arguments.substitutionRequests typed)
  | .polynomialMap _ _ _ _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at target typed) .nil))))))
  | .wRec _ _ _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) .nil))))
  | .coiter _ _ _ _ _ | .betaOutCoiter _ _ _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) .nil))))
  | .betaW _ _ _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed) .nil)))))
  | .betaPolynomialMapConstant _ _ _ _ _ _
  | .betaPolynomialMapRecursive _ _ _ _ _
  | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at target typed) .nil))))))
  | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | .betaPolynomialMapSumRight _ _ _ _ _ _ _ =>
      .cons (.at target typed) (.cons (.at target typed)
        (.cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at target typed) (.cons (.at target typed)
              .nil)))))))
  | .contextEmpty | .contextExtend _ _ | .variable _ _
  | .typePi _ _ _ | .typeSigma _ _ _ | .polynomialProduct _ _ _
  | .abstraction _ _ _ _ | .sumElim _ _ _ _ _ _ _
  | .identityElim _ _ _ _ _ _ _ | .typeSigmaCongruence _ _ _ _
  | .typePiCongruence _ _ _ _ | .piAbstractionCongruence _ _ _ _ _
  | .betaPi _ _ _ _ _ | .betaSumLeft _ _ _ _ _ _ _
  | .betaSumRight _ _ _ _ _ _ _ | .betaIdentity _ _ _ _ _ =>
      nomatch same

private theorem relationSubstitutionRequestsTargets
    {signature : K1InfinitySignature base} {scope targetScope arity : Nat}
    {context : K1InfinityContext signature scope}
    (target : K1InfinityContext signature targetScope)
    (arguments : K1InfinityRelationArguments signature scope arity)
    (typed : K1InfinityTypedSubstitution signature context target) :
    (arguments.substitutionRequests typed).targets =
      (arguments.substitute typed.map).formationPremises target :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail =>
      congrArg
        (fun remaining =>
          K1InfinityJudgment.wellFormedType target
              (domain.substitute typed.map) ::
            K1InfinityJudgment.hasType target (term.substitute typed.map)
              (domain.substitute typed.map) :: remaining)
        (relationSubstitutionRequestsTargets target tail typed)

private theorem sameContextRequestsTargetsExactGeneral
    {signature : K1InfinitySignature base} {targetScope : Nat}
    (code : K1InfinityRuleCode signature)
    (target : K1InfinityContext signature targetScope) :
    (same : code.hasOnlySameContextPremises = true) →
    (typed : K1InfinityTypedSubstitution signature code.conclusion.context target) →
      (code.sameContextRequests same target typed).targets =
        (code.substituteAt target typed.map).premises := by
  cases code
  all_goals intro same typed
  all_goals try exact False.elim (Bool.noConfusion same)
  all_goals have sameExact : same = rfl := Subsingleton.elim _ _
  all_goals cases sameExact
  all_goals
    simp only [K1InfinityRuleCode.conclusion, K1InfinityJudgment.context,
      K1InfinityJudgment.scope] at typed
  all_goals
    dsimp [K1InfinityRuleCode.sameContextRequests,
      K1InfinityRelationArguments.substitutionRequests,
      K1InfinitySubstitutionRequestList.targets, K1InfinitySubstitutionRequest.target,
      K1InfinityRuleCode.premises, K1InfinityRuleCode.formationPrefix,
      K1InfinityRuleCode.specificPremises, K1InfinityRuleCode.substituteAt,
      K1InfinityRuleCode.conclusion, K1InfinityJudgment.context, K1InfinityJudgment.scope,
      K1InfinityJudgment.view, K1InfinityJudgmentAt.substitute,
      K1InfinityJudgmentAt.judgment]
  all_goals
    try rw [K1InfinityRawType.substitute_instantiate]
    try rw [K1InfinityRawTerm.substitute_instantiate]
    try rw [K1InfinityRawType.substitute_instantiateTwo]
    try rw [K1InfinityPolynomialCode.action_substitute]
    try rw [K1InfinityRuleSupport.identityResultType_substitute]
    try rw [K1InfinityRuleSupport.wRecursiveFunction_substitute]
    try rw [K1InfinityRuleSupport.polynomialProductMapResult_substitute]
  case typeRelation context symbol arguments =>
    exact congrArg
      (fun remaining => K1InfinityJudgment.wellFormedContext target :: remaining)
      (relationSubstitutionRequestsTargets target arguments typed)
  all_goals
    repeat' first
      | rw [K1InfinityRawType.substitute]
      | rw [K1InfinityRawTerm.substitute]
      | rw [K1InfinityPolynomialCode.substitute]
      | rw [K1InfinityRelationArguments.substitute]
      | rw [K1InfinityRawType.substitute_weaken_naturality]
      | rw [K1InfinityRawTerm.substitute_weaken_naturality]
      | rw [K1InfinityPolynomialCode.substitute_weaken_naturality]
      | rw [K1InfinityRuleSupport.identityReflexiveType_substitute]
      | rw [K1InfinityRuleSupport.identityResultType_substitute]
      | rw [K1InfinityPolynomialCode.action_substitute]
      | rw [K1InfinityRuleSupport.wRecursiveFunction_substitute]
      | rw [K1InfinityRuleSupport.polynomialProductMapResult_substitute]
      | rw [K1InfinityRuleSupport.coinductivePolynomialAt_substitute]
      | rw [K1InfinityRuleSupport.stepType_substitute]
      | rw [K1InfinityRuleSupport.betaRight_substitute]
  all_goals rfl

/-- For every rule classified as same-context, the exhaustive request table
calculates exactly the premise list of the structurally substituted rule. -/
theorem K1InfinityRuleCode.sameContextRequests_targetsExact
    {signature : K1InfinitySignature base} {targetScope : Nat}
    (code : K1InfinityRuleCode signature)
    (same : code.hasOnlySameContextPremises = true)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature code.conclusion.context target) :
    (code.sameContextRequests same target typed).targets =
      (code.substituteAt target typed.map).premises :=
  sameContextRequestsTargetsExactGeneral code target same typed

/-- Recover the hereditary context authority from the exact rule application.
Every non-context rule stores it in its first formation premise; context
extension additionally records the last declaration formation and its own
recursive substitution capability. -/
def k1InfinityContextSubstitutionAuthorityOfRule
    {signature : K1InfinitySignature base}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1InfinityRuleSystem signature).premises rule))
    (closures : K1InfinitySubstitutionClosureList signature
      ((k1InfinityRuleSystem signature).premises rule)) :
    K1InfinityContextSubstitutionAuthority signature
      ((k1InfinityRuleSystem signature).conclusion rule).context :=
  match rule with
  | ⟨code, accepted⟩ =>
      match code with
      | .contextEmpty =>
          let sourceFormation : Derivation signature
              (.wellFormedContext (.empty : K1InfinityContext signature 0)) :=
            .apply
              (⟨K1InfinityRuleCode.contextEmpty, accepted⟩ : Rule signature)
              premises
          .empty sourceFormation (fun index => Fin.elim0 index)
      | .contextExtend context type =>
          let sourceFormation : Derivation signature
              (.wellFormedContext (context.append type)) :=
            .apply
              (⟨K1InfinityRuleCode.contextExtend context type, accepted⟩ :
                Rule signature)
              premises
          let initial :=
            (firstK1InfinitySubstitutionClosure closures).contextAuthority
          let typeFormation := secondK1InfinityPremiseDerivation premises
          let weakenedTypeFormation := k1InfinityWeakenDerivationAt
            (judgment := .wellFormedType context type)
            (@K1InfinityContextSuffix.nil base signature _ context)
            type typeFormation typeFormation
          let variableTyping : (index : Fin (_ + 1)) →
              Derivation signature
                (.hasType (context.append type) (.variable index)
                  ((context.append type).lookup index)) := fun index =>
            match index with
            | ⟨0, _⟩ =>
                .apply
                  (K1InfinityChecking.acceptedRule signature
                    (.variable (context.append type)
                      ⟨0, Nat.zero_lt_succ _⟩))
                  (.cons sourceFormation
                    (.cons weakenedTypeFormation .nil))
            | ⟨position + 1, bound⟩ =>
                let oldIndex : Fin _ :=
                  ⟨position, Nat.lt_of_succ_lt_succ bound⟩
                k1InfinityWeakenDerivationAt
                  (judgment := .hasType context (.variable oldIndex)
                    (context.lookup oldIndex))
                  (@K1InfinityContextSuffix.nil base signature _ context)
                  type typeFormation (initial.variableTyping oldIndex)
          .extend sourceFormation initial typeFormation
            (secondK1InfinitySubstitutionClosure closures).capability
            variableTyping
      | .typeEmpty _ | .typeUnit _ | .typePi _ _ _ | .typeSigma _ _ _
      | .typeSum _ _ _ | .typeIdentity _ _ _ _ | .typeRelation _ _ _
      | .polynomialConstant _ _ | .polynomialRecursive _
      | .polynomialSum _ _ _ | .polynomialProduct _ _ _ | .typeW _ _
      | .variable _ _ | .emptyElim _ _ _ | .unitIntro _
      | .unitElim _ _ _ _
      | .abstraction _ _ _ _ | .application _ _ _ _ _
      | .sigmaPair _ _ _ _ _ | .sigmaFirst _ _ _ _
      | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _ | .sumRight _ _ _ _
      | .sumElim _ _ _ _ _ _ _ | .refl _ _ _
      | .identityElim _ _ _ _ _ _ _ | .wSup _ _ _
      | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
      | .typeReflexivity _ _ | .typeSymmetry _ _ _
      | .typeTransitivity _ _ _ _ | .termReflexivity _ _ _
      | .termSymmetry _ _ _ _ | .termTransitivity _ _ _ _ _
      | .conversion _ _ _ _ | .typeSigmaCongruence _ _ _ _
      | .sigmaPairCongruence _ _ _ _ _ _
      | .typePiCongruence _ _ _ _
      | .piAbstractionCongruence _ _ _ _ _
      | .piApplicationCongruence _ _ _ _ _ _
      | .sumLeftCongruence _ _ _ _ _
      | .sumRightCongruence _ _ _ _ _
      | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
      | .betaUnit _ _ _ | .betaPi _ _ _ _ _
      | .betaPiTypedEndpoints _ _ _ _ _
      | .betaSigmaFirst _ _ _ _ _ | .betaSigmaSecond _ _ _ _ _
      | .betaSumLeft _ _ _ _ _ _ _ | .betaSumRight _ _ _ _ _ _ _
      | .betaIdentity _ _ _ _ _ | .betaW _ _ _ _ _
      | .betaPolynomialMapConstant _ _ _ _ _ _
      | .betaPolynomialMapRecursive _ _ _ _ _
      | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
      | .betaPolynomialMapSumRight _ _ _ _ _ _ _
      | .betaPolynomialMapProduct _ _ _ _ _ _ _
      | .typeNu _ _ | .out _ _ _ | .coiter _ _ _ _ _
      | .betaOutCoiter _ _ _ _ _ | .outCongruence _ _ _ _
      | .coiterStepCongruence _ _ _ _ _ _
      | .coiterSeedCongruence _ _ _ _ _ _ =>
          (firstK1InfinitySubstitutionClosure closures).contextAuthority

/- The hereditary fold is the executable authority used by canonical
substitution.  It follows the received derivation tree once and never invokes
the checker. -/
mutual
  def k1InfinitySubstituteDerivationClosureListWithPlan
      {signature : K1InfinitySignature base}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1InfinityRuleSystem signature).premises rule)) →
        K1InfinitySubstitutionClosureList signature
          ((k1InfinityRuleSystem signature).premises rule) →
        K1InfinitySubstitutionCapability signature
          ((k1InfinityRuleSystem signature).conclusion rule)) :
      {judgments : List (K1InfinityJudgment signature)} →
        DerivationList signature judgments →
          K1InfinitySubstitutionClosureList signature judgments
    | [], .nil => .nil
    | _ :: _, .cons head tail =>
        .cons
          (k1InfinitySubstituteDerivationClosureWithPlan plan head)
          (k1InfinitySubstituteDerivationClosureListWithPlan plan tail)

  def k1InfinitySubstituteDerivationClosureWithPlan
      {signature : K1InfinitySignature base}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1InfinityRuleSystem signature).premises rule)) →
        K1InfinitySubstitutionClosureList signature
          ((k1InfinityRuleSystem signature).premises rule) →
        K1InfinitySubstitutionCapability signature
          ((k1InfinityRuleSystem signature).conclusion rule)) :
      {judgment : K1InfinityJudgment signature} →
        Derivation signature judgment →
          K1InfinitySubstitutionClosure signature judgment
    | _, .apply rule premises =>
        let closures := k1InfinitySubstituteDerivationClosureListWithPlan plan premises
        { capability := plan rule premises closures
          contextAuthority :=
            k1InfinityContextSubstitutionAuthorityOfRule rule premises closures }
end

/- The mutual fold retains a substitution capability for every received
derivation.  A rule branch may therefore invoke an immediate premise under a
freshly lifted typed receipt, rather than rebuilding that premise or running
the checker again. -/
mutual
  def k1InfinitySubstituteDerivationListCapabilitiesWithPlan
      {signature : K1InfinitySignature base}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1InfinityRuleSystem signature).premises rule)) →
        K1InfinitySubstitutionCapabilityList signature
          ((k1InfinityRuleSystem signature).premises rule) →
        K1InfinitySubstitutionCapability signature
          ((k1InfinityRuleSystem signature).conclusion rule)) :
      {judgments : List (K1InfinityJudgment signature)} →
        DerivationList signature judgments →
          K1InfinitySubstitutionCapabilityList signature judgments
    | [], .nil => .nil
    | _ :: _, .cons head tail =>
        .cons
          (k1InfinitySubstituteDerivationCapabilityWithPlan plan head)
          (k1InfinitySubstituteDerivationListCapabilitiesWithPlan plan tail)

  def k1InfinitySubstituteDerivationCapabilityWithPlan
      {signature : K1InfinitySignature base}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1InfinityRuleSystem signature).premises rule)) →
        K1InfinitySubstitutionCapabilityList signature
          ((k1InfinityRuleSystem signature).premises rule) →
        K1InfinitySubstitutionCapability signature
          ((k1InfinityRuleSystem signature).conclusion rule)) :
      {judgment : K1InfinityJudgment signature} →
        Derivation signature judgment →
          K1InfinitySubstitutionCapability signature judgment
    | _, .apply rule premises =>
        plan rule premises
          (k1InfinitySubstituteDerivationListCapabilitiesWithPlan plan premises)
end

/-- Reapply a structurally substituted accepted rule to the target derivations
calculated by an exact request list. -/
def k1InfinityRebuildSubstitutedRule
    {signature : K1InfinitySignature base} {targetScope : Nat}
    (code : K1InfinityRuleCode signature)
    (structural : code.structurallySubstitutable = true)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature code.conclusion.context target)
    (capabilities : K1InfinitySubstitutionCapabilityList signature code.premises)
    (requests : K1InfinitySubstitutionRequestList signature code.premises)
    (premisesExact : requests.targets =
      (code.substituteAt target typed.map).premises) :
    Derivation signature
      ((code.conclusion.view.substitute target typed.map).judgment) :=
  let targetPremises := capabilities.apply requests
  let alignedPremises :=
    CheckedRuleSystem.DerivationList.transport
      (system := k1InfinityRuleSystem signature) premisesExact targetPremises
  let applied : Derivation signature
      ((code.substituteAt target typed.map).conclusion) :=
    .apply
      (K1InfinityChecking.acceptedRule signature
        (code.substituteAt target typed.map))
      alignedPremises
  transportK1InfinityDerivation
    (code.substituteAt_conclusion structural target typed.map).symm applied

private theorem K1InfinityRuleCode.sameContext_structural
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature) :
    code.hasOnlySameContextPremises = true →
      code.structurallySubstitutable = true := by
  cases code
  all_goals intro same
  all_goals try exact False.elim (Bool.noConfusion same)
  all_goals rfl

/-- Substitute a same-context rule application through its complete ordered
premise capabilities. -/
def k1InfinitySubstituteSameContextRule
    {signature : K1InfinitySignature base} {targetScope : Nat}
    (code : K1InfinityRuleCode signature)
    (same : code.hasOnlySameContextPremises = true)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature code.conclusion.context target)
    (capabilities : K1InfinitySubstitutionCapabilityList signature code.premises) :
    Derivation signature
      ((code.conclusion.view.substitute target typed.map).judgment) :=
  k1InfinityRebuildSubstitutedRule code (code.sameContext_structural same) target typed
    capabilities (code.sameContextRequests same target typed)
    (code.sameContextRequests_targetsExact same target typed)

/-- Lift a typed substitution from the exact authorities produced by
generalized weakening.  The old images are not weakened syntactically alone:
their typing derivations are explicit inputs. -/
def K1InfinityTypedSubstitution.liftFromWeakening
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedSubstitution signature sourceContext targetContext)
    (sourceType : K1InfinityRawType signature sourceScope)
    (sourceTypeFormation :
      Derivation signature (.wellFormedType sourceContext sourceType))
    (targetTypeFormation :
      Derivation signature
        (.wellFormedType targetContext (sourceType.substitute typed.map)))
    (weakenedTargetTypeFormation :
      Derivation signature
        (.wellFormedType
          (targetContext.append (sourceType.substitute typed.map))
          ((sourceType.substitute typed.map).rename
            (K1InfinityRenaming.weaken targetScope))))
    (weakenedOldTyping : (index : Fin sourceScope) →
      Derivation signature
        (.hasType
          (targetContext.append (sourceType.substitute typed.map))
          ((typed.map index).rename (K1InfinityRenaming.weaken targetScope))
          (((sourceContext.lookup index).substitute typed.map).rename
            (K1InfinityRenaming.weaken targetScope)))) :
    K1InfinityTypedSubstitution signature
      (sourceContext.append sourceType)
      (targetContext.append (sourceType.substitute typed.map)) :=
  let sourceExtended :=
    extendK1InfinityContextFormation typed.sourceFormation sourceTypeFormation
  let targetExtended :=
    extendK1InfinityContextFormation typed.targetFormation targetTypeFormation
  { map := typed.map.lift
    sourceFormation := sourceExtended
    targetFormation := targetExtended
    variableTyping := fun index =>
      match index with
      | ⟨0, _bound⟩ =>
          let head : Fin (targetScope + 1) :=
            ⟨0, Nat.zero_lt_succ _⟩
          let headTyping : Derivation signature
              (.hasType
                (targetContext.append (sourceType.substitute typed.map))
                (.variable head)
                ((targetContext.append (sourceType.substitute typed.map)).lookup
                  head)) :=
            .apply
              (K1InfinityChecking.acceptedRule signature
                (.variable
                  (targetContext.append (sourceType.substitute typed.map))
                  head))
              (.cons targetExtended
                (.cons weakenedTargetTypeFormation .nil))
          transportK1InfinityDerivation
            (congrArg
              (fun expected =>
                K1InfinityJudgment.hasType
                  (targetContext.append (sourceType.substitute typed.map))
                  (.variable head) expected)
              (sourceType.substitute_weaken_naturality typed.map).symm)
            headTyping
      | ⟨position + 1, bound⟩ =>
          let oldIndex : Fin sourceScope :=
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          transportK1InfinityDerivation
            (congrArg
              (fun expected =>
                K1InfinityJudgment.hasType
                  (targetContext.append (sourceType.substitute typed.map))
                  ((typed.map oldIndex).rename
                    (K1InfinityRenaming.weaken targetScope)) expected)
              ((sourceContext.lookup oldIndex).substitute_weaken_naturality
                typed.map).symm)
            (weakenedOldTyping oldIndex) }

/-- Canonical lift of a typed substitution.  Both weakening authorities are
produced by the generalized weakening theorem from the target type formation
that was itself obtained by recursive substitution. -/
def K1InfinityTypedSubstitution.lift
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedSubstitution signature sourceContext targetContext)
    (sourceType : K1InfinityRawType signature sourceScope)
    (sourceTypeFormation :
      Derivation signature (.wellFormedType sourceContext sourceType))
    (targetTypeFormation :
      Derivation signature
        (.wellFormedType targetContext (sourceType.substitute typed.map))) :
    K1InfinityTypedSubstitution signature
      (sourceContext.append sourceType)
      (targetContext.append (sourceType.substitute typed.map)) :=
  typed.liftFromWeakening sourceType sourceTypeFormation targetTypeFormation
    (k1InfinityWeakenDerivationAt
      (judgment := .wellFormedType targetContext
        (sourceType.substitute typed.map))
      (@K1InfinityContextSuffix.nil base signature _ targetContext)
      (sourceType.substitute typed.map) targetTypeFormation
      targetTypeFormation)
    (fun index =>
      k1InfinityWeakenDerivationAt
        (judgment := .hasType targetContext (typed.map index)
          ((sourceContext.lookup index).substitute typed.map))
        (@K1InfinityContextSuffix.nil base signature _ targetContext)
        (sourceType.substitute typed.map) targetTypeFormation
        (typed.variableTyping index))

/-- Context formation is transported by the exact target formation retained
in the substitution receipt. -/
def K1InfinityTypedSubstitution.substituteContextFormation
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedSubstitution signature sourceContext targetContext)
    (_received : Derivation signature (.wellFormedContext sourceContext)) :
    Derivation signature (.wellFormedContext targetContext) :=
  typed.targetFormation

/-- The variable case consumes the pointwise substitution typing authority. -/
def K1InfinityTypedSubstitution.substituteVariable
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedSubstitution signature sourceContext targetContext)
    (index : Fin sourceScope)
    (_received : Derivation signature
      (.hasType sourceContext (.variable index)
        (sourceContext.lookup index))) :
    Derivation signature
      (.hasType targetContext (typed.map index)
        ((sourceContext.lookup index).substitute typed.map)) :=
  typed.variableTyping index

/-- Build one lifted receipt directly from an extended-context authority. -/
private structure K1InfinityContextSubstitutionExtensionData
    (signature : K1InfinitySignature base) {scope : Nat}
    (context : K1InfinityContext signature scope)
    (type : K1InfinityRawType signature scope) : Type where
  formation : Derivation signature
    (.wellFormedContext (context.append type))
  initial : K1InfinityContextSubstitutionAuthority signature context
  typeFormation : Derivation signature (.wellFormedType context type)
  typeCapability : K1InfinitySubstitutionCapability signature
    (.wellFormedType context type)

private def K1InfinityContextSubstitutionAuthority.extensionData
    {signature : K1InfinitySignature base} {scope : Nat}
    {context : K1InfinityContext signature scope}
    (authority : K1InfinityContextSubstitutionAuthority signature context) :
    match context with
    | .empty => PUnit
    | .extend initial type =>
        K1InfinityContextSubstitutionExtensionData signature initial type :=
  match authority with
  | .empty _formation _variableTyping => PUnit.unit
  | .extend formation initial typeFormation typeCapability _variableTyping =>
      { formation
        initial
        typeFormation
        typeCapability }

def K1InfinityContextSubstitutionAuthority.liftUnderLast
    {signature : K1InfinitySignature base} {baseScope targetScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {type : K1InfinityRawType signature baseScope}
    (authority : K1InfinityContextSubstitutionAuthority signature
      (base.append type))
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature base target) :
    K1InfinityTypedSubstitution signature (base.append type)
      (target.append (type.substitute typed.map)) :=
  let data := authority.extensionData
  typed.lift type data.typeFormation
    (data.typeCapability (.at target typed))

/-- Build the lifted receipt required by a premise under one binder from the
hereditary formation authority retained by that very premise. -/
def K1InfinitySubstitutionClosure.liftUnderLast
    {signature : K1InfinitySignature base} {baseScope targetScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {type : K1InfinityRawType signature baseScope}
    {view : K1InfinityJudgmentAt signature (base.append type)}
    (closure : K1InfinitySubstitutionClosure signature view.judgment)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature base target) :
    K1InfinityTypedSubstitution signature (base.append type)
      (target.append (type.substitute typed.map)) :=
  match view with
  | .contextFormation => closure.contextAuthority.liftUnderLast target typed
  | .typeFormation _ => closure.contextAuthority.liftUnderLast target typed
  | .polynomialFormation _ =>
      closure.contextAuthority.liftUnderLast target typed
  | .typing _ _ => closure.contextAuthority.liftUnderLast target typed
  | .typeEquality _ _ => closure.contextAuthority.liftUnderLast target typed
  | .termEquality _ _ _ =>
      closure.contextAuthority.liftUnderLast target typed

theorem K1InfinitySubstitutionClosure.liftUnderLast_map
    {signature : K1InfinitySignature base} {baseScope targetScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {type : K1InfinityRawType signature baseScope}
    {view : K1InfinityJudgmentAt signature (base.append type)}
    (closure : K1InfinitySubstitutionClosure signature view.judgment)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature base target) :
    (closure.liftUnderLast target typed).map = typed.map.lift := by
  cases view <;> rfl

/-- Build the two successive lifted receipts required by the identity motive.
The second target formation is obtained by invoking the stored capability
under the first lift, so the proof dependency follows the two produced
context extensions in order. -/
def K1InfinityContextSubstitutionAuthority.liftUnderLastTwo
    {signature : K1InfinitySignature base} {baseScope targetScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {first : K1InfinityRawType signature baseScope}
    {second : K1InfinityRawType signature (baseScope + 1)}
    (authority : K1InfinityContextSubstitutionAuthority signature
      ((base.append first).append second))
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature base target) :
    Σ secondTarget : K1InfinityRawType signature (targetScope + 1),
      K1InfinityTypedSubstitution signature ((base.append first).append second)
        ((target.append (first.substitute typed.map)).append secondTarget) :=
  let secondData := authority.extensionData
  let firstData := secondData.initial.extensionData
  let firstLift := typed.lift first firstData.typeFormation
    (firstData.typeCapability (.at target typed))
  ⟨second.substitute firstLift.map,
    firstLift.lift second secondData.typeFormation
      (secondData.typeCapability
        (.at (target.append (first.substitute typed.map)) firstLift))⟩

/-- Build the identity-motive double lift from the hereditary authority of a
premise located under exactly those two declarations. -/
def K1InfinitySubstitutionClosure.liftUnderLastTwo
    {signature : K1InfinitySignature base} {baseScope targetScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {first : K1InfinityRawType signature baseScope}
    {second : K1InfinityRawType signature (baseScope + 1)}
    {view : K1InfinityJudgmentAt signature ((base.append first).append second)}
    (closure : K1InfinitySubstitutionClosure signature view.judgment)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature base target) :
    Σ secondTarget : K1InfinityRawType signature (targetScope + 1),
      K1InfinityTypedSubstitution signature ((base.append first).append second)
        ((target.append (first.substitute typed.map)).append secondTarget) :=
  match view with
  | .contextFormation =>
      closure.contextAuthority.liftUnderLastTwo target typed
  | .typeFormation _ =>
      closure.contextAuthority.liftUnderLastTwo target typed
  | .polynomialFormation _ =>
      closure.contextAuthority.liftUnderLastTwo target typed
  | .typing _ _ =>
      closure.contextAuthority.liftUnderLastTwo target typed
  | .typeEquality _ _ =>
      closure.contextAuthority.liftUnderLastTwo target typed
  | .termEquality _ _ _ =>
      closure.contextAuthority.liftUnderLastTwo target typed

theorem K1InfinitySubstitutionClosure.liftUnderLastTwo_map
    {signature : K1InfinitySignature base} {baseScope targetScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {first : K1InfinityRawType signature baseScope}
    {second : K1InfinityRawType signature (baseScope + 1)}
    {view : K1InfinityJudgmentAt signature ((base.append first).append second)}
    (closure : K1InfinitySubstitutionClosure signature view.judgment)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature base target) :
    (closure.liftUnderLastTwo target typed).2.map =
      typed.map.lift.lift := by
  cases view <;> rfl

theorem K1InfinitySubstitutionClosure.liftUnderLastTwo_secondTarget
    {signature : K1InfinitySignature base} {baseScope targetScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {first : K1InfinityRawType signature baseScope}
    {second : K1InfinityRawType signature (baseScope + 1)}
    {view : K1InfinityJudgmentAt signature ((base.append first).append second)}
    (closure : K1InfinitySubstitutionClosure signature view.judgment)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature base target) :
    (closure.liftUnderLastTwo target typed).1 =
      second.substitute typed.map.lift := by
  cases view <;> rfl

/-- Specialize the double lift to the exact identity-motive context. -/
def K1InfinitySubstitutionClosure.liftUnderIdentityMotive
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {source : K1InfinityContext signature sourceScope}
    {domain : K1InfinityRawType signature sourceScope}
    {left : K1InfinityRawTerm signature sourceScope}
    {motive : K1InfinityRawType signature (sourceScope + 2)}
    (closure : K1InfinitySubstitutionClosure signature
      (.wellFormedType
        (K1InfinityRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature source target) :
    Σ secondTarget : K1InfinityRawType signature (targetScope + 1),
      K1InfinityTypedSubstitution signature
        (K1InfinityRuleSupport.identityMotiveContext source domain left)
        ((target.append (domain.substitute typed.map)).append secondTarget) := by
  unfold K1InfinityRuleSupport.identityMotiveContext at closure ⊢
  exact closure.liftUnderLastTwo (view := .typeFormation motive) target typed

theorem K1InfinitySubstitutionClosure.liftUnderIdentityMotive_map
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {source : K1InfinityContext signature sourceScope}
    {domain : K1InfinityRawType signature sourceScope}
    {left : K1InfinityRawTerm signature sourceScope}
    {motive : K1InfinityRawType signature (sourceScope + 2)}
    (closure : K1InfinitySubstitutionClosure signature
      (.wellFormedType
        (K1InfinityRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature source target) :
    (closure.liftUnderIdentityMotive target typed).2.map =
      typed.map.lift.lift := by
  unfold K1InfinitySubstitutionClosure.liftUnderIdentityMotive
  exact K1InfinitySubstitutionClosure.liftUnderLastTwo_map _ target typed

theorem K1InfinitySubstitutionClosure.liftUnderIdentityMotive_secondTarget
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {source : K1InfinityContext signature sourceScope}
    {domain : K1InfinityRawType signature sourceScope}
    {left : K1InfinityRawTerm signature sourceScope}
    {motive : K1InfinityRawType signature (sourceScope + 2)}
    (closure : K1InfinitySubstitutionClosure signature
      (.wellFormedType
        (K1InfinityRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature source target) :
    (closure.liftUnderIdentityMotive target typed).1 =
      ((K1InfinityRawType.identity
        (domain.rename (K1InfinityRenaming.weaken sourceScope))
        (left.rename (K1InfinityRenaming.weaken sourceScope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)).substitute typed.map.lift) := by
  unfold K1InfinitySubstitutionClosure.liftUnderIdentityMotive
  exact K1InfinitySubstitutionClosure.liftUnderLastTwo_secondTarget _ target typed

/-- The two successively produced extensions calculate exactly the canonical
identity-motive context in the target.  This is the public context equality
consumed by identity elimination and its computation rule. -/
theorem K1InfinitySubstitutionClosure.liftUnderIdentityMotive_targetContext
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {source : K1InfinityContext signature sourceScope}
    {domain : K1InfinityRawType signature sourceScope}
    {left : K1InfinityRawTerm signature sourceScope}
    {motive : K1InfinityRawType signature (sourceScope + 2)}
    (closure : K1InfinitySubstitutionClosure signature
      (.wellFormedType
        (K1InfinityRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature source target) :
    (target.append (domain.substitute typed.map)).append
        (closure.liftUnderIdentityMotive target typed).1 =
      K1InfinityRuleSupport.identityMotiveContext target
        (domain.substitute typed.map) (left.substitute typed.map) := by
  rw [closure.liftUnderIdentityMotive_secondTarget target typed]
  exact K1InfinityRuleSupport.identityMotiveContext_substitute
    target domain left typed.map

/-- Complete proof-relevant request table for every structurally
substitutable rule.  Each bound premise builds its lift from that premise's
own hereditary context authority. -/
def K1InfinityRuleCode.substitutionRequests
    {signature : K1InfinitySignature base} {targetScope : Nat}
    (code : K1InfinityRuleCode signature)
    (structural : code.structurallySubstitutable = true)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature code.conclusion.context target)
    (closures : K1InfinitySubstitutionClosureList signature code.premises) :
    K1InfinitySubstitutionRequestList signature code.premises :=
  if same : code.hasOnlySameContextPremises = true then
    code.sameContextRequests same target typed
  else
    match code with
    | .typePi context domain codomain =>
        let lifted :=
          (thirdK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .typeFormation codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .typeSigma context domain codomain =>
        let lifted :=
          (thirdK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .typeFormation codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .polynomialProduct context domain body =>
        let lifted :=
          (thirdK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .polynomialFormation body) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .abstraction context domain codomain body =>
        let codomainLift :=
          (fourthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .typeFormation codomain) target typed
        let bodyLift :=
          (fifthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .typing body codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at _ codomainLift)
            (.cons (.at _ bodyLift) .nil))))
    | .sumElim context left right result _scrutinee leftCase rightCase =>
        let leftLift :=
          (fifthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := left)
            (view := .typing leftCase
              (result.rename (K1InfinityRenaming.weaken _))) target typed
        let rightLift :=
          (sixthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := right)
            (view := .typing rightCase
              (result.rename (K1InfinityRenaming.weaken _))) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at _ leftLift) (.cons (.at _ rightLift) .nil)))))
    | .identityElim _context _domain _left _right _proof _motive
        _reflexiveCase =>
        let motiveLift :=
          (seventhK1InfinitySubstitutionClosure closures).liftUnderIdentityMotive
            target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at target typed) (.cons (.at target typed)
              (.cons (.at _ motiveLift.2)
                (.cons (.at target typed) .nil)))))))
    | .typeSigmaCongruence context domain left right =>
        let lifted :=
          (thirdK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .typeEquality left right) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .piAbstractionCongruence context domain left right codomain =>
        let lifted :=
          (thirdK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .termEquality left right codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .typePiCongruence context domain left right =>
        let lifted :=
          (fourthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .typeEquality left right) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at _ lifted) .nil)))
    | .betaPi context domain codomain body _argument =>
        let lifted :=
          (thirdK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := domain)
            (view := .typing body codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) (.cons (.at target typed) .nil)))
    | .betaSumLeft context left right result leftCase rightCase _value =>
        let leftLift :=
          (fifthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := left)
            (view := .typing leftCase
              (result.rename (K1InfinityRenaming.weaken _))) target typed
        let rightLift :=
          (sixthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := right)
            (view := .typing rightCase
              (result.rename (K1InfinityRenaming.weaken _))) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at _ leftLift) (.cons (.at _ rightLift) .nil)))))
    | .betaSumRight context left right result leftCase rightCase _value =>
        let leftLift :=
          (fifthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := left)
            (view := .typing leftCase
              (result.rename (K1InfinityRenaming.weaken _))) target typed
        let rightLift :=
          (sixthK1InfinitySubstitutionClosure closures).liftUnderLast
            (type := right)
            (view := .typing rightCase
              (result.rename (K1InfinityRenaming.weaken _))) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at _ leftLift) (.cons (.at _ rightLift) .nil)))))
    | .betaIdentity _context _domain _value _motive _reflexiveCase =>
        let motiveLift :=
          (fifthK1InfinitySubstitutionClosure closures).liftUnderIdentityMotive
            target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at _ motiveLift.2)
              (.cons (.at target typed) .nil)))))
    | .contextEmpty | .contextExtend _ _ | .variable _ _ =>
        nomatch structural
    | .typeEmpty _ | .typeUnit _ | .typeSum _ _ _
    | .typeIdentity _ _ _ _ | .typeRelation _ _ _
    | .polynomialConstant _ _ | .polynomialRecursive _
    | .polynomialSum _ _ _ | .typeW _ _ | .emptyElim _ _ _
    | .unitIntro _ | .unitElim _ _ _ _ | .application _ _ _ _ _
    | .sigmaPair _ _ _ _ _
    | .sigmaFirst _ _ _ _ | .sigmaSecond _ _ _ _ | .sumLeft _ _ _ _
    | .sumRight _ _ _ _ | .refl _ _ _ | .wSup _ _ _
    | .polynomialMap _ _ _ _ _ _ | .wRec _ _ _ _ _
    | .typeReflexivity _ _ | .typeSymmetry _ _ _
    | .typeTransitivity _ _ _ _ | .termReflexivity _ _ _
    | .termSymmetry _ _ _ _ | .termTransitivity _ _ _ _ _
    | .conversion _ _ _ _ | .sigmaPairCongruence _ _ _ _ _ _
    | .piApplicationCongruence _ _ _ _ _ _
    | .sumLeftCongruence _ _ _ _ _ | .sumRightCongruence _ _ _ _ _
    | .nondependentApplicationArgumentCongruence _ _ _ _ _ _
    | .betaUnit _ _ _ | .betaPiTypedEndpoints _ _ _ _ _
    | .betaSigmaFirst _ _ _ _ _
    | .betaSigmaSecond _ _ _ _ _ | .betaW _ _ _ _ _
    | .betaPolynomialMapConstant _ _ _ _ _ _
    | .betaPolynomialMapRecursive _ _ _ _ _
    | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
    | .betaPolynomialMapSumRight _ _ _ _ _ _ _
    | .betaPolynomialMapProduct _ _ _ _ _ _ _
    | .typeNu _ _ | .out _ _ _ | .coiter _ _ _ _ _
    | .betaOutCoiter _ _ _ _ _ | .outCongruence _ _ _ _
    | .coiterStepCongruence _ _ _ _ _ _
    | .coiterSeedCongruence _ _ _ _ _ _ =>
        nomatch same rfl

/-- The complete request table computes exactly the premise list of the
structurally substituted rule, including all one- and two-binder contexts. -/
theorem K1InfinityRuleCode.substitutionRequests_targetsExact
    {signature : K1InfinitySignature base} {targetScope : Nat}
    (code : K1InfinityRuleCode signature)
    (structural : code.structurallySubstitutable = true)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature code.conclusion.context target)
    (closures : K1InfinitySubstitutionClosureList signature code.premises) :
    (code.substitutionRequests structural target typed closures).targets =
      (code.substituteAt target typed.map).premises := by
  by_cases same : code.hasOnlySameContextPremises = true
  · rw [K1InfinityRuleCode.substitutionRequests, dif_pos same]
    exact code.sameContextRequests_targetsExact same target typed
  · rw [K1InfinityRuleCode.substitutionRequests, dif_neg same]
    cases code
    all_goals try exact False.elim (Bool.noConfusion structural)
    all_goals try exact False.elim (same rfl)
    all_goals
      dsimp [K1InfinityRuleCode.conclusion, K1InfinityJudgment.context,
        K1InfinityJudgment.scope] at typed
    all_goals
      dsimp [K1InfinityRuleCode.premises, K1InfinityRuleCode.formationPrefix,
        K1InfinityRuleCode.specificPremises] at closures
    all_goals
      dsimp [K1InfinitySubstitutionRequestList.targets,
        K1InfinitySubstitutionRequest.target, K1InfinityRuleCode.premises,
        K1InfinityRuleCode.formationPrefix, K1InfinityRuleCode.specificPremises,
        K1InfinityRuleCode.substituteAt, K1InfinityRuleCode.conclusion,
        K1InfinityJudgment.context, K1InfinityJudgment.scope, K1InfinityJudgment.view,
        K1InfinityJudgmentAt.substitute, K1InfinityJudgmentAt.judgment]
    all_goals
      repeat' first
        | rw [K1InfinitySubstitutionClosure.liftUnderLast_map]
        | rw [K1InfinitySubstitutionClosure.liftUnderIdentityMotive_map]
        | rw [K1InfinitySubstitutionClosure.liftUnderIdentityMotive_targetContext]
        | rw [K1InfinityRawTerm.substitute]
        | rw [K1InfinityRawType.substitute]
        | rw [K1InfinityPolynomialCode.substitute]
        | rw [K1InfinityRawType.substitute_weaken_naturality]
        | rw [K1InfinityRawTerm.substitute_weaken_naturality]
        | rw [K1InfinityPolynomialCode.substitute_weaken_naturality]
        | rw [K1InfinityRawType.substitute_instantiate]
        | rw [K1InfinityRawTerm.substitute_instantiate]
        | rw [K1InfinityRawType.substitute_instantiateTwo]
        | rw [K1InfinityPolynomialCode.action_substitute]
        | rw [K1InfinityRuleSupport.identityMotiveContext_substitute]
        | rw [K1InfinityRuleSupport.identityReflexiveType_substitute]
        | rw [K1InfinityRuleSupport.identityResultType_substitute]
        | rw [K1InfinityRuleSupport.wRecursiveFunction_substitute]
        | rw [K1InfinityRuleSupport.polynomialProductMapResult_substitute]
        | rw [K1InfinityRuleSupport.coinductivePolynomialAt_substitute]
        | rw [K1InfinityRuleSupport.stepType_substitute]
        | rw [K1InfinityRuleSupport.betaRight_substitute]
    all_goals rfl

/-- The `Pi` formation branch demonstrates the canonical one-binder pattern:
the stored domain formation is substituted first and the resulting authority
is consumed by the lifted receipt for the codomain premise. -/
def k1InfinitySubstituteTypePiRule
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    (source : K1InfinityContext signature sourceScope)
    (domain : K1InfinityRawType signature sourceScope)
    (codomain : K1InfinityRawType signature (sourceScope + 1))
    (premises : DerivationList signature
      (K1InfinityRuleCode.typePi source domain codomain).premises)
    (capabilities : K1InfinitySubstitutionCapabilityList signature
      (K1InfinityRuleCode.typePi source domain codomain).premises)
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature source target) :
    Derivation signature
      (((K1InfinityRuleCode.typePi source domain codomain).conclusion.view.substitute
        target typed.map).judgment) :=
  let targetDomainFormation :=
    secondK1InfinitySubstitutionCapability capabilities (.at target typed)
  let lifted := typed.lift domain (secondK1InfinityPremiseDerivation premises)
    targetDomainFormation
  let requests : K1InfinitySubstitutionRequestList signature
      (K1InfinityRuleCode.typePi source domain codomain).premises :=
    .cons (.at target typed) (.cons (.at target typed)
      (.cons (.at (target.append (domain.substitute typed.map)) lifted) .nil))
  k1InfinityRebuildSubstitutedRule (.typePi source domain codomain) rfl target typed
    capabilities requests (by
      have liftedMap : lifted.map = typed.map.lift := rfl
      dsimp [requests, K1InfinitySubstitutionRequestList.targets,
        K1InfinitySubstitutionRequest.target, K1InfinityRuleCode.premises,
        K1InfinityRuleCode.formationPrefix, K1InfinityRuleCode.specificPremises,
        K1InfinityRuleCode.substituteAt, K1InfinityRuleCode.conclusion,
        K1InfinityJudgment.context, K1InfinityJudgment.scope, K1InfinityJudgment.view,
        K1InfinityJudgmentAt.substitute, K1InfinityJudgmentAt.judgment]
      rw [liftedMap])

private inductive DirectSubstitutionCode
    {signature : K1InfinitySignature base} :
    K1InfinityRuleCode signature → Type
  | contextEmpty : DirectSubstitutionCode .contextEmpty
  | contextExtend {scope : Nat}
      (context : K1InfinityContext signature scope)
      (type : K1InfinityRawType signature scope) :
      DirectSubstitutionCode (.contextExtend context type)
  | variable {scope : Nat}
      (context : K1InfinityContext signature scope) (index : Fin scope) :
      DirectSubstitutionCode (.variable context index)

private def directSubstitutionCodeOfNotStructural
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature) :
    (¬code.structurallySubstitutable = true) →
      DirectSubstitutionCode code := by
  cases code
  all_goals intro notStructural
  case contextEmpty => exact .contextEmpty
  case contextExtend context type => exact .contextExtend context type
  case «variable» context index => exact .variable context index
  all_goals exact False.elim (notStructural rfl)

private def directSubstitutionCapability
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    (direct : DirectSubstitutionCode code)
    (accepted : (k1InfinityRuleSystem signature).ruleWellFormed code = true)
    (premises : DerivationList signature
      ((k1InfinityRuleSystem signature).premises ⟨code, accepted⟩)) :
    K1InfinitySubstitutionCapability signature
      ((k1InfinityRuleSystem signature).conclusion ⟨code, accepted⟩) :=
  match direct with
  | .contextEmpty => fun request =>
      match request with
      | .at _target typed =>
          let received : Derivation signature
              (.wellFormedContext (.empty : K1InfinityContext signature 0)) :=
            CheckedRuleSystem.Derivation.apply
              (system := k1InfinityRuleSystem signature)
              ⟨K1InfinityRuleCode.contextEmpty, accepted⟩ premises
          typed.substituteContextFormation received
  | .contextExtend context type => fun request =>
      match request with
      | .at _target typed =>
          let received : Derivation signature
              (.wellFormedContext (context.append type)) :=
            CheckedRuleSystem.Derivation.apply
              (system := k1InfinityRuleSystem signature)
              ⟨K1InfinityRuleCode.contextExtend context type, accepted⟩ premises
          typed.substituteContextFormation received
  | .variable context index => fun request =>
      match request with
      | .at _target typed =>
          let received : Derivation signature
              (.hasType context (.variable index) (context.lookup index)) :=
            CheckedRuleSystem.Derivation.apply
              (system := k1InfinityRuleSystem signature)
              ⟨K1InfinityRuleCode.variable context index, accepted⟩ premises
          typed.substituteVariable index received

/-- Canonical action of one received rule application on an arbitrary typed
substitution request.  Context formation and variables consume their stored
authorities directly.  Every other constructor is rebuilt from the recursive
capabilities of its exact premise list and the exhaustive structural request
table above. -/
def k1InfinityCanonicalSubstitutionPlan
    {signature : K1InfinitySignature base}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1InfinityRuleSystem signature).premises rule))
    (closures : K1InfinitySubstitutionClosureList signature
      ((k1InfinityRuleSystem signature).premises rule)) :
    K1InfinitySubstitutionCapability signature
      ((k1InfinityRuleSystem signature).conclusion rule) :=
  fun request =>
    match request with
    | .at target typed =>
        match rule with
        | ⟨code, accepted⟩ =>
            if structural : code.structurallySubstitutable = true then
              k1InfinityRebuildSubstitutedRule code structural target typed
                closures.capabilities
                (code.substitutionRequests structural target typed closures)
                (code.substitutionRequests_targetsExact structural target
                  typed closures)
            else
              directSubstitutionCapability code
                (directSubstitutionCodeOfNotStructural code structural)
                accepted premises (.at target typed)

/-- Substitution admissibility for all six judgment forms and every accepted
`K1Infinity` rule.  The recursive fold retains the hereditary context authority of
each received premise; the final request therefore consumes the exact typed
substitution rather than reconstructing a checker result. -/
def k1InfinitySubstituteDerivationAt
    {signature : K1InfinitySignature base} {targetScope : Nat}
    {judgment : K1InfinityJudgment signature}
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedSubstitution signature judgment.context target)
    (received : Derivation signature judgment) :
    Derivation signature
      ((judgment.view.substitute target typed.map).judgment) :=
  let closure :=
    k1InfinitySubstituteDerivationClosureWithPlan k1InfinityCanonicalSubstitutionPlan received
  closure.capability (.at target typed)


end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionRequest
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionRequest.target
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionRequestList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionRequestList.targets
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionCapability
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionCapabilityList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionCapabilityList.apply
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSubstitutionAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSubstitutionAuthority.variableTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosureList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosureList.capabilities
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.hasOnlySameContextPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArguments.substitutionRequests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.sameContextRequests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.sameContextRequests_targetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityContextSubstitutionAuthorityOfRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySubstituteDerivationClosureListWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySubstituteDerivationClosureWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySubstituteDerivationListCapabilitiesWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySubstituteDerivationCapabilityWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityRebuildSubstitutedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySubstituteSameContextRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedSubstitution.liftFromWeakening
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedSubstitution.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedSubstitution.substituteContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedSubstitution.substituteVariable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSubstitutionAuthority.liftUnderLast
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderLast
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderLast_map
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSubstitutionAuthority.liftUnderLastTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderLastTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderLastTwo_map
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderLastTwo_secondTarget
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderIdentityMotive
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderIdentityMotive_map
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderIdentityMotive_secondTarget
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySubstitutionClosure.liftUnderIdentityMotive_targetContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.substitutionRequests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.substitutionRequests_targetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySubstituteTypePiRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityCanonicalSubstitutionPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinitySubstituteDerivationAt
/- AXIOM_AUDIT_END -/
