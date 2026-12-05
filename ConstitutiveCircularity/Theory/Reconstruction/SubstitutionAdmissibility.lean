import ConstitutiveCircularity.Theory.Reconstruction.WeakeningAdmissibility
import ConstitutiveCircularity.Theory.Reconstruction.FormationInversion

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

open K1pChecking

/-- A proof-relevant simultaneous substitution. -/
structure K1pTypedSubstitution
    (signature : K1pBindingSignature)
    {sourceScope targetScope : Nat}
    (sourceContext : K1pContext signature sourceScope)
    (targetContext : K1pContext signature targetScope) : Type where
  map : K1pSubstitution signature sourceScope targetScope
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
inductive K1pSubstitutionRequest
    (signature : K1pBindingSignature) : K1pJudgment signature → Type
  | at {judgment : K1pJudgment signature} {targetScope : Nat}
      (targetContext : K1pContext signature targetScope)
      (typed : K1pTypedSubstitution signature judgment.context targetContext) :
      K1pSubstitutionRequest signature judgment

/-- Exact target judgment calculated by a typed substitution request. -/
def K1pSubstitutionRequest.target
    {signature : K1pBindingSignature} {judgment : K1pJudgment signature} :
    K1pSubstitutionRequest signature judgment → K1pJudgment signature
  | .at targetContext typed =>
      (judgment.view.substitute targetContext typed.map).judgment

/-- Ordered typed-substitution requests aligned with an exact premise list. -/
inductive K1pSubstitutionRequestList
    (signature : K1pBindingSignature) :
    List (K1pJudgment signature) → Type
  | nil : K1pSubstitutionRequestList signature []
  | cons {head : K1pJudgment signature}
      {tail : List (K1pJudgment signature)} :
      K1pSubstitutionRequest signature head →
      K1pSubstitutionRequestList signature tail →
      K1pSubstitutionRequestList signature (head :: tail)

/-- Pointwise target judgments of an ordered substitution request list. -/
def K1pSubstitutionRequestList.targets
    {signature : K1pBindingSignature} :
    {judgments : List (K1pJudgment signature)} →
      K1pSubstitutionRequestList signature judgments →
        List (K1pJudgment signature)
  | _, .nil => []
  | _, .cons head tail => head.target :: tail.targets

/-- A derivation capability is deliberately polymorphic in the target
context and typed substitution.  This is what permits a rule branch to invoke
the recursive result under a freshly constructed lifted receipt. -/
def K1pSubstitutionCapability
    (signature : K1pBindingSignature)
    (judgment : K1pJudgment signature) : Type :=
  (request : K1pSubstitutionRequest signature judgment) →
    Derivation signature request.target

/-- Recursive capabilities aligned with every derivation in a premise list. -/
inductive K1pSubstitutionCapabilityList
    (signature : K1pBindingSignature) :
    List (K1pJudgment signature) → Type
  | nil : K1pSubstitutionCapabilityList signature []
  | cons {head : K1pJudgment signature}
      {tail : List (K1pJudgment signature)} :
      K1pSubstitutionCapability signature head →
      K1pSubstitutionCapabilityList signature tail →
      K1pSubstitutionCapabilityList signature (head :: tail)

/-- Apply aligned recursive capabilities to aligned typed requests. -/
def K1pSubstitutionCapabilityList.apply
    {signature : K1pBindingSignature} :
    {judgments : List (K1pJudgment signature)} →
      K1pSubstitutionCapabilityList signature judgments →
      (requests : K1pSubstitutionRequestList signature judgments) →
        DerivationList signature requests.targets
  | _, .nil, .nil => .nil
  | _, .cons head tail, .cons headRequest tailRequests =>
      .cons (head headRequest) (tail.apply tailRequests)

/-- Hereditary authority of a formed context.  At an extension it retains the
exact stored formation of the last declaration together with its recursive
substitution capability.  Binder branches consume this data directly. -/
inductive K1pContextSubstitutionAuthority
    (signature : K1pBindingSignature) :
    {scope : Nat} → K1pContext signature scope → Type
  | empty
      (formation : Derivation signature
        (.wellFormedContext (.empty : K1pContext signature 0)))
      (variableTyping : (index : Fin 0) →
        Derivation signature
          (.hasType (.empty : K1pContext signature 0) (.variable index)
            ((.empty : K1pContext signature 0).lookup index))) :
      K1pContextSubstitutionAuthority signature .empty
  | extend {scope : Nat} {context : K1pContext signature scope}
      {type : K1pRawType signature scope}
      (formation : Derivation signature
        (.wellFormedContext (context.append type)))
      (initial : K1pContextSubstitutionAuthority signature context)
      (typeFormation : Derivation signature
        (.wellFormedType context type))
      (typeCapability : K1pSubstitutionCapability signature
        (.wellFormedType context type))
      (variableTyping : (index : Fin (scope + 1)) →
        Derivation signature
          (.hasType (context.append type) (.variable index)
            ((context.append type).lookup index))) :
      K1pContextSubstitutionAuthority signature (context.append type)

/-- The variable receipts produced together with the hereditary context
authority. -/
def K1pContextSubstitutionAuthority.variableTyping
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope} :
    K1pContextSubstitutionAuthority signature context →
      (index : Fin scope) →
        Derivation signature
          (.hasType context (.variable index) (context.lookup index))
  | .empty _formation receipts => receipts
  | .extend _formation _initial _typeFormation _typeCapability receipts =>
      receipts

/-- A recursive substitution result together with the exact hereditary
formation authority of the context carried by its source judgment. -/
structure K1pSubstitutionClosure
    (signature : K1pBindingSignature)
    (judgment : K1pJudgment signature) : Type where
  capability : K1pSubstitutionCapability signature judgment
  contextAuthority :
    K1pContextSubstitutionAuthority signature judgment.context

/-- Hereditary closures aligned with an exact premise list. -/
inductive K1pSubstitutionClosureList
    (signature : K1pBindingSignature) :
    List (K1pJudgment signature) → Type
  | nil : K1pSubstitutionClosureList signature []
  | cons {head : K1pJudgment signature}
      {tail : List (K1pJudgment signature)} :
      K1pSubstitutionClosure signature head →
      K1pSubstitutionClosureList signature tail →
      K1pSubstitutionClosureList signature (head :: tail)

/-- Forget only the hereditary context component, retaining the ordered
recursive capabilities. -/
def K1pSubstitutionClosureList.capabilities
    {signature : K1pBindingSignature} :
    {judgments : List (K1pJudgment signature)} →
      K1pSubstitutionClosureList signature judgments →
        K1pSubstitutionCapabilityList signature judgments
  | _, .nil => .nil
  | _, .cons head tail =>
      .cons head.capability tail.capabilities

private def firstK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {head : K1pJudgment signature} {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature (head :: tail) →
      K1pSubstitutionClosure signature head
  | .cons head _ => head

private def secondK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {first second : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature (first :: second :: tail) →
      K1pSubstitutionClosure signature second
  | .cons _ (.cons second _) => second

private def thirdK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {first second third : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature
      (first :: second :: third :: tail) →
      K1pSubstitutionClosure signature third
  | .cons _ (.cons _ (.cons third _)) => third

private def fourthK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {first second third fourth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature
      (first :: second :: third :: fourth :: tail) →
      K1pSubstitutionClosure signature fourth
  | .cons _ (.cons _ (.cons _ (.cons fourth _))) => fourth

private def fifthK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {first second third fourth fifth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: tail) →
      K1pSubstitutionClosure signature fifth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons fifth _)))) => fifth

private def sixthK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {first second third fourth fifth sixth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: tail) →
      K1pSubstitutionClosure signature sixth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons sixth _))))) => sixth

private def seventhK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {first second third fourth fifth sixth seventh : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: seventh ::
        tail) → K1pSubstitutionClosure signature seventh
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons seventh _)))))) => seventh

private def eighthK1pSubstitutionClosure
    {signature : K1pBindingSignature}
    {first second third fourth fifth sixth seventh eighth :
      K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionClosureList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: seventh ::
        eighth :: tail) → K1pSubstitutionClosure signature eighth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons _ (.cons eighth _))))))) => eighth

private def firstK1pSubstitutionCapability
    {signature : K1pBindingSignature}
    {head : K1pJudgment signature} {tail : List (K1pJudgment signature)} :
    K1pSubstitutionCapabilityList signature (head :: tail) →
      K1pSubstitutionCapability signature head
  | .cons head _ => head

private def secondK1pSubstitutionCapability
    {signature : K1pBindingSignature}
    {first second : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionCapabilityList signature (first :: second :: tail) →
      K1pSubstitutionCapability signature second
  | .cons _ (.cons second _) => second

private def thirdK1pSubstitutionCapability
    {signature : K1pBindingSignature}
    {first second third : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionCapabilityList signature
      (first :: second :: third :: tail) →
      K1pSubstitutionCapability signature third
  | .cons _ (.cons _ (.cons third _)) => third

private def fourthK1pSubstitutionCapability
    {signature : K1pBindingSignature}
    {first second third fourth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionCapabilityList signature
      (first :: second :: third :: fourth :: tail) →
      K1pSubstitutionCapability signature fourth
  | .cons _ (.cons _ (.cons _ (.cons fourth _))) => fourth

private def fifthK1pSubstitutionCapability
    {signature : K1pBindingSignature}
    {first second third fourth fifth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionCapabilityList signature
      (first :: second :: third :: fourth :: fifth :: tail) →
      K1pSubstitutionCapability signature fifth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons fifth _)))) => fifth

private def sixthK1pSubstitutionCapability
    {signature : K1pBindingSignature}
    {first second third fourth fifth sixth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    K1pSubstitutionCapabilityList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: tail) →
      K1pSubstitutionCapability signature sixth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons sixth _))))) => sixth

private def thirdK1pDerivation
    {signature : K1pBindingSignature}
    {first second third : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    DerivationList signature (first :: second :: third :: tail) →
      Derivation signature third
  | .cons _ (.cons _ (.cons third _)) => third

private def fourthK1pDerivation
    {signature : K1pBindingSignature}
    {first second third fourth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    DerivationList signature (first :: second :: third :: fourth :: tail) →
      Derivation signature fourth
  | .cons _ (.cons _ (.cons _ (.cons fourth _))) => fourth

private def fifthK1pDerivation
    {signature : K1pBindingSignature}
    {first second third fourth fifth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    DerivationList signature
      (first :: second :: third :: fourth :: fifth :: tail) →
      Derivation signature fifth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons fifth _)))) => fifth

private def sixthK1pDerivation
    {signature : K1pBindingSignature}
    {first second third fourth fifth sixth : K1pJudgment signature}
    {tail : List (K1pJudgment signature)} :
    DerivationList signature
      (first :: second :: third :: fourth :: fifth :: sixth :: tail) →
      Derivation signature sixth
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons sixth _))))) => sixth

/-- Closed classifier for rules whose complete premise list stays in the
context of their conclusion. -/
def K1pRuleCode.hasOnlySameContextPremises
    {signature : K1pBindingSignature} : K1pRuleCode signature → Bool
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
  | .betaPolynomialMapProduct _ _ _ _ _ _ _ => true

/-- Requests for all relation-argument formation premises in their retained
context. -/
def K1pRelationArguments.substitutionRequests
    {signature : K1pBindingSignature} {scope targetScope arity : Nat}
    {context : K1pContext signature scope}
    {target : K1pContext signature targetScope}
    (typed : K1pTypedSubstitution signature context target) :
    (arguments : K1pRelationArguments signature scope arity) →
      K1pSubstitutionRequestList signature
        (arguments.formationPremises context)
  | .nil => .nil
  | .cons _ _ tail =>
      .cons (.at target typed)
        (.cons (.at target typed) (tail.substitutionRequests typed))

/-- Exhaustive same-context request table.  Its domain excludes exactly the
rules with a genuine binder and the three direct-authority rules. -/
def K1pRuleCode.sameContextRequests
    {signature : K1pBindingSignature} {targetScope : Nat}
    (code : K1pRuleCode signature)
    (same : code.hasOnlySameContextPremises = true)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature code.conclusion.context target) :
    K1pSubstitutionRequestList signature code.premises :=
  match code with
  | .typeEmpty _ | .typeUnit _ | .polynomialRecursive _
  | .typeReflexivity _ _ | .termReflexivity _ _ _ =>
      .cons (.at target typed) .nil
  | .polynomialConstant _ _ | .typeW _ _ | .unitIntro _ =>
      .cons (.at target typed) (.cons (.at target typed) .nil)
  | .typeSum _ _ _ | .polynomialSum _ _ _
  | .emptyElim _ _ _ | .typeSymmetry _ _ _
  | .termSymmetry _ _ _ _
  | .sigmaFirst _ _ _ _ | .sigmaSecond _ _ _ _
  | .sigmaPairCongruence _ _ _ _ _ _
  | .sumLeftCongruence _ _ _ _ _ | .sumRightCongruence _ _ _ _ _ =>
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
    {signature : K1pBindingSignature} {scope targetScope arity : Nat}
    {context : K1pContext signature scope}
    (target : K1pContext signature targetScope)
    (arguments : K1pRelationArguments signature scope arity)
    (typed : K1pTypedSubstitution signature context target) :
    (arguments.substitutionRequests typed).targets =
      (arguments.substitute typed.map).formationPremises target :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail =>
      congrArg
        (fun remaining =>
          K1pJudgment.wellFormedType target
              (domain.substitute typed.map) ::
            K1pJudgment.hasType target (term.substitute typed.map)
              (domain.substitute typed.map) :: remaining)
        (relationSubstitutionRequestsTargets target tail typed)

private theorem sameContextRequestsTargetsExactGeneral
    {signature : K1pBindingSignature} {targetScope : Nat}
    (code : K1pRuleCode signature)
    (target : K1pContext signature targetScope) :
    (same : code.hasOnlySameContextPremises = true) →
    (typed : K1pTypedSubstitution signature code.conclusion.context target) →
      (code.sameContextRequests same target typed).targets =
        (code.substituteAt target typed.map).premises := by
  cases code
  all_goals intro same typed
  all_goals try exact False.elim (Bool.noConfusion same)
  all_goals have sameExact : same = rfl := Subsingleton.elim _ _
  all_goals cases sameExact
  all_goals
    simp only [K1pRuleCode.conclusion, K1pJudgment.context,
      K1pJudgment.scope] at typed
  all_goals
    dsimp [K1pRuleCode.sameContextRequests,
      K1pRelationArguments.substitutionRequests,
      K1pSubstitutionRequestList.targets, K1pSubstitutionRequest.target,
      K1pRuleCode.premises, K1pRuleCode.formationPrefix,
      K1pRuleCode.specificPremises, K1pRuleCode.substituteAt,
      K1pRuleCode.conclusion, K1pJudgment.context, K1pJudgment.scope,
      K1pJudgment.view, K1pJudgmentAt.substitute,
      K1pJudgmentAt.judgment]
  all_goals
    try rw [K1pRawType.substitute_instantiate]
    try rw [K1pRawTerm.substitute_instantiate]
    try rw [K1pRawType.substitute_instantiateTwo]
    try rw [K1pPolynomialCode.action_substitute]
    try rw [K1pRuleSupport.identityResultType_substitute]
    try rw [K1pRuleSupport.wRecursiveFunction_substitute]
    try rw [K1pRuleSupport.polynomialProductMapResult_substitute]
  case typeRelation context symbol arguments =>
    exact congrArg
      (fun remaining => K1pJudgment.wellFormedContext target :: remaining)
      (relationSubstitutionRequestsTargets target arguments typed)
  all_goals
    repeat' first
      | rw [K1pRawType.substitute]
      | rw [K1pRawTerm.substitute]
      | rw [K1pPolynomialCode.substitute]
      | rw [K1pRelationArguments.substitute]
      | rw [K1pRawType.substitute_weaken_naturality]
      | rw [K1pRawTerm.substitute_weaken_naturality]
      | rw [K1pPolynomialCode.substitute_weaken_naturality]
      | rw [K1pRuleSupport.identityReflexiveType_substitute]
      | rw [K1pRuleSupport.identityResultType_substitute]
      | rw [K1pPolynomialCode.action_substitute]
      | rw [K1pRuleSupport.wRecursiveFunction_substitute]
      | rw [K1pRuleSupport.polynomialProductMapResult_substitute]
  all_goals rfl

/-- For every rule classified as same-context, the exhaustive request table
calculates exactly the premise list of the structurally substituted rule. -/
theorem K1pRuleCode.sameContextRequests_targetsExact
    {signature : K1pBindingSignature} {targetScope : Nat}
    (code : K1pRuleCode signature)
    (same : code.hasOnlySameContextPremises = true)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature code.conclusion.context target) :
    (code.sameContextRequests same target typed).targets =
      (code.substituteAt target typed.map).premises :=
  sameContextRequestsTargetsExactGeneral code target same typed

/-- Recover the hereditary context authority from the exact rule application.
Every non-context rule stores it in its first formation premise; context
extension additionally records the last declaration formation and its own
recursive substitution capability. -/
def contextSubstitutionAuthorityOfRule
    {signature : K1pBindingSignature}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1pRuleSystem signature).premises rule))
    (closures : K1pSubstitutionClosureList signature
      ((k1pRuleSystem signature).premises rule)) :
    K1pContextSubstitutionAuthority signature
      ((k1pRuleSystem signature).conclusion rule).context :=
  match rule with
  | ⟨code, accepted⟩ =>
      match code with
      | .contextEmpty =>
          let sourceFormation : Derivation signature
              (.wellFormedContext (.empty : K1pContext signature 0)) :=
            .apply
              (⟨K1pRuleCode.contextEmpty, accepted⟩ : Rule signature)
              premises
          .empty sourceFormation (fun index => Fin.elim0 index)
      | .contextExtend context type =>
          let sourceFormation : Derivation signature
              (.wellFormedContext (context.append type)) :=
            .apply
              (⟨K1pRuleCode.contextExtend context type, accepted⟩ :
                Rule signature)
              premises
          let initial :=
            (firstK1pSubstitutionClosure closures).contextAuthority
          let typeFormation := secondK1pDerivation premises
          let weakenedTypeFormation := weakenDerivationAt
            (judgment := .wellFormedType context type)
            (K1pContextSuffix.nil (signature := signature) (base := context))
            type typeFormation typeFormation
          let variableTyping : (index : Fin (_ + 1)) →
              Derivation signature
                (.hasType (context.append type) (.variable index)
                  ((context.append type).lookup index)) := fun index =>
            match index with
            | ⟨0, _⟩ =>
                .apply
                  (K1pChecking.acceptedRule signature
                    (.variable (context.append type)
                      ⟨0, Nat.zero_lt_succ _⟩))
                  (.cons sourceFormation
                    (.cons weakenedTypeFormation .nil))
            | ⟨position + 1, bound⟩ =>
                let oldIndex : Fin _ :=
                  ⟨position, Nat.lt_of_succ_lt_succ bound⟩
                weakenDerivationAt
                  (judgment := .hasType context (.variable oldIndex)
                    (context.lookup oldIndex))
                  (K1pContextSuffix.nil
                    (signature := signature) (base := context))
                  type typeFormation (initial.variableTyping oldIndex)
          .extend sourceFormation initial typeFormation
            (secondK1pSubstitutionClosure closures).capability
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
      | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
          (firstK1pSubstitutionClosure closures).contextAuthority

/- The hereditary fold is the executable authority used by canonical
substitution.  It follows the received derivation tree once and never invokes
the checker. -/
mutual
  def substituteDerivationClosureListWithPlan
      {signature : K1pBindingSignature}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1pRuleSystem signature).premises rule)) →
        K1pSubstitutionClosureList signature
          ((k1pRuleSystem signature).premises rule) →
        K1pSubstitutionCapability signature
          ((k1pRuleSystem signature).conclusion rule)) :
      {judgments : List (K1pJudgment signature)} →
        DerivationList signature judgments →
          K1pSubstitutionClosureList signature judgments
    | [], .nil => .nil
    | _ :: _, .cons head tail =>
        .cons
          (substituteDerivationClosureWithPlan plan head)
          (substituteDerivationClosureListWithPlan plan tail)

  def substituteDerivationClosureWithPlan
      {signature : K1pBindingSignature}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1pRuleSystem signature).premises rule)) →
        K1pSubstitutionClosureList signature
          ((k1pRuleSystem signature).premises rule) →
        K1pSubstitutionCapability signature
          ((k1pRuleSystem signature).conclusion rule)) :
      {judgment : K1pJudgment signature} →
        Derivation signature judgment →
          K1pSubstitutionClosure signature judgment
    | _, .apply rule premises =>
        let closures := substituteDerivationClosureListWithPlan plan premises
        { capability := plan rule premises closures
          contextAuthority :=
            contextSubstitutionAuthorityOfRule rule premises closures }
end

/- The mutual fold retains a substitution capability for every received
derivation.  A rule branch may therefore invoke an immediate premise under a
freshly lifted typed receipt, rather than rebuilding that premise or running
the checker again. -/
mutual
  def substituteDerivationListCapabilitiesWithPlan
      {signature : K1pBindingSignature}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1pRuleSystem signature).premises rule)) →
        K1pSubstitutionCapabilityList signature
          ((k1pRuleSystem signature).premises rule) →
        K1pSubstitutionCapability signature
          ((k1pRuleSystem signature).conclusion rule)) :
      {judgments : List (K1pJudgment signature)} →
        DerivationList signature judgments →
          K1pSubstitutionCapabilityList signature judgments
    | [], .nil => .nil
    | _ :: _, .cons head tail =>
        .cons
          (substituteDerivationCapabilityWithPlan plan head)
          (substituteDerivationListCapabilitiesWithPlan plan tail)

  def substituteDerivationCapabilityWithPlan
      {signature : K1pBindingSignature}
      (plan : (rule : Rule signature) →
        (premises : DerivationList signature
          ((k1pRuleSystem signature).premises rule)) →
        K1pSubstitutionCapabilityList signature
          ((k1pRuleSystem signature).premises rule) →
        K1pSubstitutionCapability signature
          ((k1pRuleSystem signature).conclusion rule)) :
      {judgment : K1pJudgment signature} →
        Derivation signature judgment →
          K1pSubstitutionCapability signature judgment
    | _, .apply rule premises =>
        plan rule premises
          (substituteDerivationListCapabilitiesWithPlan plan premises)
end

/-- Reapply a structurally substituted accepted rule to the target derivations
calculated by an exact request list. -/
def rebuildSubstitutedRule
    {signature : K1pBindingSignature} {targetScope : Nat}
    (code : K1pRuleCode signature)
    (structural : code.structurallySubstitutable = true)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature code.conclusion.context target)
    (capabilities : K1pSubstitutionCapabilityList signature code.premises)
    (requests : K1pSubstitutionRequestList signature code.premises)
    (premisesExact : requests.targets =
      (code.substituteAt target typed.map).premises) :
    Derivation signature
      ((code.conclusion.view.substitute target typed.map).judgment) :=
  let targetPremises := capabilities.apply requests
  let alignedPremises :=
    CheckedRuleSystem.DerivationList.transport
      (system := k1pRuleSystem signature) premisesExact targetPremises
  let applied : Derivation signature
      ((code.substituteAt target typed.map).conclusion) :=
    .apply
      (K1pChecking.acceptedRule signature
        (code.substituteAt target typed.map))
      alignedPremises
  transportK1pDerivation
    (code.substituteAt_conclusion structural target typed.map).symm applied

private theorem K1pRuleCode.sameContext_structural
    {signature : K1pBindingSignature}
    (code : K1pRuleCode signature) :
    code.hasOnlySameContextPremises = true →
      code.structurallySubstitutable = true := by
  cases code
  all_goals intro same
  all_goals try exact False.elim (Bool.noConfusion same)
  all_goals rfl

/-- Substitute a same-context rule application through its complete ordered
premise capabilities. -/
def substituteSameContextRule
    {signature : K1pBindingSignature} {targetScope : Nat}
    (code : K1pRuleCode signature)
    (same : code.hasOnlySameContextPremises = true)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature code.conclusion.context target)
    (capabilities : K1pSubstitutionCapabilityList signature code.premises) :
    Derivation signature
      ((code.conclusion.view.substitute target typed.map).judgment) :=
  rebuildSubstitutedRule code (code.sameContext_structural same) target typed
    capabilities (code.sameContextRequests same target typed)
    (code.sameContextRequests_targetsExact same target typed)

/-- Lift a typed substitution from the exact authorities produced by
generalized weakening.  The old images are not weakened syntactically alone:
their typing derivations are explicit inputs. -/
def K1pTypedSubstitution.liftFromWeakening
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedSubstitution signature sourceContext targetContext)
    (sourceType : K1pRawType signature sourceScope)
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
            (K1pRenaming.weaken targetScope))))
    (weakenedOldTyping : (index : Fin sourceScope) →
      Derivation signature
        (.hasType
          (targetContext.append (sourceType.substitute typed.map))
          ((typed.map index).rename (K1pRenaming.weaken targetScope))
          (((sourceContext.lookup index).substitute typed.map).rename
            (K1pRenaming.weaken targetScope)))) :
    K1pTypedSubstitution signature
      (sourceContext.append sourceType)
      (targetContext.append (sourceType.substitute typed.map)) :=
  let sourceExtended :=
    extendK1pContextFormation typed.sourceFormation sourceTypeFormation
  let targetExtended :=
    extendK1pContextFormation typed.targetFormation targetTypeFormation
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
              (K1pChecking.acceptedRule signature
                (.variable
                  (targetContext.append (sourceType.substitute typed.map))
                  head))
              (.cons targetExtended
                (.cons weakenedTargetTypeFormation .nil))
          transportK1pDerivation
            (congrArg
              (fun expected =>
                K1pJudgment.hasType
                  (targetContext.append (sourceType.substitute typed.map))
                  (.variable head) expected)
              (sourceType.substitute_weaken_naturality typed.map).symm)
            headTyping
      | ⟨position + 1, bound⟩ =>
          let oldIndex : Fin sourceScope :=
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          transportK1pDerivation
            (congrArg
              (fun expected =>
                K1pJudgment.hasType
                  (targetContext.append (sourceType.substitute typed.map))
                  ((typed.map oldIndex).rename
                    (K1pRenaming.weaken targetScope)) expected)
              ((sourceContext.lookup oldIndex).substitute_weaken_naturality
                typed.map).symm)
            (weakenedOldTyping oldIndex) }

/-- Canonical lift of a typed substitution.  Both weakening authorities are
produced by the generalized weakening theorem from the target type formation
that was itself obtained by recursive substitution. -/
def K1pTypedSubstitution.lift
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedSubstitution signature sourceContext targetContext)
    (sourceType : K1pRawType signature sourceScope)
    (sourceTypeFormation :
      Derivation signature (.wellFormedType sourceContext sourceType))
    (targetTypeFormation :
      Derivation signature
        (.wellFormedType targetContext (sourceType.substitute typed.map))) :
    K1pTypedSubstitution signature
      (sourceContext.append sourceType)
      (targetContext.append (sourceType.substitute typed.map)) :=
  typed.liftFromWeakening sourceType sourceTypeFormation targetTypeFormation
    (weakenDerivationAt
      (judgment := .wellFormedType targetContext
        (sourceType.substitute typed.map))
      (K1pContextSuffix.nil (signature := signature) (base := targetContext))
      (sourceType.substitute typed.map) targetTypeFormation
      targetTypeFormation)
    (fun index =>
      weakenDerivationAt
        (judgment := .hasType targetContext (typed.map index)
          ((sourceContext.lookup index).substitute typed.map))
        (K1pContextSuffix.nil (signature := signature) (base := targetContext))
        (sourceType.substitute typed.map) targetTypeFormation
        (typed.variableTyping index))

/-- Context formation is transported by the exact target formation retained
in the substitution receipt. -/
def K1pTypedSubstitution.substituteContextFormation
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedSubstitution signature sourceContext targetContext)
    (_received : Derivation signature (.wellFormedContext sourceContext)) :
    Derivation signature (.wellFormedContext targetContext) :=
  typed.targetFormation

/-- The variable case consumes the pointwise substitution typing authority. -/
def K1pTypedSubstitution.substituteVariable
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedSubstitution signature sourceContext targetContext)
    (index : Fin sourceScope)
    (_received : Derivation signature
      (.hasType sourceContext (.variable index)
        (sourceContext.lookup index))) :
    Derivation signature
      (.hasType targetContext (typed.map index)
        ((sourceContext.lookup index).substitute typed.map)) :=
  typed.variableTyping index

/-- Build one lifted receipt directly from an extended-context authority. -/
private structure K1pContextSubstitutionExtensionData
    (signature : K1pBindingSignature) {scope : Nat}
    (context : K1pContext signature scope)
    (type : K1pRawType signature scope) : Type where
  formation : Derivation signature
    (.wellFormedContext (context.append type))
  initial : K1pContextSubstitutionAuthority signature context
  typeFormation : Derivation signature (.wellFormedType context type)
  typeCapability : K1pSubstitutionCapability signature
    (.wellFormedType context type)

private def K1pContextSubstitutionAuthority.extensionData
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    (authority : K1pContextSubstitutionAuthority signature context) :
    match context with
    | .empty => PUnit
    | .extend initial type =>
        K1pContextSubstitutionExtensionData signature initial type :=
  match authority with
  | .empty _formation _variableTyping => PUnit.unit
  | .extend formation initial typeFormation typeCapability _variableTyping =>
      { formation
        initial
        typeFormation
        typeCapability }

def K1pContextSubstitutionAuthority.liftUnderLast
    {signature : K1pBindingSignature} {baseScope targetScope : Nat}
    {base : K1pContext signature baseScope}
    {type : K1pRawType signature baseScope}
    (authority : K1pContextSubstitutionAuthority signature
      (base.append type))
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature base target) :
    K1pTypedSubstitution signature (base.append type)
      (target.append (type.substitute typed.map)) :=
  let data := authority.extensionData
  typed.lift type data.typeFormation
    (data.typeCapability (.at target typed))

/-- Build the lifted receipt required by a premise under one binder from the
hereditary formation authority retained by that very premise. -/
def K1pSubstitutionClosure.liftUnderLast
    {signature : K1pBindingSignature} {baseScope targetScope : Nat}
    {base : K1pContext signature baseScope}
    {type : K1pRawType signature baseScope}
    {view : K1pJudgmentAt signature (base.append type)}
    (closure : K1pSubstitutionClosure signature view.judgment)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature base target) :
    K1pTypedSubstitution signature (base.append type)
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

theorem K1pSubstitutionClosure.liftUnderLast_map
    {signature : K1pBindingSignature} {baseScope targetScope : Nat}
    {base : K1pContext signature baseScope}
    {type : K1pRawType signature baseScope}
    {view : K1pJudgmentAt signature (base.append type)}
    (closure : K1pSubstitutionClosure signature view.judgment)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature base target) :
    (closure.liftUnderLast target typed).map = typed.map.lift := by
  cases view <;> rfl

/-- Build the two successive lifted receipts required by the identity motive.
The second target formation is obtained by invoking the stored capability
under the first lift, so the proof dependency follows the two produced
context extensions in order. -/
def K1pContextSubstitutionAuthority.liftUnderLastTwo
    {signature : K1pBindingSignature} {baseScope targetScope : Nat}
    {base : K1pContext signature baseScope}
    {first : K1pRawType signature baseScope}
    {second : K1pRawType signature (baseScope + 1)}
    (authority : K1pContextSubstitutionAuthority signature
      ((base.append first).append second))
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature base target) :
    Σ secondTarget : K1pRawType signature (targetScope + 1),
      K1pTypedSubstitution signature ((base.append first).append second)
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
def K1pSubstitutionClosure.liftUnderLastTwo
    {signature : K1pBindingSignature} {baseScope targetScope : Nat}
    {base : K1pContext signature baseScope}
    {first : K1pRawType signature baseScope}
    {second : K1pRawType signature (baseScope + 1)}
    {view : K1pJudgmentAt signature ((base.append first).append second)}
    (closure : K1pSubstitutionClosure signature view.judgment)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature base target) :
    Σ secondTarget : K1pRawType signature (targetScope + 1),
      K1pTypedSubstitution signature ((base.append first).append second)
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

theorem K1pSubstitutionClosure.liftUnderLastTwo_map
    {signature : K1pBindingSignature} {baseScope targetScope : Nat}
    {base : K1pContext signature baseScope}
    {first : K1pRawType signature baseScope}
    {second : K1pRawType signature (baseScope + 1)}
    {view : K1pJudgmentAt signature ((base.append first).append second)}
    (closure : K1pSubstitutionClosure signature view.judgment)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature base target) :
    (closure.liftUnderLastTwo target typed).2.map =
      typed.map.lift.lift := by
  cases view <;> rfl

theorem K1pSubstitutionClosure.liftUnderLastTwo_secondTarget
    {signature : K1pBindingSignature} {baseScope targetScope : Nat}
    {base : K1pContext signature baseScope}
    {first : K1pRawType signature baseScope}
    {second : K1pRawType signature (baseScope + 1)}
    {view : K1pJudgmentAt signature ((base.append first).append second)}
    (closure : K1pSubstitutionClosure signature view.judgment)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature base target) :
    (closure.liftUnderLastTwo target typed).1 =
      second.substitute typed.map.lift := by
  cases view <;> rfl

/-- Specialize the double lift to the exact identity-motive context. -/
def K1pSubstitutionClosure.liftUnderIdentityMotive
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {source : K1pContext signature sourceScope}
    {domain : K1pRawType signature sourceScope}
    {left : K1pRawTerm signature sourceScope}
    {motive : K1pRawType signature (sourceScope + 2)}
    (closure : K1pSubstitutionClosure signature
      (.wellFormedType
        (K1pRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature source target) :
    Σ secondTarget : K1pRawType signature (targetScope + 1),
      K1pTypedSubstitution signature
        (K1pRuleSupport.identityMotiveContext source domain left)
        ((target.append (domain.substitute typed.map)).append secondTarget) := by
  unfold K1pRuleSupport.identityMotiveContext at closure ⊢
  exact closure.liftUnderLastTwo (view := .typeFormation motive) target typed

theorem K1pSubstitutionClosure.liftUnderIdentityMotive_map
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {source : K1pContext signature sourceScope}
    {domain : K1pRawType signature sourceScope}
    {left : K1pRawTerm signature sourceScope}
    {motive : K1pRawType signature (sourceScope + 2)}
    (closure : K1pSubstitutionClosure signature
      (.wellFormedType
        (K1pRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature source target) :
    (closure.liftUnderIdentityMotive target typed).2.map =
      typed.map.lift.lift := by
  unfold K1pSubstitutionClosure.liftUnderIdentityMotive
  exact K1pSubstitutionClosure.liftUnderLastTwo_map _ target typed

theorem K1pSubstitutionClosure.liftUnderIdentityMotive_secondTarget
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {source : K1pContext signature sourceScope}
    {domain : K1pRawType signature sourceScope}
    {left : K1pRawTerm signature sourceScope}
    {motive : K1pRawType signature (sourceScope + 2)}
    (closure : K1pSubstitutionClosure signature
      (.wellFormedType
        (K1pRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature source target) :
    (closure.liftUnderIdentityMotive target typed).1 =
      ((K1pRawType.identity
        (domain.rename (K1pRenaming.weaken sourceScope))
        (left.rename (K1pRenaming.weaken sourceScope))
        (.variable ⟨0, Nat.zero_lt_succ _⟩)).substitute typed.map.lift) := by
  unfold K1pSubstitutionClosure.liftUnderIdentityMotive
  exact K1pSubstitutionClosure.liftUnderLastTwo_secondTarget _ target typed

/-- The two successively produced extensions calculate exactly the canonical
identity-motive context in the target.  This is the public context equality
consumed by identity elimination and its computation rule. -/
theorem K1pSubstitutionClosure.liftUnderIdentityMotive_targetContext
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {source : K1pContext signature sourceScope}
    {domain : K1pRawType signature sourceScope}
    {left : K1pRawTerm signature sourceScope}
    {motive : K1pRawType signature (sourceScope + 2)}
    (closure : K1pSubstitutionClosure signature
      (.wellFormedType
        (K1pRuleSupport.identityMotiveContext source domain left) motive))
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature source target) :
    (target.append (domain.substitute typed.map)).append
        (closure.liftUnderIdentityMotive target typed).1 =
      K1pRuleSupport.identityMotiveContext target
        (domain.substitute typed.map) (left.substitute typed.map) := by
  rw [closure.liftUnderIdentityMotive_secondTarget target typed]
  exact K1pRuleSupport.identityMotiveContext_substitute
    target domain left typed.map

/-- Complete proof-relevant request table for every structurally
substitutable rule.  Each bound premise builds its lift from that premise's
own hereditary context authority. -/
def K1pRuleCode.substitutionRequests
    {signature : K1pBindingSignature} {targetScope : Nat}
    (code : K1pRuleCode signature)
    (structural : code.structurallySubstitutable = true)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature code.conclusion.context target)
    (closures : K1pSubstitutionClosureList signature code.premises) :
    K1pSubstitutionRequestList signature code.premises :=
  if same : code.hasOnlySameContextPremises = true then
    code.sameContextRequests same target typed
  else
    match code with
    | .typePi context domain codomain =>
        let lifted :=
          (thirdK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .typeFormation codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .typeSigma context domain codomain =>
        let lifted :=
          (thirdK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .typeFormation codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .polynomialProduct context domain body =>
        let lifted :=
          (thirdK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .polynomialFormation body) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .abstraction context domain codomain body =>
        let codomainLift :=
          (fourthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .typeFormation codomain) target typed
        let bodyLift :=
          (fifthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .typing body codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at _ codomainLift)
            (.cons (.at _ bodyLift) .nil))))
    | .sumElim context left right result _scrutinee leftCase rightCase =>
        let leftLift :=
          (fifthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := left)
            (view := .typing leftCase
              (result.rename (K1pRenaming.weaken _))) target typed
        let rightLift :=
          (sixthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := right)
            (view := .typing rightCase
              (result.rename (K1pRenaming.weaken _))) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at _ leftLift) (.cons (.at _ rightLift) .nil)))))
    | .identityElim _context _domain _left _right _proof _motive
        _reflexiveCase =>
        let motiveLift :=
          (seventhK1pSubstitutionClosure closures).liftUnderIdentityMotive
            target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at target typed) (.cons (.at target typed)
              (.cons (.at _ motiveLift.2)
                (.cons (.at target typed) .nil)))))))
    | .typeSigmaCongruence context domain left right =>
        let lifted :=
          (thirdK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .typeEquality left right) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .piAbstractionCongruence context domain left right codomain =>
        let lifted :=
          (thirdK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .termEquality left right codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) .nil))
    | .typePiCongruence context domain left right =>
        let lifted :=
          (fourthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .typeEquality left right) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at _ lifted) .nil)))
    | .betaPi context domain codomain body _argument =>
        let lifted :=
          (thirdK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := domain)
            (view := .typing body codomain) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at _ lifted) (.cons (.at target typed) .nil)))
    | .betaSumLeft context left right result leftCase rightCase _value =>
        let leftLift :=
          (fifthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := left)
            (view := .typing leftCase
              (result.rename (K1pRenaming.weaken _))) target typed
        let rightLift :=
          (sixthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := right)
            (view := .typing rightCase
              (result.rename (K1pRenaming.weaken _))) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at _ leftLift) (.cons (.at _ rightLift) .nil)))))
    | .betaSumRight context left right result leftCase rightCase _value =>
        let leftLift :=
          (fifthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := left)
            (view := .typing leftCase
              (result.rename (K1pRenaming.weaken _))) target typed
        let rightLift :=
          (sixthK1pSubstitutionClosure closures).liftUnderLast
            (base := context) (type := right)
            (view := .typing rightCase
              (result.rename (K1pRenaming.weaken _))) target typed
        .cons (.at target typed) (.cons (.at target typed)
          (.cons (.at target typed) (.cons (.at target typed)
            (.cons (.at _ leftLift) (.cons (.at _ rightLift) .nil)))))
    | .betaIdentity _context _domain _value _motive _reflexiveCase =>
        let motiveLift :=
          (fifthK1pSubstitutionClosure closures).liftUnderIdentityMotive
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
    | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
        nomatch same rfl

/-- The complete request table computes exactly the premise list of the
structurally substituted rule, including all one- and two-binder contexts. -/
theorem K1pRuleCode.substitutionRequests_targetsExact
    {signature : K1pBindingSignature} {targetScope : Nat}
    (code : K1pRuleCode signature)
    (structural : code.structurallySubstitutable = true)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature code.conclusion.context target)
    (closures : K1pSubstitutionClosureList signature code.premises) :
    (code.substitutionRequests structural target typed closures).targets =
      (code.substituteAt target typed.map).premises := by
  by_cases same : code.hasOnlySameContextPremises = true
  · rw [K1pRuleCode.substitutionRequests, dif_pos same]
    exact code.sameContextRequests_targetsExact same target typed
  · rw [K1pRuleCode.substitutionRequests, dif_neg same]
    cases code
    all_goals try exact False.elim (Bool.noConfusion structural)
    all_goals try exact False.elim (same rfl)
    all_goals
      dsimp [K1pRuleCode.conclusion, K1pJudgment.context,
        K1pJudgment.scope] at typed
    all_goals
      dsimp [K1pRuleCode.premises, K1pRuleCode.formationPrefix,
        K1pRuleCode.specificPremises] at closures
    all_goals
      dsimp [K1pSubstitutionRequestList.targets,
        K1pSubstitutionRequest.target, K1pRuleCode.premises,
        K1pRuleCode.formationPrefix, K1pRuleCode.specificPremises,
        K1pRuleCode.substituteAt, K1pRuleCode.conclusion,
        K1pJudgment.context, K1pJudgment.scope, K1pJudgment.view,
        K1pJudgmentAt.substitute, K1pJudgmentAt.judgment]
    all_goals
      repeat' first
        | rw [K1pSubstitutionClosure.liftUnderLast_map]
        | rw [K1pSubstitutionClosure.liftUnderIdentityMotive_map]
        | rw [K1pSubstitutionClosure.liftUnderIdentityMotive_targetContext]
        | rw [K1pRawTerm.substitute]
        | rw [K1pRawType.substitute]
        | rw [K1pPolynomialCode.substitute]
        | rw [K1pRawType.substitute_weaken_naturality]
        | rw [K1pRawTerm.substitute_weaken_naturality]
        | rw [K1pPolynomialCode.substitute_weaken_naturality]
        | rw [K1pRawType.substitute_instantiate]
        | rw [K1pRawTerm.substitute_instantiate]
        | rw [K1pRawType.substitute_instantiateTwo]
        | rw [K1pPolynomialCode.action_substitute]
        | rw [K1pRuleSupport.identityMotiveContext_substitute]
        | rw [K1pRuleSupport.identityReflexiveType_substitute]
        | rw [K1pRuleSupport.identityResultType_substitute]
        | rw [K1pRuleSupport.wRecursiveFunction_substitute]
        | rw [K1pRuleSupport.polynomialProductMapResult_substitute]
    all_goals rfl

/-- The `Pi` formation branch demonstrates the canonical one-binder pattern:
the stored domain formation is substituted first and the resulting authority
is consumed by the lifted receipt for the codomain premise. -/
def substituteTypePiRule
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    (source : K1pContext signature sourceScope)
    (domain : K1pRawType signature sourceScope)
    (codomain : K1pRawType signature (sourceScope + 1))
    (premises : DerivationList signature
      (K1pRuleCode.typePi source domain codomain).premises)
    (capabilities : K1pSubstitutionCapabilityList signature
      (K1pRuleCode.typePi source domain codomain).premises)
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature source target) :
    Derivation signature
      (((K1pRuleCode.typePi source domain codomain).conclusion.view.substitute
        target typed.map).judgment) :=
  let targetDomainFormation :=
    secondK1pSubstitutionCapability capabilities (.at target typed)
  let lifted := typed.lift domain (secondK1pDerivation premises)
    targetDomainFormation
  let requests : K1pSubstitutionRequestList signature
      (K1pRuleCode.typePi source domain codomain).premises :=
    .cons (.at target typed) (.cons (.at target typed)
      (.cons (.at (target.append (domain.substitute typed.map)) lifted) .nil))
  rebuildSubstitutedRule (.typePi source domain codomain) rfl target typed
    capabilities requests (by
      have liftedMap : lifted.map = typed.map.lift := rfl
      dsimp [requests, K1pSubstitutionRequestList.targets,
        K1pSubstitutionRequest.target, K1pRuleCode.premises,
        K1pRuleCode.formationPrefix, K1pRuleCode.specificPremises,
        K1pRuleCode.substituteAt, K1pRuleCode.conclusion,
        K1pJudgment.context, K1pJudgment.scope, K1pJudgment.view,
        K1pJudgmentAt.substitute, K1pJudgmentAt.judgment]
      rw [liftedMap])

private inductive DirectSubstitutionCode
    {signature : K1pBindingSignature} :
    K1pRuleCode signature → Type
  | contextEmpty : DirectSubstitutionCode .contextEmpty
  | contextExtend {scope : Nat}
      (context : K1pContext signature scope)
      (type : K1pRawType signature scope) :
      DirectSubstitutionCode (.contextExtend context type)
  | variable {scope : Nat}
      (context : K1pContext signature scope) (index : Fin scope) :
      DirectSubstitutionCode (.variable context index)

private def directSubstitutionCodeOfNotStructural
    {signature : K1pBindingSignature}
    (code : K1pRuleCode signature) :
    (¬code.structurallySubstitutable = true) →
      DirectSubstitutionCode code := by
  cases code
  all_goals intro notStructural
  case contextEmpty => exact .contextEmpty
  case contextExtend context type => exact .contextExtend context type
  case «variable» context index => exact .variable context index
  all_goals exact False.elim (notStructural rfl)

private def directSubstitutionCapability
    {signature : K1pBindingSignature}
    (code : K1pRuleCode signature)
    (direct : DirectSubstitutionCode code)
    (accepted : (k1pRuleSystem signature).ruleWellFormed code = true)
    (premises : DerivationList signature
      ((k1pRuleSystem signature).premises ⟨code, accepted⟩)) :
    K1pSubstitutionCapability signature
      ((k1pRuleSystem signature).conclusion ⟨code, accepted⟩) :=
  match direct with
  | .contextEmpty => fun request =>
      match request with
      | .at _target typed =>
          let received : Derivation signature
              (.wellFormedContext (.empty : K1pContext signature 0)) :=
            CheckedRuleSystem.Derivation.apply
              (system := k1pRuleSystem signature)
              ⟨K1pRuleCode.contextEmpty, accepted⟩ premises
          typed.substituteContextFormation received
  | .contextExtend context type => fun request =>
      match request with
      | .at _target typed =>
          let received : Derivation signature
              (.wellFormedContext (context.append type)) :=
            CheckedRuleSystem.Derivation.apply
              (system := k1pRuleSystem signature)
              ⟨K1pRuleCode.contextExtend context type, accepted⟩ premises
          typed.substituteContextFormation received
  | .variable context index => fun request =>
      match request with
      | .at _target typed =>
          let received : Derivation signature
              (.hasType context (.variable index) (context.lookup index)) :=
            CheckedRuleSystem.Derivation.apply
              (system := k1pRuleSystem signature)
              ⟨K1pRuleCode.variable context index, accepted⟩ premises
          typed.substituteVariable index received

/-- Canonical action of one received rule application on an arbitrary typed
substitution request.  Context formation and variables consume their stored
authorities directly.  Every other constructor is rebuilt from the recursive
capabilities of its exact premise list and the exhaustive structural request
table above. -/
def canonicalSubstitutionPlan
    {signature : K1pBindingSignature}
    (rule : Rule signature)
    (premises : DerivationList signature
      ((k1pRuleSystem signature).premises rule))
    (closures : K1pSubstitutionClosureList signature
      ((k1pRuleSystem signature).premises rule)) :
    K1pSubstitutionCapability signature
      ((k1pRuleSystem signature).conclusion rule) :=
  fun request =>
    match request with
    | .at target typed =>
        match rule with
        | ⟨code, accepted⟩ =>
            if structural : code.structurallySubstitutable = true then
              rebuildSubstitutedRule code structural target typed
                closures.capabilities
                (code.substitutionRequests structural target typed closures)
                (code.substitutionRequests_targetsExact structural target
                  typed closures)
            else
              directSubstitutionCapability code
                (directSubstitutionCodeOfNotStructural code structural)
                accepted premises (.at target typed)

/-- Substitution admissibility for all six judgment forms and every accepted
`K1p` rule.  The recursive fold retains the hereditary context authority of
each received premise; the final request therefore consumes the exact typed
substitution rather than reconstructing a checker result. -/
def substituteDerivationAt
    {signature : K1pBindingSignature} {targetScope : Nat}
    {judgment : K1pJudgment signature}
    (target : K1pContext signature targetScope)
    (typed : K1pTypedSubstitution signature judgment.context target)
    (received : Derivation signature judgment) :
    Derivation signature
      ((judgment.view.substitute target typed.map).judgment) :=
  let closure :=
    substituteDerivationClosureWithPlan canonicalSubstitutionPlan received
  closure.capability (.at target typed)


end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionRequest
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionRequest.target
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionRequestList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionRequestList.targets
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionCapability
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionCapabilityList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionCapabilityList.apply
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextSubstitutionAuthority
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextSubstitutionAuthority.variableTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosureList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosureList.capabilities
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.hasOnlySameContextPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.substitutionRequests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.sameContextRequests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.sameContextRequests_targetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.contextSubstitutionAuthorityOfRule
#print axioms ConstitutiveSearch.TheoryReconstruction.substituteDerivationClosureListWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.substituteDerivationClosureWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.substituteDerivationListCapabilitiesWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.substituteDerivationCapabilityWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.rebuildSubstitutedRule
#print axioms ConstitutiveSearch.TheoryReconstruction.substituteSameContextRule
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedSubstitution.liftFromWeakening
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedSubstitution.lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedSubstitution.substituteContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedSubstitution.substituteVariable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextSubstitutionAuthority.liftUnderLast
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderLast
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderLast_map
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextSubstitutionAuthority.liftUnderLastTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderLastTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderLastTwo_map
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderLastTwo_secondTarget
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderIdentityMotive
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderIdentityMotive_map
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderIdentityMotive_secondTarget
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSubstitutionClosure.liftUnderIdentityMotive_targetContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.substitutionRequests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.substitutionRequests_targetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.substituteTypePiRule
#print axioms ConstitutiveSearch.TheoryReconstruction.canonicalSubstitutionPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.substituteDerivationAt
/- AXIOM_AUDIT_END -/
