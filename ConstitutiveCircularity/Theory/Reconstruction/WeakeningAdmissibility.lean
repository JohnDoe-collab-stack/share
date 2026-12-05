import ConstitutiveCircularity.Theory.Reconstruction.StructuralNaturality

/-!
# Generalized weakening for reified K1p derivations

The first closed prototype consumes the exact formation authorities calculated
for a context insertion.  The mutual derivation transport is added below this
interface once the critical indexed cases have been validated.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

private instance (priority := 2000) explicitFinZero {scope : Nat} :
    OfNat (Fin (scope + 1)) 0 where
  ofNat := ⟨0, Nat.zero_lt_succ scope⟩

/-- Composition of exact context suffixes. -/
def K1pContextSuffix.trans
    {signature : K1pBindingSignature}
    {firstScope secondScope thirdScope : Nat}
    {first : K1pContext signature firstScope}
    {second : K1pContext signature secondScope}
    {third : K1pContext signature thirdScope}
    (left : K1pContextSuffix signature first second)
    (right : K1pContextSuffix signature second third) :
    K1pContextSuffix signature first third :=
  match right with
  | .nil => left
  | .append initial type => .append (left.trans initial) type

/-- One exact suffix for the context intrinsically carried by every judgment
of an ordered premise list. -/
inductive K1pContextSuffixList
    (signature : K1pBindingSignature) {baseScope : Nat}
    (base : K1pContext signature baseScope) :
    List (K1pJudgment signature) → Type
  | nil : K1pContextSuffixList signature base []
  | cons {head : K1pJudgment signature}
      {tail : List (K1pJudgment signature)} :
      K1pContextSuffix signature base head.context →
      K1pContextSuffixList signature base tail →
      K1pContextSuffixList signature base (head :: tail)

/-- Suffixes for the formation premises of relation arguments. -/
def K1pRelationArguments.formationSuffixes
    {signature : K1pBindingSignature} {scope arity : Nat}
    (context : K1pContext signature scope) :
    (arguments : K1pRelationArguments signature scope arity) →
      K1pContextSuffixList signature context
        (arguments.formationPremises context)
  | .nil => .nil
  | .cons _ _ tail =>
      .cons .nil (.cons .nil (tail.formationSuffixes context))

/-- Exact premise-context shape of a rule.  Context formation is separated
because insertion at the end uses the received source formation directly. -/
inductive K1pRuleWeakeningShape
    {signature : K1pBindingSignature} :
    (code : K1pRuleCode signature) → Type
  | contextEmpty : K1pRuleWeakeningShape (.contextEmpty)
  | contextExtend {scope : Nat}
      (context : K1pContext signature scope)
      (type : K1pRawType signature scope) :
      K1pRuleWeakeningShape (.contextExtend context type)
  | ordinary (code : K1pRuleCode signature)
      (suffixes : K1pContextSuffixList signature code.conclusion.context
        code.premises) :
      K1pRuleWeakeningShape code

/-- Closed enumeration of the context shape of all 60 premise lists. -/
def K1pRuleCode.weakeningShape
    {signature : K1pBindingSignature}
    (code : K1pRuleCode signature) : K1pRuleWeakeningShape code :=
  match code with
  | .contextEmpty => .contextEmpty
  | .contextExtend context type => .contextExtend context type
  | .typeEmpty _ | .typeUnit _ =>
      .ordinary _ (.cons .nil .nil)
  | .typePi _ domain _ | .typeSigma _ domain _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons (.append .nil domain) .nil)))
  | .typeSum _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .typeIdentity _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .typeRelation context _ arguments =>
      .ordinary _ (.cons .nil (arguments.formationSuffixes context))
  | .polynomialConstant _ _ =>
      .ordinary _ (.cons .nil (.cons .nil .nil))
  | .polynomialRecursive _ =>
      .ordinary _ (.cons .nil .nil)
  | .polynomialSum _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .polynomialProduct _ domain _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons (.append .nil domain) .nil)))
  | .typeW _ _ =>
      .ordinary _ (.cons .nil (.cons .nil .nil))
  | .variable _ _ =>
      .ordinary _ (.cons .nil (.cons .nil .nil))
  | .emptyElim _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .unitIntro _ =>
      .ordinary _ (.cons .nil (.cons .nil .nil))
  | .unitElim _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .abstraction _ domain _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons (.append .nil domain)
          (.cons (.append .nil domain) .nil)))))
  | .application _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .sigmaPair _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .sigmaFirst _ _ _ _ | .sigmaSecond _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .sumLeft _ _ _ _ | .sumRight _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .sumElim _ left right _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil
          (.cons (.append .nil left)
            (.cons (.append .nil right) .nil))))))
  | .refl _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .identityElim context domain left _ _ _ _ =>
      let liftedDomain := domain.rename (K1pRenaming.weaken _)
      let liftedLeft := left.rename (K1pRenaming.weaken _)
      let endpoint := K1pRawTerm.variable
        (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
      let motiveSuffix : K1pContextSuffix signature context
          (K1pRuleSupport.identityMotiveContext context domain left) :=
        .append (.append .nil domain)
          (.identity liftedDomain liftedLeft endpoint)
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil (.cons .nil
          (.cons motiveSuffix
            (.cons .nil .nil))))))))
  | .wSup _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .polynomialMap _ _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))))))
  | .wRec _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil)))))
  | .typeReflexivity _ _ | .termReflexivity _ _ _ =>
      .ordinary _ (.cons .nil .nil)
  | .typeSymmetry _ _ _ | .termSymmetry _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .typeTransitivity _ _ _ _ | .termTransitivity _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .conversion _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .typeSigmaCongruence _ domain _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons (.append .nil domain) .nil)))
  | .typePiCongruence _ domain _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons (.append .nil domain) .nil))))
  | .sigmaPairCongruence _ _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .piAbstractionCongruence _ domain _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons (.append .nil domain) .nil)))
  | .piApplicationCongruence _ _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .sumLeftCongruence _ _ _ _ _
  | .sumRightCongruence _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .nondependentApplicationArgumentCongruence _ _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .betaUnit _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .betaPi _ domain _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons (.append .nil domain) (.cons .nil .nil))))
  | .betaPiTypedEndpoints _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .betaSigmaFirst _ _ _ _ _ | .betaSigmaSecond _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))
  | .betaSumLeft _ left right _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil (.cons .nil
        (.cons (.append .nil left)
          (.cons (.append .nil right) .nil))))))
  | .betaSumRight _ left right _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil (.cons .nil
        (.cons (.append .nil left)
          (.cons (.append .nil right) .nil))))))
  | .betaIdentity context domain value _ _ =>
      let liftedDomain := domain.rename (K1pRenaming.weaken _)
      let liftedValue := value.rename (K1pRenaming.weaken _)
      let endpoint := K1pRawTerm.variable
        (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
      let motiveSuffix : K1pContextSuffix signature context
          (K1pRuleSupport.identityMotiveContext context domain value) :=
        .append (.append .nil domain)
          (.identity liftedDomain liftedValue endpoint)
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil (.cons .nil
        (.cons motiveSuffix (.cons .nil .nil))))))
  | .betaW _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil (.cons .nil .nil))))))
  | .betaPolynomialMapConstant _ _ _ _ _ _
  | .betaPolynomialMapRecursive _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))))))
  | .betaPolynomialMapSumLeft _ _ _ _ _ _ _
  | .betaPolynomialMapSumRight _ _ _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil (.cons .nil
          (.cons .nil (.cons .nil .nil))))))))
  | .betaPolynomialMapProduct _ _ _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))))))

/-- A closed request to insert one formed declaration below the exact suffix
of the context carried by a judgment. -/
inductive K1pWeakeningRequest
    (signature : K1pBindingSignature) : K1pJudgment signature → Type
  | at {baseScope : Nat}
      {base : K1pContext signature baseScope}
      {judgment : K1pJudgment signature}
      (suffix : K1pContextSuffix signature base judgment.context)
      (inserted : K1pRawType signature baseScope)
      (insertedFormation :
        Derivation signature (.wellFormedType base inserted)) :
      K1pWeakeningRequest signature judgment

/-- Exact target judgment calculated by a weakening request. -/
def K1pWeakeningRequest.target
    {signature : K1pBindingSignature} {judgment : K1pJudgment signature} :
    K1pWeakeningRequest signature judgment → K1pJudgment signature
  | .at suffix inserted _ =>
      (judgment.view.rename (suffix.insert inserted).target
        (suffix.insert inserted).map).judgment

/-- Ordered weakening requests aligned with an exact premise list. -/
inductive K1pWeakeningRequestList
    (signature : K1pBindingSignature) :
    List (K1pJudgment signature) → Type
  | nil : K1pWeakeningRequestList signature []
  | cons {head : K1pJudgment signature}
      {tail : List (K1pJudgment signature)} :
      K1pWeakeningRequest signature head →
      K1pWeakeningRequestList signature tail →
      K1pWeakeningRequestList signature (head :: tail)

/-- Target premise list calculated pointwise from ordered requests. -/
def K1pWeakeningRequestList.targets
    {signature : K1pBindingSignature} :
    {judgments : List (K1pJudgment signature)} →
      K1pWeakeningRequestList signature judgments →
        List (K1pJudgment signature)
  | _, requests =>
      match requests with
      | .nil => []
      | .cons head tail => head.target :: tail.targets

/-- Compose one outer insertion request with every rule-local premise
suffix, preserving the exact premise order. -/
def K1pContextSuffixList.requests
    {signature : K1pBindingSignature}
    {outerBaseScope localBaseScope : Nat}
    {outerBase : K1pContext signature outerBaseScope}
    {localBase : K1pContext signature localBaseScope}
    (outer : K1pContextSuffix signature outerBase localBase)
    (inserted : K1pRawType signature outerBaseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType outerBase inserted)) :
    {judgments : List (K1pJudgment signature)} →
      K1pContextSuffixList signature localBase judgments →
        K1pWeakeningRequestList signature judgments
  | _, suffixes =>
      match suffixes with
      | .nil => .nil
      | .cons localSuffix tail =>
          .cons (.at (outer.trans localSuffix) inserted insertedFormation)
            (tail.requests outer inserted insertedFormation)

/-- Exact target-list obligation attached to a closed weakening shape. -/
def K1pRuleWeakeningShape.TargetsExact
    {signature : K1pBindingSignature}
    {code : K1pRuleCode signature}
    (shape : K1pRuleWeakeningShape code)
    {baseScope : Nat}
    {base : K1pContext signature baseScope}
    (outer : K1pContextSuffix signature base code.conclusion.context)
    (inserted : K1pRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) : Prop :=
  match shape with
  | .contextEmpty | .contextExtend _ _ => True
  | .ordinary source suffixes =>
      (suffixes.requests outer inserted insertedFormation).targets =
        (source.renameAt (outer.insert inserted).target
          (outer.insert inserted).map).premises

theorem relationFormationRequestsTargets
    {signature : K1pBindingSignature} {scope arity baseScope : Nat}
    {base : K1pContext signature baseScope}
    (context : K1pContext signature scope)
    (arguments : K1pRelationArguments signature scope arity)
    (outer : K1pContextSuffix signature base context)
    (inserted : K1pRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) :
    ((arguments.formationSuffixes context).requests outer inserted
      insertedFormation).targets =
      (arguments.rename (outer.insert inserted).map).formationPremises
        (outer.insert inserted).target :=
  match arguments with
  | .nil => rfl
  | .cons domain term tail =>
      congrArg
        (fun remaining =>
          K1pJudgment.wellFormedType (outer.insert inserted).target
              (domain.rename (outer.insert inserted).map) ::
            K1pJudgment.hasType (outer.insert inserted).target
              (term.rename (outer.insert inserted).map)
              (domain.rename (outer.insert inserted).map) :: remaining)
        (relationFormationRequestsTargets context tail outer inserted
          insertedFormation)

private theorem weakeningShapeTargetsExactGeneral
    {signature : K1pBindingSignature}
    (code : K1pRuleCode signature)
    {baseScope : Nat}
    {base : K1pContext signature baseScope}
    (inserted : K1pRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) :
    (outer : K1pContextSuffix signature base code.conclusion.context) →
      code.weakeningShape.TargetsExact outer inserted insertedFormation := by
  cases code
  all_goals intro outer
  all_goals
    simp only [K1pRuleCode.weakeningShape,
      K1pRuleWeakeningShape.TargetsExact,
      K1pContextSuffixList.requests, K1pWeakeningRequestList.targets,
      K1pWeakeningRequest.target,
      K1pContextSuffix.trans,
      K1pRuleCode.premises, K1pRuleCode.formationPrefix,
      K1pRuleCode.specificPremises,
      K1pRuleCode.conclusion, K1pRuleCode.renameAt,
      K1pJudgment.context, K1pJudgment.scope,
      K1pJudgment.view, K1pJudgmentAt.rename, K1pJudgmentAt.judgment,
      K1pContextSuffix.insert]
  case typeRelation context symbol arguments =>
    exact congrArg
      (fun remaining =>
        K1pJudgment.wellFormedContext (outer.insert inserted).target ::
          remaining)
      (relationFormationRequestsTargets context arguments outer inserted
        insertedFormation)
  case «variable» context index =>
    exact congrArg
      (fun expected =>
        [K1pJudgment.wellFormedContext (outer.insert inserted).target,
          K1pJudgment.wellFormedType (outer.insert inserted).target expected])
      (K1pContextSuffix.lookup_insert outer inserted index)
  all_goals
    repeat' first
      | rw [K1pRuleSupport.identityMotiveContext_rename]
      | rw [K1pRuleSupport.identityReflexiveType_rename]
      | rw [K1pRawType.rename]
      | rw [K1pRawTerm.rename]
      | rw [K1pPolynomialCode.rename]
      | rw [K1pRelationArguments.rename]
      | rw [K1pRawType.rename_instantiate]
      | rw [K1pRawTerm.rename_instantiate]
      | rw [K1pPolynomialCode.action_rename]
      | rw [K1pContextSuffix.lookup_insert]
      | rw [K1pRawType.rename_weaken_naturality]
      | rw [K1pRawTerm.rename_weaken_naturality]
      | rw [K1pPolynomialCode.rename_weaken_naturality]
      | rw [K1pRuleSupport.identityResultType_rename]
      | rw [K1pRuleSupport.wRecursiveFunction_rename]
      | rw [K1pRuleSupport.polynomialProductMapResult_rename]
      | rw [relationFormationRequestsTargets]
  all_goals rfl

/-- All ordinary rule shapes calculate exactly the premise list of the
renamed target code. -/
theorem K1pRuleCode.weakeningShape_targetsExact
    {signature : K1pBindingSignature}
    (code : K1pRuleCode signature)
    {baseScope : Nat}
    {base : K1pContext signature baseScope}
    (outer : K1pContextSuffix signature base code.conclusion.context)
    (inserted : K1pRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) :
    code.weakeningShape.TargetsExact outer inserted insertedFormation :=
  weakeningShapeTargetsExactGeneral code inserted insertedFormation outer

/-- One rule-level weakening plan.  It retains the request assigned to every
received premise and the exact target rule calculated from the conclusion
request. -/
structure K1pRuleWeakeningPlan
    (signature : K1pBindingSignature)
    (rule : Rule signature)
    (request : K1pWeakeningRequest signature
      ((k1pRuleSystem signature).conclusion rule)) : Type where
  premiseRequests : K1pWeakeningRequestList signature
    ((k1pRuleSystem signature).premises rule)
  targetRule : Rule signature
  premisesExact : premiseRequests.targets =
    (k1pRuleSystem signature).premises targetRule
  conclusionExact : request.target =
    (k1pRuleSystem signature).conclusion targetRule

/-- A rule application is weakened either by recursively rebuilding all of
its premises, or by consuming the complete received derivation directly.
The direct branch is required exactly for end-extension of a formed context:
the old context formation is the authority used to form the new one. -/
inductive K1pRuleWeakeningAction
    (signature : K1pBindingSignature)
    (rule : Rule signature)
    (request : K1pWeakeningRequest signature
      ((k1pRuleSystem signature).conclusion rule)) : Type
  | rebuild : K1pRuleWeakeningPlan signature rule request →
      K1pRuleWeakeningAction signature rule request
  | direct :
      (Derivation signature ((k1pRuleSystem signature).conclusion rule) →
        Derivation signature request.target) →
      K1pRuleWeakeningAction signature rule request

/- The mutual derivation fold determined by a received rule-plan producer.
The fold itself never checks or reconstructs a premise: it invokes the exact
recursive action stored at the matching position of the received list.  The
explicit mutual recursion is important here: unlike the generated mutual
recursor, it also compiles to executable code. -/
mutual
  def weakenDerivationListWithPlan
      {signature : K1pBindingSignature}
      (plan : (rule : Rule signature) →
        (request : K1pWeakeningRequest signature
          ((k1pRuleSystem signature).conclusion rule)) →
          K1pRuleWeakeningAction signature rule request) :
      {judgments : List (K1pJudgment signature)} →
        (derivations : DerivationList signature judgments) →
        (requests : K1pWeakeningRequestList signature judgments) →
          DerivationList signature requests.targets
    | [], .nil, .nil => .nil
    | _ :: _, .cons head tail, .cons headRequest tailRequests =>
        .cons
          (weakenDerivationWithPlan plan head headRequest)
          (weakenDerivationListWithPlan plan tail tailRequests)

  def weakenDerivationWithPlan
      {signature : K1pBindingSignature}
      (plan : (rule : Rule signature) →
        (request : K1pWeakeningRequest signature
          ((k1pRuleSystem signature).conclusion rule)) →
          K1pRuleWeakeningAction signature rule request) :
      {judgment : K1pJudgment signature} →
        (derivation : Derivation signature judgment) →
        (request : K1pWeakeningRequest signature judgment) →
          Derivation signature request.target
    | _, .apply rule premises, request =>
        match plan rule request with
        | .direct build => build (.apply rule premises)
        | .rebuild receivedPlan =>
            let targetPremises := weakenDerivationListWithPlan plan premises
              receivedPlan.premiseRequests
            let alignedPremises :=
              CheckedRuleSystem.DerivationList.transport
                (system := k1pRuleSystem signature)
                receivedPlan.premisesExact targetPremises
            let applied : Derivation signature
                ((k1pRuleSystem signature).conclusion
                  receivedPlan.targetRule) :=
              .apply receivedPlan.targetRule alignedPremises
            transportK1pDerivation receivedPlan.conclusionExact.symm applied
end

private def contextFormationActionAtSuffix
    {signature : K1pBindingSignature}
    {baseScope sourceScope : Nat}
    {base : K1pContext signature baseScope}
    {source : K1pContext signature sourceScope}
    (outer : K1pContextSuffix signature base source)
    (inserted : K1pRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) :
    match source with
    | .empty => K1pRuleWeakeningAction signature
        (K1pChecking.acceptedRule signature .contextEmpty)
        (.at outer inserted insertedFormation)
    | .extend context type => K1pRuleWeakeningAction signature
        (K1pChecking.acceptedRule signature (.contextExtend context type))
        (.at outer inserted insertedFormation) := by
  cases outer with
  | nil =>
      cases base with
      | empty =>
          exact .direct (fun sourceFormation =>
            extendK1pContextFormation sourceFormation insertedFormation)
      | extend context type =>
          exact .direct (fun sourceFormation =>
            extendK1pContextFormation sourceFormation insertedFormation)
  | @append _ _ initial lastType =>
      exact .rebuild
        { premiseRequests :=
            .cons (.at initial inserted insertedFormation)
              (.cons (.at initial inserted insertedFormation) .nil)
          targetRule := K1pChecking.acceptedRule signature
            (.contextExtend (initial.insert inserted).target
              (lastType.rename (initial.insert inserted).map))
          premisesExact := rfl
          conclusionExact := rfl }

/-- End insertion into the empty formed context consumes that exact context
formation together with the received formation of the inserted type. -/
def weakenContextEmptyAction
    {signature : K1pBindingSignature}
    (request : K1pWeakeningRequest signature
      (.wellFormedContext (.empty : K1pContext signature 0))) :
    K1pRuleWeakeningAction signature
      (K1pChecking.acceptedRule signature .contextEmpty) request :=
  match request with
  | .at outer inserted insertedFormation =>
      contextFormationActionAtSuffix outer inserted insertedFormation

/-- Context extension is direct when inserting after the whole context, and
recursive when inserting below the last retained declaration. -/
def weakenContextExtendAction
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (type : K1pRawType signature scope)
    (request : K1pWeakeningRequest signature
      (.wellFormedContext (context.append type))) :
    K1pRuleWeakeningAction signature
      (K1pChecking.acceptedRule signature (.contextExtend context type))
  request :=
  match request with
  | .at outer inserted insertedFormation =>
      contextFormationActionAtSuffix outer inserted insertedFormation

/-- The closed action calculated from the exact accepted rule and insertion
receipt.  All ordinary constructors use the exhaustive 57-rule context-shape
table.  Context formation uses the received derivation itself at end
extension, and otherwise recursively transports its two stored premises. -/
def canonicalWeakeningActionFromShape
    {signature : K1pBindingSignature}
    {code : K1pRuleCode signature}
    (shape : K1pRuleWeakeningShape code)
    (shapeExact : code.weakeningShape = shape)
    (request : K1pWeakeningRequest signature code.conclusion) :
    K1pRuleWeakeningAction signature
      (K1pChecking.acceptedRule signature code) request :=
  match shape, request with
  | .contextEmpty, request =>
      weakenContextEmptyAction request
  | .contextExtend context type, request =>
      weakenContextExtendAction context type request
  | .ordinary source suffixes, .at outer inserted insertedFormation =>
      .rebuild
        { premiseRequests :=
            suffixes.requests outer inserted insertedFormation
          targetRule := K1pChecking.acceptedRule signature
            (source.renameAt (outer.insert inserted).target
              (outer.insert inserted).map)
          premisesExact := by
            have exactTargets := source.weakeningShape_targetsExact
              outer inserted insertedFormation
            rw [shapeExact] at exactTargets
            exact exactTargets
          conclusionExact :=
            source.renameAt_conclusion_insert outer inserted }

/-- Calculate the canonical action from the closed premise-context shape. -/
def canonicalWeakeningActionForCode
    {signature : K1pBindingSignature}
    (code : K1pRuleCode signature)
    (request : K1pWeakeningRequest signature code.conclusion) :
    K1pRuleWeakeningAction signature
      (K1pChecking.acceptedRule signature code) request :=
  canonicalWeakeningActionFromShape code.weakeningShape rfl request

/-- Canonical generalized weakening action for every accepted `K1p` rule. -/
def canonicalWeakeningAction
    {signature : K1pBindingSignature}
    (rule : Rule signature)
    (request : K1pWeakeningRequest signature
      ((k1pRuleSystem signature).conclusion rule)) :
    K1pRuleWeakeningAction signature rule request :=
  match rule with
  | ⟨code, _⟩ => canonicalWeakeningActionForCode code request

/-- Generalized weakening of a complete derivation by one positively formed
declaration inserted below the retained exact context suffix. -/
def weakenDerivationAt
    {signature : K1pBindingSignature}
    {baseScope : Nat}
    {base : K1pContext signature baseScope}
    {judgment : K1pJudgment signature}
    (suffix : K1pContextSuffix signature base judgment.context)
    (inserted : K1pRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted))
    (derivation : Derivation signature judgment) :
    Derivation signature
      ((judgment.view.rename (suffix.insert inserted).target
        (suffix.insert inserted).map).judgment) :=
  weakenDerivationWithPlan canonicalWeakeningAction derivation
    (.at suffix inserted insertedFormation)

/-- Insert one formed declaration at the end of the received base context. -/
def weakenContextFormationAtBase
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {inserted : K1pRawType signature scope}
    (contextFormation :
      Derivation signature (.wellFormedContext context))
    (insertedFormation :
      Derivation signature (.wellFormedType context inserted)) :
    Derivation signature (.wellFormedContext (context.append inserted)) :=
  extendK1pContextFormation contextFormation insertedFormation

/-- The variable case of generalized weakening consumes the already produced
target context and lookup-type formations, then transports only along the
calculated lookup equation of the insertion receipt. -/
def weakenVariableFromAuthorities
    {signature : K1pBindingSignature} {baseScope sourceScope : Nat}
    {base : K1pContext signature baseScope}
    {source : K1pContext signature sourceScope}
    (suffix : K1pContextSuffix signature base source)
    (inserted : K1pRawType signature baseScope)
    (index : Fin sourceScope)
    (targetFormation :
      Derivation signature
        (.wellFormedContext (suffix.insert inserted).target))
    (lookupFormation :
      Derivation signature
        (.wellFormedType (suffix.insert inserted).target
          ((suffix.insert inserted).target.lookup
            ((suffix.insert inserted).map index)))) :
    Derivation signature
      (.hasType (suffix.insert inserted).target
        (.variable ((suffix.insert inserted).map index))
        ((source.lookup index).rename (suffix.insert inserted).map)) :=
  let raw : Derivation signature
      (.hasType (suffix.insert inserted).target
        (.variable ((suffix.insert inserted).map index))
        ((suffix.insert inserted).target.lookup
          ((suffix.insert inserted).map index))) :=
    .apply
      (K1pChecking.acceptedRule signature
        (.variable (suffix.insert inserted).target
          ((suffix.insert inserted).map index)))
      (.cons targetFormation (.cons lookupFormation .nil))
  transportK1pDerivation
    (congrArg
      (fun expected =>
        K1pJudgment.hasType (suffix.insert inserted).target
          (.variable ((suffix.insert inserted).map index)) expected)
      (K1pContextSuffix.lookup_insert suffix inserted index).symm)
    raw

/-- Critical one-binder prototype: rebuild `Π` formation in the inserted
context from the three transported authorities in their exact rule order. -/
def weakenTypePiFromAuthorities
    {signature : K1pBindingSignature} {baseScope sourceScope : Nat}
    {base : K1pContext signature baseScope}
    {source : K1pContext signature sourceScope}
    (suffix : K1pContextSuffix signature base source)
    (inserted : K1pRawType signature baseScope)
    (domain : K1pRawType signature sourceScope)
    (codomain : K1pRawType signature (sourceScope + 1))
    (targetFormation :
      Derivation signature
        (.wellFormedContext (suffix.insert inserted).target))
    (domainFormation :
      Derivation signature
        (.wellFormedType (suffix.insert inserted).target
          (domain.rename (suffix.insert inserted).map)))
    (codomainFormation :
      Derivation signature
        (.wellFormedType
          ((suffix.insert inserted).target.append
            (domain.rename (suffix.insert inserted).map))
          (codomain.rename (suffix.insert inserted).map.lift))) :
    Derivation signature
      (.wellFormedType (suffix.insert inserted).target
        (.pi (domain.rename (suffix.insert inserted).map)
          (codomain.rename (suffix.insert inserted).map.lift))) :=
  .apply
    (K1pChecking.acceptedRule signature
      (.typePi (suffix.insert inserted).target
        (domain.rename (suffix.insert inserted).map)
        (codomain.rename (suffix.insert inserted).map.lift)))
    (.cons targetFormation
      (.cons domainFormation (.cons codomainFormation .nil)))

/-- Critical polynomial-binder prototype. -/
def weakenPolynomialProductFromAuthorities
    {signature : K1pBindingSignature} {baseScope sourceScope : Nat}
    {base : K1pContext signature baseScope}
    {source : K1pContext signature sourceScope}
    (suffix : K1pContextSuffix signature base source)
    (inserted : K1pRawType signature baseScope)
    (domain : K1pRawType signature sourceScope)
    (body : K1pPolynomialCode signature (sourceScope + 1))
    (targetFormation :
      Derivation signature
        (.wellFormedContext (suffix.insert inserted).target))
    (domainFormation :
      Derivation signature
        (.wellFormedType (suffix.insert inserted).target
          (domain.rename (suffix.insert inserted).map)))
    (bodyFormation :
      Derivation signature
        (.wellFormedPolynomial
          ((suffix.insert inserted).target.append
            (domain.rename (suffix.insert inserted).map))
          (body.rename (suffix.insert inserted).map.lift))) :
    Derivation signature
      (.wellFormedPolynomial (suffix.insert inserted).target
        (.product (domain.rename (suffix.insert inserted).map)
          (body.rename (suffix.insert inserted).map.lift))) :=
  .apply
    (K1pChecking.acceptedRule signature
      (.polynomialProduct (suffix.insert inserted).target
        (domain.rename (suffix.insert inserted).map)
        (body.rename (suffix.insert inserted).map.lift)))
    (.cons targetFormation
      (.cons domainFormation (.cons bodyFormation .nil)))

/-- Critical two-binder prototype: rebuild identity elimination only from the
eight transported authorities required by the canonical target rule. -/
def weakenIdentityElimFromAuthorities
    {signature : K1pBindingSignature} {baseScope sourceScope : Nat}
    {base : K1pContext signature baseScope}
    {source : K1pContext signature sourceScope}
    (suffix : K1pContextSuffix signature base source)
    (inserted : K1pRawType signature baseScope)
    (domain : K1pRawType signature sourceScope)
    (left right proof : K1pRawTerm signature sourceScope)
    (motive : K1pRawType signature (sourceScope + 2))
    (reflexiveCase : K1pRawTerm signature sourceScope)
    (targetFormation : Derivation signature
      (.wellFormedContext (suffix.insert inserted).target))
    (resultFormation : Derivation signature
      (.wellFormedType (suffix.insert inserted).target
        (K1pRuleSupport.identityResultType
          (motive.rename (suffix.insert inserted).map.lift.lift)
          (right.rename (suffix.insert inserted).map)
          (proof.rename (suffix.insert inserted).map))))
    (domainFormation : Derivation signature
      (.wellFormedType (suffix.insert inserted).target
        (domain.rename (suffix.insert inserted).map)))
    (leftTyping : Derivation signature
      (.hasType (suffix.insert inserted).target
        (left.rename (suffix.insert inserted).map)
        (domain.rename (suffix.insert inserted).map)))
    (rightTyping : Derivation signature
      (.hasType (suffix.insert inserted).target
        (right.rename (suffix.insert inserted).map)
        (domain.rename (suffix.insert inserted).map)))
    (proofTyping : Derivation signature
      (.hasType (suffix.insert inserted).target
        (proof.rename (suffix.insert inserted).map)
        (.identity (domain.rename (suffix.insert inserted).map)
          (left.rename (suffix.insert inserted).map)
          (right.rename (suffix.insert inserted).map))))
    (motiveFormation : Derivation signature
      (.wellFormedType
        (K1pRuleSupport.identityMotiveContext
          (suffix.insert inserted).target
          (domain.rename (suffix.insert inserted).map)
          (left.rename (suffix.insert inserted).map))
        (motive.rename (suffix.insert inserted).map.lift.lift)))
    (reflexiveTyping : Derivation signature
      (.hasType
        (suffix.insert inserted).target
        (reflexiveCase.rename (suffix.insert inserted).map)
        (K1pRuleSupport.identityReflexiveType
          (motive.rename (suffix.insert inserted).map.lift.lift)
          (left.rename (suffix.insert inserted).map)))) :
    Derivation signature
      (.hasType (suffix.insert inserted).target
        (.identityElim
          (motive.rename (suffix.insert inserted).map.lift.lift)
          (reflexiveCase.rename (suffix.insert inserted).map)
          (left.rename (suffix.insert inserted).map)
          (right.rename (suffix.insert inserted).map)
          (proof.rename (suffix.insert inserted).map))
        (K1pRuleSupport.identityResultType
          (motive.rename (suffix.insert inserted).map.lift.lift)
          (right.rename (suffix.insert inserted).map)
          (proof.rename (suffix.insert inserted).map))) :=
  .apply
    (K1pChecking.acceptedRule signature
      (.identityElim (suffix.insert inserted).target
        (domain.rename (suffix.insert inserted).map)
        (left.rename (suffix.insert inserted).map)
        (right.rename (suffix.insert inserted).map)
        (proof.rename (suffix.insert inserted).map)
        (motive.rename (suffix.insert inserted).map.lift.lift)
        (reflexiveCase.rename (suffix.insert inserted).map)))
    (.cons targetFormation
      (.cons resultFormation
        (.cons domainFormation
          (.cons leftTyping
            (.cons rightTyping
              (.cons proofTyping
                (.cons motiveFormation
                  (.cons reflexiveTyping .nil))))))))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextSuffix.trans
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextSuffixList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRelationArguments.formationSuffixes
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleWeakeningShape
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.weakeningShape
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenContextFormationAtBase
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pWeakeningRequest
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pWeakeningRequest.target
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pWeakeningRequestList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pWeakeningRequestList.targets
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextSuffixList.requests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleWeakeningShape.TargetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.relationFormationRequestsTargets
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleCode.weakeningShape_targetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleWeakeningPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pRuleWeakeningAction
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenDerivationWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenContextEmptyAction
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenContextExtendAction
#print axioms ConstitutiveSearch.TheoryReconstruction.canonicalWeakeningActionFromShape
#print axioms ConstitutiveSearch.TheoryReconstruction.canonicalWeakeningActionForCode
#print axioms ConstitutiveSearch.TheoryReconstruction.canonicalWeakeningAction
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenDerivationAt
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenVariableFromAuthorities
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenTypePiFromAuthorities
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenPolynomialProductFromAuthorities
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenIdentityElimFromAuthorities
/- AXIOM_AUDIT_END -/
