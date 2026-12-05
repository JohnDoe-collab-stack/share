import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.StructuralNaturality

/-!
# Generalized weakening for reified K1Infinity derivations

The first closed prototype consumes the exact formation authorities calculated
for a context insertion.  The mutual derivation transport is added below this
interface once the critical indexed cases have been validated.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

variable {base : ReconstructibleTheory}

open K1InfinityChecking

private instance (priority := 2000) explicitFinZero {scope : Nat} :
    OfNat (Fin (scope + 1)) 0 where
  ofNat := ⟨0, Nat.zero_lt_succ scope⟩

/-- Composition of exact context suffixes. -/
def K1InfinityContextSuffix.trans
    {signature : K1InfinitySignature base}
    {firstScope secondScope thirdScope : Nat}
    {first : K1InfinityContext signature firstScope}
    {second : K1InfinityContext signature secondScope}
    {third : K1InfinityContext signature thirdScope}
    (left : K1InfinityContextSuffix signature first second)
    (right : K1InfinityContextSuffix signature second third) :
    K1InfinityContextSuffix signature first third :=
  match right with
  | .nil => left
  | .append initial type => .append (left.trans initial) type

/-- One exact suffix for the context intrinsically carried by every judgment
of an ordered premise list. -/
inductive K1InfinityContextSuffixList
    (signature : K1InfinitySignature base) {baseScope : Nat}
    (base : K1InfinityContext signature baseScope) :
    List (K1InfinityJudgment signature) → Type
  | nil : K1InfinityContextSuffixList signature base []
  | cons {head : K1InfinityJudgment signature}
      {tail : List (K1InfinityJudgment signature)} :
      K1InfinityContextSuffix signature base head.context →
      K1InfinityContextSuffixList signature base tail →
      K1InfinityContextSuffixList signature base (head :: tail)

/-- Suffixes for the formation premises of relation arguments. -/
def K1InfinityRelationArguments.formationSuffixes
    {signature : K1InfinitySignature base} {scope arity : Nat}
    (context : K1InfinityContext signature scope) :
    (arguments : K1InfinityRelationArguments signature scope arity) →
      K1InfinityContextSuffixList signature context
        (arguments.formationPremises context)
  | .nil => .nil
  | .cons _ _ tail =>
      .cons .nil (.cons .nil (tail.formationSuffixes context))

/-- Exact premise-context shape of a rule.  Context formation is separated
because insertion at the end uses the received source formation directly. -/
inductive K1InfinityRuleWeakeningShape
    {signature : K1InfinitySignature base} :
    (code : K1InfinityRuleCode signature) → Type
  | contextEmpty : K1InfinityRuleWeakeningShape (.contextEmpty)
  | contextExtend {scope : Nat}
      (context : K1InfinityContext signature scope)
      (type : K1InfinityRawType signature scope) :
      K1InfinityRuleWeakeningShape (.contextExtend context type)
  | ordinary (code : K1InfinityRuleCode signature)
      (suffixes : K1InfinityContextSuffixList signature code.conclusion.context
        code.premises) :
      K1InfinityRuleWeakeningShape code

/-- Closed enumeration of the context shape of all 67 premise lists. -/
def K1InfinityRuleCode.weakeningShape
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature) : K1InfinityRuleWeakeningShape code :=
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
      let liftedDomain := domain.rename (K1InfinityRenaming.weaken _)
      let liftedLeft := left.rename (K1InfinityRenaming.weaken _)
      let endpoint := K1InfinityRawTerm.variable
        (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
      let motiveSuffix : K1InfinityContextSuffix signature context
          (K1InfinityRuleSupport.identityMotiveContext context domain left) :=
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
      let liftedDomain := domain.rename (K1InfinityRenaming.weaken _)
      let liftedValue := value.rename (K1InfinityRenaming.weaken _)
      let endpoint := K1InfinityRawTerm.variable
        (signature := signature) ⟨0, Nat.zero_lt_succ _⟩
      let motiveSuffix : K1InfinityContextSuffix signature context
          (K1InfinityRuleSupport.identityMotiveContext context domain value) :=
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
  | .typeNu _ _ =>
      .ordinary _ (.cons .nil (.cons .nil .nil))
  | .out _ _ _ | .outCongruence _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil .nil)))
  | .coiter _ _ _ _ _ | .betaOutCoiter _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil)))))
  | .coiterStepCongruence _ _ _ _ _ _
  | .coiterSeedCongruence _ _ _ _ _ _ =>
      .ordinary _ (.cons .nil (.cons .nil
        (.cons .nil (.cons .nil .nil))))

/-- A closed request to insert one formed declaration below the exact suffix
of the context carried by a judgment. -/
inductive K1InfinityWeakeningRequest
    (signature : K1InfinitySignature base) : K1InfinityJudgment signature → Type
  | at {baseScope : Nat}
      {base : K1InfinityContext signature baseScope}
      {judgment : K1InfinityJudgment signature}
      (suffix : K1InfinityContextSuffix signature base judgment.context)
      (inserted : K1InfinityRawType signature baseScope)
      (insertedFormation :
        Derivation signature (.wellFormedType base inserted)) :
      K1InfinityWeakeningRequest signature judgment

/-- Exact target judgment calculated by a weakening request. -/
def K1InfinityWeakeningRequest.target
    {signature : K1InfinitySignature base} {judgment : K1InfinityJudgment signature} :
    K1InfinityWeakeningRequest signature judgment → K1InfinityJudgment signature
  | .at suffix inserted _ =>
      (judgment.view.rename (suffix.insert inserted).target
        (suffix.insert inserted).map).judgment

/-- Ordered weakening requests aligned with an exact premise list. -/
inductive K1InfinityWeakeningRequestList
    (signature : K1InfinitySignature base) :
    List (K1InfinityJudgment signature) → Type
  | nil : K1InfinityWeakeningRequestList signature []
  | cons {head : K1InfinityJudgment signature}
      {tail : List (K1InfinityJudgment signature)} :
      K1InfinityWeakeningRequest signature head →
      K1InfinityWeakeningRequestList signature tail →
      K1InfinityWeakeningRequestList signature (head :: tail)

/-- Target premise list calculated pointwise from ordered requests. -/
def K1InfinityWeakeningRequestList.targets
    {signature : K1InfinitySignature base} :
    {judgments : List (K1InfinityJudgment signature)} →
      K1InfinityWeakeningRequestList signature judgments →
        List (K1InfinityJudgment signature)
  | _, requests =>
      match requests with
      | .nil => []
      | .cons head tail => head.target :: tail.targets

/-- Compose one outer insertion request with every rule-local premise
suffix, preserving the exact premise order. -/
def K1InfinityContextSuffixList.requests
    {signature : K1InfinitySignature base}
    {outerBaseScope localBaseScope : Nat}
    {outerBase : K1InfinityContext signature outerBaseScope}
    {localBase : K1InfinityContext signature localBaseScope}
    (outer : K1InfinityContextSuffix signature outerBase localBase)
    (inserted : K1InfinityRawType signature outerBaseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType outerBase inserted)) :
    {judgments : List (K1InfinityJudgment signature)} →
      K1InfinityContextSuffixList signature localBase judgments →
        K1InfinityWeakeningRequestList signature judgments
  | _, suffixes =>
      match suffixes with
      | .nil => .nil
      | .cons localSuffix tail =>
          .cons (.at (outer.trans localSuffix) inserted insertedFormation)
            (tail.requests outer inserted insertedFormation)

/-- Exact target-list obligation attached to a closed weakening shape. -/
def K1InfinityRuleWeakeningShape.TargetsExact
    {signature : K1InfinitySignature base}
    {code : K1InfinityRuleCode signature}
    (shape : K1InfinityRuleWeakeningShape code)
    {baseScope : Nat}
    {base : K1InfinityContext signature baseScope}
    (outer : K1InfinityContextSuffix signature base code.conclusion.context)
    (inserted : K1InfinityRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) : Prop :=
  match shape with
  | .contextEmpty | .contextExtend _ _ => True
  | .ordinary source suffixes =>
      (suffixes.requests outer inserted insertedFormation).targets =
        (source.renameAt (outer.insert inserted).target
          (outer.insert inserted).map).premises

theorem k1InfinityRelationFormationRequestsTargets
    {signature : K1InfinitySignature base} {scope arity baseScope : Nat}
    {base : K1InfinityContext signature baseScope}
    (context : K1InfinityContext signature scope)
    (arguments : K1InfinityRelationArguments signature scope arity)
    (outer : K1InfinityContextSuffix signature base context)
    (inserted : K1InfinityRawType signature baseScope)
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
          K1InfinityJudgment.wellFormedType (outer.insert inserted).target
              (domain.rename (outer.insert inserted).map) ::
            K1InfinityJudgment.hasType (outer.insert inserted).target
              (term.rename (outer.insert inserted).map)
              (domain.rename (outer.insert inserted).map) :: remaining)
        (k1InfinityRelationFormationRequestsTargets context tail outer inserted
          insertedFormation)

set_option maxHeartbeats 800000 in
private theorem weakeningShapeTargetsExactGeneral
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    {baseScope : Nat}
    {base : K1InfinityContext signature baseScope}
    (inserted : K1InfinityRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) :
    (outer : K1InfinityContextSuffix signature base code.conclusion.context) →
      code.weakeningShape.TargetsExact outer inserted insertedFormation := by
  cases code
  all_goals intro outer
  all_goals
    simp only [K1InfinityRuleCode.weakeningShape,
      K1InfinityRuleWeakeningShape.TargetsExact,
      K1InfinityContextSuffixList.requests, K1InfinityWeakeningRequestList.targets,
      K1InfinityWeakeningRequest.target,
      K1InfinityContextSuffix.trans,
      K1InfinityRuleCode.premises, K1InfinityRuleCode.formationPrefix,
      K1InfinityRuleCode.specificPremises,
      K1InfinityRuleCode.conclusion, K1InfinityRuleCode.renameAt,
      K1InfinityJudgment.context, K1InfinityJudgment.scope,
      K1InfinityJudgment.view, K1InfinityJudgmentAt.rename, K1InfinityJudgmentAt.judgment,
      K1InfinityContextSuffix.insert]
  case typeRelation context symbol arguments =>
    exact congrArg
      (fun remaining =>
        K1InfinityJudgment.wellFormedContext (outer.insert inserted).target ::
          remaining)
      (k1InfinityRelationFormationRequestsTargets context arguments outer inserted
        insertedFormation)
  case «variable» context index =>
    exact congrArg
      (fun expected =>
        [K1InfinityJudgment.wellFormedContext (outer.insert inserted).target,
          K1InfinityJudgment.wellFormedType (outer.insert inserted).target expected])
      (K1InfinityContextSuffix.lookup_insert outer inserted index)
  all_goals
    repeat' first
      | rw [K1InfinityRuleSupport.identityMotiveContext_rename]
      | rw [K1InfinityRuleSupport.identityReflexiveType_rename]
      | rw [K1InfinityRawType.rename]
      | rw [K1InfinityRawTerm.rename]
      | rw [K1InfinityPolynomialCode.rename]
      | rw [K1InfinityRelationArguments.rename]
      | rw [K1InfinityRawType.rename_instantiate]
      | rw [K1InfinityRawTerm.rename_instantiate]
      | rw [K1InfinityPolynomialCode.action_rename]
      | rw [K1InfinityContextSuffix.lookup_insert]
      | rw [K1InfinityRawType.rename_weaken_naturality]
      | rw [K1InfinityRawTerm.rename_weaken_naturality]
      | rw [K1InfinityPolynomialCode.rename_weaken_naturality]
      | rw [K1InfinityRuleSupport.identityResultType_rename]
      | rw [K1InfinityRuleSupport.wRecursiveFunction_rename]
      | rw [K1InfinityRuleSupport.polynomialProductMapResult_rename]
      | rw [K1InfinityRuleSupport.coinductivePolynomialAt_rename]
      | rw [K1InfinityRuleSupport.stepType_rename]
      | rw [K1InfinityRuleSupport.betaRight_rename]
      | rw [k1InfinityRelationFormationRequestsTargets]
  all_goals rfl

/-- All ordinary rule shapes calculate exactly the premise list of the
renamed target code. -/
theorem K1InfinityRuleCode.weakeningShape_targetsExact
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    {baseScope : Nat}
    {base : K1InfinityContext signature baseScope}
    (outer : K1InfinityContextSuffix signature base code.conclusion.context)
    (inserted : K1InfinityRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) :
    code.weakeningShape.TargetsExact outer inserted insertedFormation :=
  weakeningShapeTargetsExactGeneral code inserted insertedFormation outer

/-- One rule-level weakening plan.  It retains the request assigned to every
received premise and the exact target rule calculated from the conclusion
request. -/
structure K1InfinityRuleWeakeningPlan
    (signature : K1InfinitySignature base)
    (rule : Rule signature)
    (request : K1InfinityWeakeningRequest signature
      ((k1InfinityRuleSystem signature).conclusion rule)) : Type where
  premiseRequests : K1InfinityWeakeningRequestList signature
    ((k1InfinityRuleSystem signature).premises rule)
  targetRule : Rule signature
  premisesExact : premiseRequests.targets =
    (k1InfinityRuleSystem signature).premises targetRule
  conclusionExact : request.target =
    (k1InfinityRuleSystem signature).conclusion targetRule

/-- A rule application is weakened either by recursively rebuilding all of
its premises, or by consuming the complete received derivation directly.
The direct branch is required exactly for end-extension of a formed context:
the old context formation is the authority used to form the new one. -/
inductive K1InfinityRuleWeakeningAction
    (signature : K1InfinitySignature base)
    (rule : Rule signature)
    (request : K1InfinityWeakeningRequest signature
      ((k1InfinityRuleSystem signature).conclusion rule)) : Type
  | rebuild : K1InfinityRuleWeakeningPlan signature rule request →
      K1InfinityRuleWeakeningAction signature rule request
  | direct :
      (Derivation signature ((k1InfinityRuleSystem signature).conclusion rule) →
        Derivation signature request.target) →
      K1InfinityRuleWeakeningAction signature rule request

/- The mutual derivation fold determined by a received rule-plan producer.
The fold itself never checks or reconstructs a premise: it invokes the exact
recursive action stored at the matching position of the received list.  The
explicit mutual recursion is important here: unlike the generated mutual
recursor, it also compiles to executable code. -/
mutual
  def k1InfinityWeakenDerivationListWithPlan
      {signature : K1InfinitySignature base}
      (plan : (rule : Rule signature) →
        (request : K1InfinityWeakeningRequest signature
          ((k1InfinityRuleSystem signature).conclusion rule)) →
          K1InfinityRuleWeakeningAction signature rule request) :
      {judgments : List (K1InfinityJudgment signature)} →
        (derivations : DerivationList signature judgments) →
        (requests : K1InfinityWeakeningRequestList signature judgments) →
          DerivationList signature requests.targets
    | [], .nil, .nil => .nil
    | _ :: _, .cons head tail, .cons headRequest tailRequests =>
        .cons
          (k1InfinityWeakenDerivationWithPlan plan head headRequest)
          (k1InfinityWeakenDerivationListWithPlan plan tail tailRequests)

  def k1InfinityWeakenDerivationWithPlan
      {signature : K1InfinitySignature base}
      (plan : (rule : Rule signature) →
        (request : K1InfinityWeakeningRequest signature
          ((k1InfinityRuleSystem signature).conclusion rule)) →
          K1InfinityRuleWeakeningAction signature rule request) :
      {judgment : K1InfinityJudgment signature} →
        (derivation : Derivation signature judgment) →
        (request : K1InfinityWeakeningRequest signature judgment) →
          Derivation signature request.target
    | _, .apply rule premises, request =>
        match plan rule request with
        | .direct build => build (.apply rule premises)
        | .rebuild receivedPlan =>
            let targetPremises := k1InfinityWeakenDerivationListWithPlan plan premises
              receivedPlan.premiseRequests
            let alignedPremises :=
              CheckedRuleSystem.DerivationList.transport
                (system := k1InfinityRuleSystem signature)
                receivedPlan.premisesExact targetPremises
            let applied : Derivation signature
                ((k1InfinityRuleSystem signature).conclusion
                  receivedPlan.targetRule) :=
              .apply receivedPlan.targetRule alignedPremises
            transportK1InfinityDerivation receivedPlan.conclusionExact.symm applied
end

private def contextFormationActionAtSuffix
    {signature : K1InfinitySignature base}
    {baseScope sourceScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {source : K1InfinityContext signature sourceScope}
    (outer : K1InfinityContextSuffix signature base source)
    (inserted : K1InfinityRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted)) :
    match source with
    | .empty => K1InfinityRuleWeakeningAction signature
        (K1InfinityChecking.acceptedRule signature .contextEmpty)
        (.at outer inserted insertedFormation)
    | .extend context type => K1InfinityRuleWeakeningAction signature
        (K1InfinityChecking.acceptedRule signature (.contextExtend context type))
        (.at outer inserted insertedFormation) := by
  cases outer with
  | nil =>
      cases base with
      | empty =>
          exact .direct (fun sourceFormation =>
            extendK1InfinityContextFormation sourceFormation insertedFormation)
      | extend context type =>
          exact .direct (fun sourceFormation =>
            extendK1InfinityContextFormation sourceFormation insertedFormation)
  | @append _ _ initial lastType =>
      exact .rebuild
        { premiseRequests :=
            .cons (.at initial inserted insertedFormation)
              (.cons (.at initial inserted insertedFormation) .nil)
          targetRule := K1InfinityChecking.acceptedRule signature
            (.contextExtend (initial.insert inserted).target
              (lastType.rename (initial.insert inserted).map))
          premisesExact := rfl
          conclusionExact := rfl }

/-- End insertion into the empty formed context consumes that exact context
formation together with the received formation of the inserted type. -/
def k1InfinityWeakenContextEmptyAction
    {signature : K1InfinitySignature base}
    (request : K1InfinityWeakeningRequest signature
      (.wellFormedContext (.empty : K1InfinityContext signature 0))) :
    K1InfinityRuleWeakeningAction signature
      (K1InfinityChecking.acceptedRule signature .contextEmpty) request :=
  match request with
  | .at outer inserted insertedFormation =>
      contextFormationActionAtSuffix outer inserted insertedFormation

/-- Context extension is direct when inserting after the whole context, and
recursive when inserting below the last retained declaration. -/
def k1InfinityWeakenContextExtendAction
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    (type : K1InfinityRawType signature scope)
    (request : K1InfinityWeakeningRequest signature
      (.wellFormedContext (context.append type))) :
    K1InfinityRuleWeakeningAction signature
      (K1InfinityChecking.acceptedRule signature (.contextExtend context type))
  request :=
  match request with
  | .at outer inserted insertedFormation =>
      contextFormationActionAtSuffix outer inserted insertedFormation

/-- The closed action calculated from the exact accepted rule and insertion
receipt.  All ordinary constructors use the exhaustive 60-rule context-shape
table.  Context formation uses the received derivation itself at end
extension, and otherwise recursively transports its two stored premises. -/
def k1InfinityCanonicalWeakeningActionFromShape
    {signature : K1InfinitySignature base}
    {code : K1InfinityRuleCode signature}
    (shape : K1InfinityRuleWeakeningShape code)
    (shapeExact : code.weakeningShape = shape)
    (request : K1InfinityWeakeningRequest signature code.conclusion) :
    K1InfinityRuleWeakeningAction signature
      (K1InfinityChecking.acceptedRule signature code) request :=
  match shape, request with
  | .contextEmpty, request =>
      k1InfinityWeakenContextEmptyAction request
  | .contextExtend context type, request =>
      k1InfinityWeakenContextExtendAction context type request
  | .ordinary source suffixes, .at outer inserted insertedFormation =>
      .rebuild
        { premiseRequests :=
            suffixes.requests outer inserted insertedFormation
          targetRule := K1InfinityChecking.acceptedRule signature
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
def k1InfinityCanonicalWeakeningActionForCode
    {signature : K1InfinitySignature base}
    (code : K1InfinityRuleCode signature)
    (request : K1InfinityWeakeningRequest signature code.conclusion) :
    K1InfinityRuleWeakeningAction signature
      (K1InfinityChecking.acceptedRule signature code) request :=
  k1InfinityCanonicalWeakeningActionFromShape code.weakeningShape rfl request

/-- Canonical generalized weakening action for every accepted `K1Infinity` rule. -/
def k1InfinityCanonicalWeakeningAction
    {signature : K1InfinitySignature base}
    (rule : Rule signature)
    (request : K1InfinityWeakeningRequest signature
      ((k1InfinityRuleSystem signature).conclusion rule)) :
    K1InfinityRuleWeakeningAction signature rule request :=
  match rule with
  | ⟨code, _⟩ => k1InfinityCanonicalWeakeningActionForCode code request

/-- Generalized weakening of a complete derivation by one positively formed
declaration inserted below the retained exact context suffix. -/
def k1InfinityWeakenDerivationAt
    {signature : K1InfinitySignature base}
    {baseScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {judgment : K1InfinityJudgment signature}
    (suffix : K1InfinityContextSuffix signature base judgment.context)
    (inserted : K1InfinityRawType signature baseScope)
    (insertedFormation :
      Derivation signature (.wellFormedType base inserted))
    (derivation : Derivation signature judgment) :
    Derivation signature
      ((judgment.view.rename (suffix.insert inserted).target
        (suffix.insert inserted).map).judgment) :=
  k1InfinityWeakenDerivationWithPlan k1InfinityCanonicalWeakeningAction derivation
    (.at suffix inserted insertedFormation)

/-- Insert one formed declaration at the end of the received base context. -/
def k1InfinityWeakenContextFormationAtBase
    {signature : K1InfinitySignature base} {scope : Nat}
    {context : K1InfinityContext signature scope}
    {inserted : K1InfinityRawType signature scope}
    (contextFormation :
      Derivation signature (.wellFormedContext context))
    (insertedFormation :
      Derivation signature (.wellFormedType context inserted)) :
    Derivation signature (.wellFormedContext (context.append inserted)) :=
  extendK1InfinityContextFormation contextFormation insertedFormation

/-- The variable case of generalized weakening consumes the already produced
target context and lookup-type formations, then transports only along the
calculated lookup equation of the insertion receipt. -/
def k1InfinityWeakenVariableFromAuthorities
    {signature : K1InfinitySignature base} {baseScope sourceScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {source : K1InfinityContext signature sourceScope}
    (suffix : K1InfinityContextSuffix signature base source)
    (inserted : K1InfinityRawType signature baseScope)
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
      (K1InfinityChecking.acceptedRule signature
        (.variable (suffix.insert inserted).target
          ((suffix.insert inserted).map index)))
      (.cons targetFormation (.cons lookupFormation .nil))
  transportK1InfinityDerivation
    (congrArg
      (fun expected =>
        K1InfinityJudgment.hasType (suffix.insert inserted).target
          (.variable ((suffix.insert inserted).map index)) expected)
      (K1InfinityContextSuffix.lookup_insert suffix inserted index).symm)
    raw

/-- Critical one-binder prototype: rebuild `Π` formation in the inserted
context from the three transported authorities in their exact rule order. -/
def k1InfinityWeakenTypePiFromAuthorities
    {signature : K1InfinitySignature base} {baseScope sourceScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {source : K1InfinityContext signature sourceScope}
    (suffix : K1InfinityContextSuffix signature base source)
    (inserted : K1InfinityRawType signature baseScope)
    (domain : K1InfinityRawType signature sourceScope)
    (codomain : K1InfinityRawType signature (sourceScope + 1))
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
    (K1InfinityChecking.acceptedRule signature
      (.typePi (suffix.insert inserted).target
        (domain.rename (suffix.insert inserted).map)
        (codomain.rename (suffix.insert inserted).map.lift)))
    (.cons targetFormation
      (.cons domainFormation (.cons codomainFormation .nil)))

/-- Critical polynomial-binder prototype. -/
def k1InfinityWeakenPolynomialProductFromAuthorities
    {signature : K1InfinitySignature base} {baseScope sourceScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {source : K1InfinityContext signature sourceScope}
    (suffix : K1InfinityContextSuffix signature base source)
    (inserted : K1InfinityRawType signature baseScope)
    (domain : K1InfinityRawType signature sourceScope)
    (body : K1InfinityPolynomialCode signature (sourceScope + 1))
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
    (K1InfinityChecking.acceptedRule signature
      (.polynomialProduct (suffix.insert inserted).target
        (domain.rename (suffix.insert inserted).map)
        (body.rename (suffix.insert inserted).map.lift)))
    (.cons targetFormation
      (.cons domainFormation (.cons bodyFormation .nil)))

/-- Critical two-binder prototype: rebuild identity elimination only from the
eight transported authorities required by the canonical target rule. -/
def k1InfinityWeakenIdentityElimFromAuthorities
    {signature : K1InfinitySignature base} {baseScope sourceScope : Nat}
    {base : K1InfinityContext signature baseScope}
    {source : K1InfinityContext signature sourceScope}
    (suffix : K1InfinityContextSuffix signature base source)
    (inserted : K1InfinityRawType signature baseScope)
    (domain : K1InfinityRawType signature sourceScope)
    (left right proof : K1InfinityRawTerm signature sourceScope)
    (motive : K1InfinityRawType signature (sourceScope + 2))
    (reflexiveCase : K1InfinityRawTerm signature sourceScope)
    (targetFormation : Derivation signature
      (.wellFormedContext (suffix.insert inserted).target))
    (resultFormation : Derivation signature
      (.wellFormedType (suffix.insert inserted).target
        (K1InfinityRuleSupport.identityResultType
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
        (K1InfinityRuleSupport.identityMotiveContext
          (suffix.insert inserted).target
          (domain.rename (suffix.insert inserted).map)
          (left.rename (suffix.insert inserted).map))
        (motive.rename (suffix.insert inserted).map.lift.lift)))
    (reflexiveTyping : Derivation signature
      (.hasType
        (suffix.insert inserted).target
        (reflexiveCase.rename (suffix.insert inserted).map)
        (K1InfinityRuleSupport.identityReflexiveType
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
        (K1InfinityRuleSupport.identityResultType
          (motive.rename (suffix.insert inserted).map.lift.lift)
          (right.rename (suffix.insert inserted).map)
          (proof.rename (suffix.insert inserted).map))) :=
  .apply
    (K1InfinityChecking.acceptedRule signature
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
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSuffix.trans
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSuffixList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRelationArguments.formationSuffixes
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleWeakeningShape
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.weakeningShape
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenContextFormationAtBase
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityWeakeningRequest
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityWeakeningRequest.target
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityWeakeningRequestList
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityWeakeningRequestList.targets
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextSuffixList.requests
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleWeakeningShape.TargetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityRelationFormationRequestsTargets
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleCode.weakeningShape_targetsExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleWeakeningPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityRuleWeakeningAction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenDerivationWithPlan
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenContextEmptyAction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenContextExtendAction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityCanonicalWeakeningActionFromShape
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityCanonicalWeakeningActionForCode
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityCanonicalWeakeningAction
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenDerivationAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenVariableFromAuthorities
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenTypePiFromAuthorities
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenPolynomialProductFromAuthorities
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityWeakenIdentityElimFromAuthorities
/- AXIOM_AUDIT_END -/
