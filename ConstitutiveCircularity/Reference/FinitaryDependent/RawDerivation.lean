import ConstitutiveCircularity.Reference.FinitaryDependent.RawJudgment

/-!
# Reified rules and checked derivations for the named Πβ reference

Raw rule and derivation codes contain only syntax.  The checker constructs the
positive receipts that establish freshness, variable lookup and exact premise
alignment.  No rule witness is stored in a raw code.
-/

namespace ConstitutiveCircularity.Reference.FinitaryDependent

mutual
  def namedTypeEqual : NamedType → NamedType → Bool
    | .base, .base => true
    | .family left, .family right => namedTermEqual left right
    | .pi leftName leftDomain leftCodomain,
        .pi rightName rightDomain rightCodomain =>
      nameEqual leftName rightName &&
        namedTypeEqual leftDomain rightDomain &&
        namedTypeEqual leftCodomain rightCodomain
    | .base, .family _ => false
    | .base, .pi _ _ _ => false
    | .family _, .base => false
    | .family _, .pi _ _ _ => false
    | .pi _ _ _, .base => false
    | .pi _ _ _, .family _ => false

  def namedTermEqual : NamedTerm → NamedTerm → Bool
    | .variable left, .variable right => nameEqual left right
    | .abstraction leftName leftDomain leftBody,
        .abstraction rightName rightDomain rightBody =>
      nameEqual leftName rightName &&
        namedTypeEqual leftDomain rightDomain &&
        namedTermEqual leftBody rightBody
    | .application leftFunction leftArgument,
        .application rightFunction rightArgument =>
      namedTermEqual leftFunction rightFunction &&
        namedTermEqual leftArgument rightArgument
    | .variable _, .abstraction _ _ _ => false
    | .variable _, .application _ _ => false
    | .abstraction _ _ _, .variable _ => false
    | .abstraction _ _ _, .application _ _ => false
    | .application _ _, .variable _ => false
    | .application _ _, .abstraction _ _ _ => false
end

def namedBindingEqual (left right : NamedBinding) : Bool :=
  nameEqual left.name right.name && namedTypeEqual left.type right.type

def namedBindingListEqual : List NamedBinding → List NamedBinding → Bool
  | [], [] => true
  | left :: leftTail, right :: rightTail =>
      namedBindingEqual left right &&
        namedBindingListEqual leftTail rightTail
  | [], _ :: _ => false
  | _ :: _, [] => false

def namedJudgmentEqual : NamedJudgment → NamedJudgment → Bool
  | .wellFormedContext left, .wellFormedContext right =>
      namedBindingListEqual left right
  | .wellFormedType leftContext leftType,
      .wellFormedType rightContext rightType =>
      namedBindingListEqual leftContext rightContext &&
        namedTypeEqual leftType rightType
  | .hasType leftContext leftTerm leftType,
      .hasType rightContext rightTerm rightType =>
      namedBindingListEqual leftContext rightContext &&
        namedTermEqual leftTerm rightTerm &&
        namedTypeEqual leftType rightType
  | .equalType leftContext leftType leftOther,
      .equalType rightContext rightType rightOther =>
      namedBindingListEqual leftContext rightContext &&
        namedTypeEqual leftType rightType &&
        namedTypeEqual leftOther rightOther
  | .equalTerm leftContext leftTerm leftOther leftType,
      .equalTerm rightContext rightTerm rightOther rightType =>
      namedBindingListEqual leftContext rightContext &&
        namedTermEqual leftTerm rightTerm &&
        namedTermEqual leftOther rightOther &&
        namedTypeEqual leftType rightType
  | .wellFormedContext _, .wellFormedType _ _ => false
  | .wellFormedContext _, .hasType _ _ _ => false
  | .wellFormedContext _, .equalType _ _ _ => false
  | .wellFormedContext _, .equalTerm _ _ _ _ => false
  | .wellFormedType _ _, .wellFormedContext _ => false
  | .wellFormedType _ _, .hasType _ _ _ => false
  | .wellFormedType _ _, .equalType _ _ _ => false
  | .wellFormedType _ _, .equalTerm _ _ _ _ => false
  | .hasType _ _ _, .wellFormedContext _ => false
  | .hasType _ _ _, .wellFormedType _ _ => false
  | .hasType _ _ _, .equalType _ _ _ => false
  | .hasType _ _ _, .equalTerm _ _ _ _ => false
  | .equalType _ _ _, .wellFormedContext _ => false
  | .equalType _ _ _, .wellFormedType _ _ => false
  | .equalType _ _ _, .hasType _ _ _ => false
  | .equalType _ _ _, .equalTerm _ _ _ _ => false
  | .equalTerm _ _ _ _, .wellFormedContext _ => false
  | .equalTerm _ _ _ _, .wellFormedType _ _ => false
  | .equalTerm _ _ _ _, .hasType _ _ _ => false
  | .equalTerm _ _ _ _, .equalType _ _ _ => false

def namedJudgmentListEqual : List NamedJudgment → List NamedJudgment → Bool
  | [], [] => true
  | left :: leftTail, right :: rightTail =>
      namedJudgmentEqual left right &&
        namedJudgmentListEqual leftTail rightTail
  | [], _ :: _ => false
  | _ :: _, [] => false

def lookupBinding : List NamedBinding → Name → Option NamedType
  | [], _ => none
  | binding :: tail, name =>
      if nameEqual binding.name name then some binding.type
      else lookupBinding tail name

inductive NamedRuleCode : Type
  | emptyContext
  | extendContext (context : List NamedBinding) (binder : Name)
      (type : NamedType)
  | baseFormation (context : List NamedBinding)
  | familyFormation (context : List NamedBinding) (argument : NamedTerm)
  | piFormation (context : List NamedBinding) (binder : Name)
      (domain codomain : NamedType)
  | variable (context : List NamedBinding) (name : Name) (type : NamedType)
  | abstraction (context : List NamedBinding) (binder : Name)
      (domain : NamedType) (body : NamedTerm) (codomain : NamedType)
  | application (context : List NamedBinding) (function argument : NamedTerm)
      (binder : Name) (domain codomain : NamedType)
  | beta (context : List NamedBinding) (binder : Name)
      (domain : NamedType) (body argument : NamedTerm) (codomain : NamedType)
  | typeReflexive (context : List NamedBinding) (type : NamedType)
  | typeSymmetric (context : List NamedBinding) (left right : NamedType)
  | typeTransitive (context : List NamedBinding)
      (first middle last : NamedType)
  | termReflexive (context : List NamedBinding)
      (term : NamedTerm) (type : NamedType)
  | termSymmetric (context : List NamedBinding)
      (left right : NamedTerm) (type : NamedType)
  | termTransitive (context : List NamedBinding)
      (first middle last : NamedTerm) (type : NamedType)
  deriving Repr

def NamedRuleCode.premises : NamedRuleCode → List NamedJudgment
  | .emptyContext => []
  | .extendContext context _ type =>
      [.wellFormedContext context, .wellFormedType context type]
  | .baseFormation context => [.wellFormedContext context]
  | .familyFormation context argument =>
      [.wellFormedContext context, .hasType context argument .base]
  | .piFormation context binder domain codomain =>
      [.wellFormedContext context,
        .wellFormedType context domain,
        .wellFormedType (⟨binder, domain⟩ :: context) codomain]
  | .variable context _ type =>
      [.wellFormedContext context, .wellFormedType context type]
  | .abstraction context binder domain body codomain =>
      [.wellFormedContext context,
        .wellFormedType context (.pi binder domain codomain),
        .wellFormedType context domain,
        .hasType (⟨binder, domain⟩ :: context) body codomain]
  | .application context function argument binder domain codomain =>
      [.wellFormedContext context,
        .wellFormedType context (substituteType binder argument codomain),
        .hasType context function (.pi binder domain codomain),
        .hasType context argument domain]
  | .beta context binder domain body argument codomain =>
      [.hasType context
          (.application (.abstraction binder domain body) argument)
          (substituteType binder argument codomain),
        .hasType context (substituteTerm binder argument body)
          (substituteType binder argument codomain),
        .wellFormedContext context,
        .wellFormedType context (substituteType binder argument codomain)]
  | .typeReflexive context type => [.wellFormedType context type]
  | .typeSymmetric context left right =>
      [.wellFormedType context right,
        .wellFormedType context left,
        .equalType context left right]
  | .typeTransitive context first middle last =>
      [.wellFormedType context first,
        .wellFormedType context last,
        .equalType context first middle,
        .equalType context middle last]
  | .termReflexive context term type => [.hasType context term type]
  | .termSymmetric context left right type =>
      [.hasType context right type,
        .hasType context left type,
        .equalTerm context left right type]
  | .termTransitive context first middle last type =>
      [.hasType context first type,
        .hasType context last type,
        .equalTerm context first middle type,
        .equalTerm context middle last type]

def NamedRuleCode.conclusion : NamedRuleCode → NamedJudgment
  | .emptyContext => .wellFormedContext []
  | .extendContext context binder type =>
      .wellFormedContext (⟨binder, type⟩ :: context)
  | .baseFormation context => .wellFormedType context .base
  | .familyFormation context argument =>
      .wellFormedType context (.family argument)
  | .piFormation context binder domain codomain =>
      .wellFormedType context (.pi binder domain codomain)
  | .variable context name type =>
      .hasType context (.variable name) type
  | .abstraction context binder domain body codomain =>
      .hasType context (.abstraction binder domain body)
        (.pi binder domain codomain)
  | .application context function argument binder _ codomain =>
      .hasType context (.application function argument)
        (substituteType binder argument codomain)
  | .beta context binder domain body argument codomain =>
      .equalTerm context
        (.application (.abstraction binder domain body) argument)
        (substituteTerm binder argument body)
        (substituteType binder argument codomain)
  | .typeReflexive context type => .equalType context type type
  | .typeSymmetric context left right => .equalType context right left
  | .typeTransitive context first _ last => .equalType context first last
  | .termReflexive context term type => .equalTerm context term term type
  | .termSymmetric context left right type =>
      .equalTerm context right left type
  | .termTransitive context first _ last type =>
      .equalTerm context first last type

def NamedRuleCode.wellFormed : NamedRuleCode → Bool
  | .emptyContext => true
  | .extendContext context binder _ =>
      !bindingContainsName context binder
  | .piFormation context binder _ _ =>
      !bindingContainsName context binder
  | .variable context name type =>
      match lookupBinding context name with
      | some found => namedTypeEqual found type
      | none => false
  | .abstraction context binder _ _ _ =>
      !bindingContainsName context binder
  | .baseFormation _ => true
  | .familyFormation _ _ => true
  | .application _ _ _ _ _ _ => true
  | .beta _ _ _ _ _ _ => true
  | .typeReflexive _ _ => true
  | .typeSymmetric _ _ _ => true
  | .typeTransitive _ _ _ _ => true
  | .termReflexive _ _ _ => true
  | .termSymmetric _ _ _ _ => true
  | .termTransitive _ _ _ _ _ => true

structure AcceptedNamedRule : Type where
  code : NamedRuleCode
  accepted : code.wellFormed = true

inductive NamedDerivationCode : Type
  | apply : NamedRuleCode → List NamedDerivationCode → NamedDerivationCode
  deriving Repr

mutual
  def checkNamedDerivationConclusion : NamedDerivationCode →
      Option NamedJudgment
    | .apply rule children =>
        match rule.wellFormed with
        | false => none
        | true =>
          match checkNamedDerivationConclusionList children with
          | none => none
          | some conclusions =>
              match namedJudgmentListEqual conclusions rule.premises with
              | true => some rule.conclusion
              | false => none

  def checkNamedDerivationConclusionList : List NamedDerivationCode →
      Option (List NamedJudgment)
    | [] => some []
    | head :: tail =>
        match checkNamedDerivationConclusion head,
            checkNamedDerivationConclusionList tail with
        | some headConclusion, some tailConclusions =>
            some (headConclusion :: tailConclusions)
        | none, none => none
        | none, some _ => none
        | some _, none => none
end

structure CheckedNamedDerivation : Type where
  rawCode : NamedDerivationCode
  conclusion : NamedJudgment
  checked : checkNamedDerivationConclusion rawCode = some conclusion

def checkNamedDerivation (code : NamedDerivationCode) :
    Option CheckedNamedDerivation :=
  match exact : checkNamedDerivationConclusion code with
  | none => none
  | some conclusion => some ⟨code, conclusion, exact⟩

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.namedTypeEqual
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.namedTermEqual
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.namedBindingEqual
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.namedBindingListEqual
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.namedJudgmentEqual
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.namedJudgmentListEqual
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.lookupBinding
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedRuleCode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedRuleCode.premises
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedRuleCode.conclusion
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedRuleCode.wellFormed
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AcceptedNamedRule
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.NamedDerivationCode
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.checkNamedDerivationConclusion
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.checkNamedDerivationConclusionList
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.CheckedNamedDerivation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.checkNamedDerivation
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
