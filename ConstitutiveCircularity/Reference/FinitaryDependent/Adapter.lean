import ConstitutiveCircularity.Reference.FinitaryDependent.AlphaEquivalence
import ConstitutiveCircularity.Reference.FinitaryDependent.RawDerivation
import ConstitutiveCircularity.Theory.Class.FinitaryContextualTheory

/-!
# Adapter from the independent named Πβ reference to K₀

The reference signature has one base type and one unary dependent family.
Every translation is calculated from the received named syntax.  Failed scope
or context checks return `none`; no target object is chosen independently.
-/

namespace ConstitutiveCircularity.Reference.FinitaryDependent

def referenceRuleRegime : RuleRegime where
  contextFormation := true
  typeFormation := true
  termTyping := true
  typeEquality := true
  termEquality := true
  beta := true
  congruence := true
  reflexivity := true
  symmetry := true
  transitivity := true

def referenceSignature : ContextualSignature where
  baseTypeCount := 1
  typeFamilyCount := 1
  typeFamilyArity := fun _ => 1
  typeFamilyParameterBase := fun _ _ => ⟨0, Nat.zero_lt_succ 0⟩
  ruleRegime := referenceRuleRegime

def referenceTheory : FinitaryContextualTheory :=
  FinitaryContextualTheory.ofSignature referenceSignature rfl

def referenceBaseSymbol : Fin referenceSignature.baseTypeCount :=
  ⟨0, Nat.zero_lt_succ 0⟩

def referenceFamilySymbol : Fin referenceSignature.typeFamilyCount :=
  ⟨0, Nat.zero_lt_succ 0⟩

def bindingNames : List NamedBinding → List Name
  | [] => []
  | binding :: tail => binding.name :: bindingNames tail

def combineOption2 {α β : Type} : Option α → Option β → Option (α × β)
  | none, none => none
  | none, some _ => none
  | some _, none => none
  | some left, some right => some (left, right)

def combineOption3 {α β γ : Type}
    (left : Option α) (middle : Option β) (right : Option γ) :
    Option (α × β × γ) :=
  match combineOption2 left middle, right with
  | none, none => none
  | none, some _ => none
  | some _, none => none
  | some (leftValue, middleValue), some rightValue =>
      some (leftValue, middleValue, rightValue)

def combineOption4 {α β γ δ : Type}
    (first : Option α) (second : Option β)
    (third : Option γ) (fourth : Option δ) :
    Option (α × β × γ × δ) :=
  match combineOption3 first second third, fourth with
  | none, none => none
  | none, some _ => none
  | some _, none => none
  | some (firstValue, secondValue, thirdValue), some fourthValue =>
      some (firstValue, secondValue, thirdValue, fourthValue)

def nameIndex? : (bindings : List NamedBinding) →
    Name → Option (Fin bindings.length)
  | [], _ => none
  | binding :: tail, name =>
      match nameEqual binding.name name with
      | true => some ⟨0, Nat.zero_lt_succ tail.length⟩
      | false =>
          match nameIndex? tail name with
          | none => none
          | some index =>
              some ⟨index.1 + 1, Nat.succ_lt_succ index.2⟩

mutual
  def adaptNamedType? (scope : List NamedBinding) : NamedType →
      Option (RawType referenceSignature scope.length)
    | .base => some (.base referenceBaseSymbol)
    | .family argument =>
        match adaptNamedTerm? scope argument with
        | none => none
        | some adapted =>
            some (.family referenceFamilySymbol (.cons adapted .nil))
    | .pi binder domain codomain =>
        match adaptNamedType? scope domain with
        | none => none
        | some adaptedDomain =>
            match adaptNamedType? (⟨binder, domain⟩ :: scope) codomain with
            | none => none
            | some adaptedCodomain =>
                some (.pi adaptedDomain adaptedCodomain)

  def adaptNamedTerm? (scope : List NamedBinding) : NamedTerm →
      Option (RawTerm referenceSignature scope.length)
    | .variable name =>
        match nameIndex? scope name with
        | none => none
        | some index => some (.var index)
    | .abstraction binder domain body =>
        match adaptNamedType? scope domain with
        | none => none
        | some adaptedDomain =>
            match adaptNamedTerm? (⟨binder, domain⟩ :: scope) body with
            | none => none
            | some adaptedBody =>
                some (.abstraction adaptedDomain adaptedBody)
    | .application function argument =>
        match adaptNamedTerm? scope function with
        | none => none
        | some adaptedFunction =>
            match adaptNamedTerm? scope argument with
            | none => none
            | some adaptedArgument =>
                some (.application adaptedFunction adaptedArgument)
end

def adaptNamedContext? :
    (bindings : List NamedBinding) →
      Option (Context referenceSignature bindings.length)
  | [] => some .empty
  | binding :: tail =>
      match adaptNamedContext? tail with
      | none => none
      | some adaptedTail =>
          match adaptNamedType? tail binding.type with
          | none => none
          | some adaptedType => some (.extend adaptedTail adaptedType)

def adaptNamedJudgment? : NamedJudgment → Option (RawJudgment referenceSignature)
  | .wellFormedContext context =>
      match adaptNamedContext? context with
      | none => none
      | some adapted => some (.wellFormedContext (rawContextCode adapted))
  | .wellFormedType context type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedType? context type with
          | none => none
          | some adaptedType =>
              some (.wellFormedType (rawContextCode adaptedContext) adaptedType)
  | .hasType context term type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedTerm? context term,
              adaptNamedType? context type with
          | some adaptedTerm, some adaptedType =>
              some (.hasType (rawContextCode adaptedContext)
                adaptedTerm adaptedType)
          | none, none => none
          | none, some _ => none
          | some _, none => none
  | .equalType context left right =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedType? context left,
              adaptNamedType? context right with
          | some adaptedLeft, some adaptedRight =>
              some (.equalType (rawContextCode adaptedContext)
                adaptedLeft adaptedRight)
          | none, none => none
          | none, some _ => none
          | some _, none => none
  | .equalTerm context left right type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedTerm? context left,
              adaptNamedTerm? context right,
              adaptNamedType? context type with
          | some adaptedLeft, some adaptedRight, some adaptedType =>
              some (.equalTerm (rawContextCode adaptedContext)
                adaptedLeft adaptedRight adaptedType)
          | none, none, none => none
          | none, none, some _ => none
          | none, some _, none => none
          | none, some _, some _ => none
          | some _, none, none => none
          | some _, none, some _ => none
          | some _, some _, none => none

def adaptNamedRuleCode? : NamedRuleCode →
    Option (RawRuleCode referenceSignature)
  | .emptyContext => some (.nonBeta .emptyContextFormation)
  | .extendContext context _ type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedType? context type with
          | none => none
          | some adaptedType =>
              some (.nonBeta (.extendContextFormation adaptedContext adaptedType))
  | .baseFormation context =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          some (.nonBeta (.baseTypeFormation adaptedContext referenceBaseSymbol))
  | .familyFormation context argument =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedTerm? context argument with
          | none => none
          | some adaptedArgument =>
              some (.nonBeta (.familyTypeFormation adaptedContext
                referenceFamilySymbol (.cons adaptedArgument .nil)))
  | .piFormation context binder domain codomain =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedType? context domain,
              adaptNamedType? (⟨binder, domain⟩ :: context) codomain with
          | some adaptedDomain, some adaptedCodomain =>
              some (.nonBeta (.piTypeFormation adaptedContext
                adaptedDomain adaptedCodomain))
          | none, none => none
          | none, some _ => none
          | some _, none => none
  | .variable context name _ =>
      match adaptNamedContext? context, nameIndex? context name with
      | some adaptedContext, some index =>
          some (.nonBeta (.variableTyping adaptedContext index))
      | none, none => none
      | none, some _ => none
      | some _, none => none
  | .abstraction context binder domain body codomain =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedType? context domain,
              adaptNamedTerm? (⟨binder, domain⟩ :: context) body,
              adaptNamedType? (⟨binder, domain⟩ :: context) codomain with
          | some adaptedDomain, some adaptedBody, some adaptedCodomain =>
              some (.nonBeta (.abstractionTyping adaptedContext
                adaptedDomain adaptedBody adaptedCodomain))
          | none, none, none => none
          | none, none, some _ => none
          | none, some _, none => none
          | none, some _, some _ => none
          | some _, none, none => none
          | some _, none, some _ => none
          | some _, some _, none => none
  | .application context function argument binder domain codomain =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match combineOption4
              (adaptNamedTerm? context function)
              (adaptNamedTerm? context argument)
              (adaptNamedType? context domain)
              (adaptNamedType? (⟨binder, domain⟩ :: context) codomain) with
          | some (adaptedFunction, adaptedArgument,
              adaptedDomain, adaptedCodomain) =>
              some (.nonBeta (.applicationTyping adaptedContext
                adaptedFunction adaptedArgument adaptedDomain adaptedCodomain))
          | none => none
  | .beta context binder domain body argument codomain =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match combineOption4
              (adaptNamedType? context domain)
              (adaptNamedTerm? (⟨binder, domain⟩ :: context) body)
              (adaptNamedTerm? context argument)
              (adaptNamedType? (⟨binder, domain⟩ :: context) codomain) with
          | some (adaptedDomain, adaptedBody,
              adaptedArgument, adaptedCodomain) =>
              some (.betaEquality adaptedContext adaptedDomain
                adaptedCodomain adaptedBody adaptedArgument)
          | none => none
  | .typeReflexive context type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedType? context type with
          | none => none
          | some adaptedType =>
              some (.nonBeta (.typeReflexivity adaptedContext adaptedType))
  | .typeSymmetric context left right =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedType? context left,
              adaptNamedType? context right with
          | some adaptedLeft, some adaptedRight =>
              some (.nonBeta (.typeSymmetry adaptedContext
                adaptedLeft adaptedRight))
          | none, none => none
          | none, some _ => none
          | some _, none => none
  | .typeTransitive context first middle last =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match combineOption3
              (adaptNamedType? context first)
              (adaptNamedType? context middle)
              (adaptNamedType? context last) with
          | some (adaptedFirst, adaptedMiddle, adaptedLast) =>
              some (.nonBeta (.typeTransitivity adaptedContext
                adaptedFirst adaptedMiddle adaptedLast))
          | none => none
  | .termReflexive context term type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match adaptNamedTerm? context term,
              adaptNamedType? context type with
          | some adaptedTerm, some adaptedType =>
              some (.nonBeta (.termReflexivity adaptedContext
                adaptedTerm adaptedType))
          | none, none => none
          | none, some _ => none
          | some _, none => none
  | .termSymmetric context left right type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match combineOption3
              (adaptNamedTerm? context left)
              (adaptNamedTerm? context right)
              (adaptNamedType? context type) with
          | some (adaptedLeft, adaptedRight, adaptedType) =>
              some (.nonBeta (.termSymmetry adaptedContext
                adaptedLeft adaptedRight adaptedType))
          | none => none
  | .termTransitive context first middle last type =>
      match adaptNamedContext? context with
      | none => none
      | some adaptedContext =>
          match combineOption4
              (adaptNamedTerm? context first)
              (adaptNamedTerm? context middle)
              (adaptNamedTerm? context last)
              (adaptNamedType? context type) with
          | some (adaptedFirst, adaptedMiddle,
              adaptedLast, adaptedType) =>
              some (.nonBeta (.termTransitivity adaptedContext
                adaptedFirst adaptedMiddle adaptedLast adaptedType))
          | none => none

mutual
  def adaptNamedDerivationCode? : NamedDerivationCode →
      Option referenceTheory.ruleSystem.RawDerivationCode
    | .apply rule children =>
        match adaptNamedRuleCode? rule, adaptNamedDerivationCodeList? children with
        | some adaptedRule, some adaptedChildren =>
            some (.apply adaptedRule adaptedChildren)
        | none, none => none
        | none, some _ => none
        | some _, none => none

  def adaptNamedDerivationCodeList? : List NamedDerivationCode →
      Option (List referenceTheory.ruleSystem.RawDerivationCode)
    | [] => some []
    | head :: tail =>
        match adaptNamedDerivationCode? head,
            adaptNamedDerivationCodeList? tail with
        | some adaptedHead, some adaptedTail =>
            some (adaptedHead :: adaptedTail)
        | none, none => none
        | none, some _ => none
        | some _, none => none
end

structure AdaptedCheckedDerivation (source : CheckedNamedDerivation) : Type where
  code : referenceTheory.ruleSystem.RawDerivationCode
  codeExact : adaptNamedDerivationCode? source.rawCode = some code
  checked : referenceTheory.ruleSystem.CheckedDerivation
  checkedExact : referenceTheory.ruleSystem.checkDerivation code = some checked

def adaptCheckedDerivation? (source : CheckedNamedDerivation) :
    Option (AdaptedCheckedDerivation source) :=
  match codeExact : adaptNamedDerivationCode? source.rawCode with
  | none => none
  | some code =>
      match checkedExact : referenceTheory.ruleSystem.checkDerivation code with
      | none => none
      | some checked => some ⟨code, codeExact, checked, checkedExact⟩

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceRuleRegime
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceSignature
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceTheory
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceBaseSymbol
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.referenceFamilySymbol
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.bindingNames
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.combineOption2
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.combineOption3
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.combineOption4
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.nameIndex?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptNamedType?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptNamedTerm?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptNamedContext?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptNamedJudgment?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptNamedRuleCode?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptNamedDerivationCode?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptNamedDerivationCodeList?
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.AdaptedCheckedDerivation
#print axioms ConstitutiveCircularity.Reference.FinitaryDependent.adaptCheckedDerivation?
end ConstitutiveCircularity.Reference.FinitaryDependent

/- AXIOM_AUDIT_END -/
