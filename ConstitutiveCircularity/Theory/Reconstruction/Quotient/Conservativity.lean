import ConstitutiveCircularity.Theory.Core.CertifiedRuleCompilation
import ConstitutiveCircularity.Theory.Construction.ConservativeTranslation
import ConstitutiveCircularity.Theory.Reconstruction.FormationInversion
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Erasure
import ConstitutiveCircularity.Theory.Reconstruction.RenamingAdmissibility

/-!
# Total reflection of effective-quotient derivations

Closed presentation receipts are transported from the empty context into the
exact formed context received by a quotient rule.  This transport is the only
authority used to realize the new syntax in the reconstructible base.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

private theorem k1qTypingExact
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

private theorem k1qTermEqualityExact
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    {leftSource leftTarget rightSource rightTarget :
      K1pRawTerm signature scope}
    {sourceType targetType : K1pRawType signature scope}
    (leftExact : leftSource = leftTarget)
    (rightExact : rightSource = rightTarget)
    (typeExact : sourceType = targetType) :
    K1pJudgment.equalTerm context leftSource rightSource sourceType =
      K1pJudgment.equalTerm context leftTarget rightTarget targetType := by
  cases leftExact
  cases rightExact
  cases typeExact
  rfl

/-- Consume the variable table produced together with the hereditary context
authority. -/
def k1qAuthorityVariableTyping
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    (authority : K1pContextSubstitutionAuthority signature context)
    (index : Fin scope) :
    K1pChecking.Derivation signature
      (.hasType context (.variable index) (context.lookup index)) :=
  authority.variableTyping index

/-- Extract the hereditary variable authority from the exact received
context-formation derivation, then consume it at the requested position. -/
def k1qVariableTyping
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    (contextFormation : K1pChecking.Derivation signature
      (.wellFormedContext context)) (index : Fin scope) :
    K1pChecking.Derivation signature
      (.hasType context (.variable index) (context.lookup index)) :=
  let closure := substituteDerivationClosureWithPlan
    canonicalSubstitutionPlan contextFormation
  k1qAuthorityVariableTyping closure.contextAuthority index

/-- Typed head instantiation of one formed context extension. -/
def k1qTypedInstantiation
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {domain : K1pRawType signature scope}
    {argument : K1pRawTerm signature scope}
    (contextFormation : K1pChecking.Derivation signature
      (.wellFormedContext context))
    (domainFormation : K1pChecking.Derivation signature
      (.wellFormedType context domain))
    (argumentTyping : K1pChecking.Derivation signature
      (.hasType context argument domain)) :
    K1pTypedSubstitution signature (context.append domain) context where
  map := K1pSubstitution.instantiate argument
  sourceFormation := extendK1pContextFormation contextFormation domainFormation
  targetFormation := contextFormation
  variableTyping := fun index =>
    match index with
    | ⟨0, _⟩ =>
        transportK1pDerivation
          (congrArg
            (K1pJudgment.hasType context argument)
            (K1pRawType.substitute_instantiate_after_weaken
              domain argument).symm)
          argumentTyping
    | ⟨position + 1, bound⟩ =>
        let oldIndex : Fin scope :=
          ⟨position, Nat.lt_of_succ_lt_succ bound⟩
        transportK1pDerivation
          (congrArg
            (K1pJudgment.hasType context (.variable oldIndex))
            (K1pRawType.substitute_instantiate_after_weaken
              (context.lookup oldIndex) argument).symm)
          (k1qVariableTyping contextFormation oldIndex)

/-- Instantiate one derivation living under the last binder. -/
def k1qInstantiateDerivation
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {domain : K1pRawType signature scope}
    {argument : K1pRawTerm signature scope}
    (contextFormation : K1pChecking.Derivation signature
      (.wellFormedContext context))
    (domainFormation : K1pChecking.Derivation signature
      (.wellFormedType context domain))
    (argumentTyping : K1pChecking.Derivation signature
      (.hasType context argument domain))
    {view : K1pJudgmentAt signature (context.append domain)}
    (derivation : K1pChecking.Derivation signature view.judgment) :
    K1pChecking.Derivation signature
      ((view.substitute context
        (k1qTypedInstantiation contextFormation domainFormation
          argumentTyping).map).judgment) :=
  by
    let typed :=
      k1qTypedInstantiation contextFormation domainFormation argumentTyping
    cases view with
    | contextFormation =>
        exact substituteDerivationAt
          (judgment := .wellFormedContext (context.append domain))
          context typed derivation
    | typeFormation type =>
        exact substituteDerivationAt
          (judgment := .wellFormedType (context.append domain) type)
          context typed derivation
    | polynomialFormation code =>
        exact substituteDerivationAt
          (judgment := .wellFormedPolynomial (context.append domain) code)
          context typed derivation
    | typing term type =>
        exact substituteDerivationAt
          (judgment := .hasType (context.append domain) term type)
          context typed derivation
    | typeEquality left right =>
        exact substituteDerivationAt
          (judgment := .equalType (context.append domain) left right)
          context typed derivation
    | termEquality left right type =>
        exact substituteDerivationAt
          (judgment := .equalTerm (context.append domain) left right type)
          context typed derivation

/-- Weaken one exact type-formation receipt by a freshly formed final
declaration.  The returned type is the calculated structural renaming. -/
def k1qWeakenTypeFormationAtEnd
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {inserted type : K1pRawType signature scope}
    (insertedFormation : K1pChecking.Derivation signature
      (.wellFormedType context inserted))
    (formation : K1pChecking.Derivation signature
      (.wellFormedType context type)) :
    K1pChecking.Derivation signature
      (.wellFormedType (context.append inserted)
        (type.rename (K1pRenaming.weaken scope))) :=
  weakenDerivationAt
    (judgment := .wellFormedType context type)
    (K1pContextSuffix.nil (signature := signature) (base := context))
    inserted insertedFormation formation

/-- Weaken one exact typing receipt by a freshly formed final declaration. -/
def k1qWeakenTypingAtEnd
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {inserted type : K1pRawType signature scope}
    {term : K1pRawTerm signature scope}
    (insertedFormation : K1pChecking.Derivation signature
      (.wellFormedType context inserted))
    (typing : K1pChecking.Derivation signature
      (.hasType context term type)) :
    K1pChecking.Derivation signature
      (.hasType (context.append inserted)
        (term.rename (K1pRenaming.weaken scope))
        (type.rename (K1pRenaming.weaken scope))) :=
  weakenDerivationAt
    (judgment := .hasType context term type)
    (K1pContextSuffix.nil (signature := signature) (base := context))
    inserted insertedFormation typing

/-- Canonical formation of the empty reconstructible context. -/
def k1qEmptyContextFormation
    (signature : K1pBindingSignature) :
    Derivation signature (.wellFormedContext .empty) :=
  .apply (K1pChecking.acceptedRule signature .contextEmpty) .nil

/-- The unique typed renaming from the empty context into a received formed
context.  There are no variable receipts to fabricate. -/
def k1qClosedTypedRenaming
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (contextFormation : Derivation signature (.wellFormedContext context)) :
    K1pTypedRenaming signature .empty context where
  map := k1qClosedRenaming scope
  sourceFormation := k1qEmptyContextFormation signature
  targetFormation := contextFormation
  variableTyping := fun index => Fin.elim0 index

/-- Transport one closed type-formation receipt into the exact received
formed context. -/
def k1qClosedTypeFormationAt
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (contextFormation : Derivation signature (.wellFormedContext context))
    {type : K1pRawType signature 0}
    (formation : Derivation signature (.wellFormedType .empty type)) :
    Derivation signature
      (.wellFormedType context (k1qWeakenClosedType type scope)) :=
  transportK1pDerivation
    (congrArg (K1pJudgment.wellFormedType context)
      (k1qWeakenClosedType_eq_rename type scope).symm)
    (renameDerivationAt (judgment := .wellFormedType .empty type) context
      (k1qClosedTypedRenaming context contextFormation) formation)

/-- Transport one closed typing receipt into the exact received formed
context. -/
def k1qClosedTypingAt
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (contextFormation : Derivation signature (.wellFormedContext context))
    {term : K1pRawTerm signature 0} {type : K1pRawType signature 0}
    (typing : Derivation signature (.hasType .empty term type)) :
    Derivation signature
      (.hasType context (k1qWeakenClosedTerm term scope)
        (k1qWeakenClosedType type scope)) :=
  transportK1pDerivation
    (k1qTypingExact context
      (k1qWeakenClosedTerm_eq_rename term scope).symm
      (k1qWeakenClosedType_eq_rename type scope).symm)
    (renameDerivationAt (judgment := .hasType .empty term type) context
      (k1qClosedTypedRenaming context contextFormation) typing)

/-- Typing of a closed non-dependent function after transport into a formed
context. -/
def k1qClosedFunctionTypingAt
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (contextFormation : Derivation signature (.wellFormedContext context))
    {function : K1pRawTerm signature 0}
    {source target : K1pRawType signature 0}
    (typing : Derivation signature
      (.hasType .empty function (k1qClosedFunctionType source target))) :
    Derivation signature
      (.hasType context (k1qWeakenClosedTerm function scope)
        (.pi (k1qWeakenClosedType source scope)
          ((k1qWeakenClosedType target scope).rename
            (K1pRenaming.weaken scope)))) :=
  transportK1pDerivation
    (congrArg
      (K1pJudgment.hasType context (k1qWeakenClosedTerm function scope))
      (k1qWeakenClosedFunctionType source target scope))
    (k1qClosedTypingAt context contextFormation typing)

/-- Transport a closed dependent `Pi` typing into a received formed context.
The codomain is renamed with the lifted unique closed renaming, exactly as
calculated by the syntax action under its binder. -/
def k1qClosedPiTypingAt
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    (contextFormation : Derivation signature (.wellFormedContext context))
    {function : K1pRawTerm signature 0}
    {domain : K1pRawType signature 0}
    {codomain : K1pRawType signature 1}
    (typing : Derivation signature
      (.hasType .empty function (.pi domain codomain))) :
    Derivation signature
      (.hasType context (k1qWeakenClosedTerm function scope)
        (.pi (domain.rename (k1qClosedRenaming scope))
          (codomain.rename (k1qClosedRenaming scope).lift))) :=
  transportK1pDerivation
    (congrArg
      (K1pJudgment.hasType context (k1qWeakenClosedTerm function scope))
      (k1qWeakenClosedType_eq_rename (.pi domain codomain) scope))
    (k1qClosedTypingAt context contextFormation typing)

/-- Derived non-dependent application.  The result formation is transported
only along the proved weaken/instantiate equation. -/
def k1qNondependentApplication
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    {domain result : K1pRawType signature scope}
    {function argument : K1pRawTerm signature scope}
    (contextFormation : Derivation signature (.wellFormedContext context))
    (resultFormation : Derivation signature (.wellFormedType context result))
    (functionTyping : Derivation signature
      (.hasType context function
        (.pi domain (result.rename (K1pRenaming.weaken scope)))))
    (argumentTyping : Derivation signature (.hasType context argument domain)) :
    Derivation signature (.hasType context (.application function argument) result) :=
  let calculation :=
    K1pRawType.substitute_instantiate_after_weaken result argument
  let calculatedFormation : Derivation signature
      (.wellFormedType context
        ((result.rename (K1pRenaming.weaken scope)).instantiate argument)) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.wellFormedType context) calculation.symm)
      resultFormation
  let raw : Derivation signature
      (.hasType context (.application function argument)
        ((result.rename (K1pRenaming.weaken scope)).instantiate argument)) :=
    .apply
      (K1pChecking.acceptedRule signature
        (.application context domain
          (result.rename (K1pRenaming.weaken scope)) function argument))
      (.cons contextFormation
        (.cons calculatedFormation
          (.cons functionTyping (.cons argumentTyping .nil))))
  transportK1pDerivation
    (congrArg (K1pJudgment.hasType context (.application function argument))
      calculation)
    raw

/-- Derived dependent application.  Formation of the instantiated codomain is
obtained by inverting the exact received function typing and executing the
typed head substitution; no independently reconstructed codomain receipt is
accepted. -/
def k1qDependentApplication
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    {domain : K1pRawType signature scope}
    {codomain : K1pRawType signature (scope + 1)}
    {function argument : K1pRawTerm signature scope}
    (contextFormation : Derivation signature (.wellFormedContext context))
    (functionTyping : Derivation signature
      (.hasType context function (.pi domain codomain)))
    (argumentTyping : Derivation signature (.hasType context argument domain)) :
    Derivation signature
      (.hasType context (.application function argument)
        (codomain.instantiate argument)) :=
  let piFormation :=
    (k1pFormationInversion signature).typeOfTyping functionTyping
  let formationPremises := k1pPiFormationPremises piFormation
  let resultFormation := k1qInstantiateDerivation contextFormation
    formationPremises.1 argumentTyping
    (view := .typeFormation codomain) formationPremises.2
  .apply
    (K1pChecking.acceptedRule signature
      (.application context domain codomain function argument))
    (.cons contextFormation
      (.cons resultFormation (.cons functionTyping (.cons argumentTyping .nil))))

/-- One closed type weakened under a fresh binder remains the same closed
type after that binder is instantiated. -/
theorem k1qInstantiatedClosedWeakening
    {signature : K1pBindingSignature} {scope : Nat}
    (type : K1pRawType signature 0)
    (argument : K1pRawTerm signature scope) :
    ((k1qWeakenClosedType type 1).rename
      (k1qClosedRenaming scope).lift).instantiate argument =
        k1qWeakenClosedType type scope := by
  calc
    ((k1qWeakenClosedType type 1).rename
        (k1qClosedRenaming scope).lift).instantiate argument =
      (k1qWeakenClosedType type (scope + 1)).instantiate argument :=
        congrArg (fun body => body.instantiate argument)
          (k1qWeakenClosedType_rename type
            (k1qClosedRenaming scope).lift)
    _ = k1qWeakenClosedType type scope :=
      k1qWeakenClosedType_substitute type
        (K1pSubstitution.instantiate argument)

/-- Sequentially instantiating the two newest binders is exactly the primitive
two-place instantiation, in the declared de Bruijn order. -/
theorem k1qSequentialInstantiation
    {signature : K1pBindingSignature} {scope : Nat}
    (body : K1pRawType signature (scope + 2))
    (previous newest : K1pRawTerm signature scope) :
    (body.substitute (K1pSubstitution.instantiate previous).lift).instantiate
        newest =
      body.instantiateTwo previous newest := by
  unfold K1pRawType.instantiate K1pRawType.instantiateTwo
  exact
    (body.substitute_composition
      (K1pSubstitution.instantiate previous).lift
      (K1pSubstitution.instantiate newest)).trans
    (body.substitute_congr
      ((K1pSubstitution.instantiate previous).lift.compose
        (K1pSubstitution.instantiate newest))
      (K1pSubstitution.instantiateTwo previous newest)
      (fun index => by
        rcases index with ⟨position, bound⟩
        cases position with
        | zero => rfl
        | succ position =>
            cases position with
            | zero =>
                exact K1pRawTerm.substitute_instantiate_after_weaken
                  previous newest
            | succ position => rfl))

/-- Change only the domain annotation of a dependent function typing along
an exact structural equality. -/
def k1qTransportPiDomain
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {function : K1pRawTerm signature scope}
    {leftDomain rightDomain : K1pRawType signature scope}
    {codomain : K1pRawType signature (scope + 1)}
    (exact : leftDomain = rightDomain)
    (typing : K1pChecking.Derivation signature
      (.hasType context function (.pi leftDomain codomain))) :
    K1pChecking.Derivation signature
      (.hasType context function (.pi rightDomain codomain)) :=
  transportK1pDerivation
    (congrArg (K1pJudgment.hasType context function)
      (congrArg (fun domain => K1pRawType.pi domain codomain) exact))
    typing

private theorem k1qLeftAtThreeInstantiated
    {signature : K1pBindingSignature} {scope : Nat}
    (left right witness : K1pRawTerm signature scope) :
    K1pRawTerm.substitute (K1pSubstitution.instantiate witness)
      (K1pRawTerm.substitute (K1pSubstitution.instantiate right).lift
        (K1pRawTerm.substitute (K1pSubstitution.instantiate left).lift.lift
          (K1pRawTerm.rename (k1qClosedRenaming scope).lift.lift.lift
            (k1qLeftAtThree signature)))) = left := by
  unfold k1qLeftAtThree
  rw [K1pRawTerm.rename_variable]
  rw [K1pRawTerm.substitute_variable]
  change ((((left.rename (K1pRenaming.weaken scope)).rename
    (K1pRenaming.weaken (scope + 1))).substitute
      (K1pSubstitution.instantiate right).lift).substitute
        (K1pSubstitution.instantiate witness)) = left
  have removeMiddle :
      ((left.rename (K1pRenaming.weaken scope)).rename
        (K1pRenaming.weaken (scope + 1))).substitute
          (K1pSubstitution.instantiate right).lift =
        left.rename (K1pRenaming.weaken scope) := by
    calc
      _ = (left.rename ((K1pRenaming.weaken scope).compose
            (K1pRenaming.weaken (scope + 1)))).substitute
              (K1pSubstitution.instantiate right).lift :=
          congrArg (fun term => term.substitute
            (K1pSubstitution.instantiate right).lift)
            (left.rename_composition (K1pRenaming.weaken scope)
              (K1pRenaming.weaken (scope + 1)))
      _ = left.substitute (K1pSubstitution.precomposeRenaming
            ((K1pRenaming.weaken scope).compose
              (K1pRenaming.weaken (scope + 1)))
            (K1pSubstitution.instantiate right).lift) :=
          left.substitute_afterRenaming _ _
      _ = left.substitute
            (K1pRenaming.weaken scope).toSubstitution :=
          left.substitute_congr _ _ (fun index => by
            rcases index with ⟨position, bound⟩
            rfl)
      _ = left.rename (K1pRenaming.weaken scope) :=
          left.substitute_ofRenaming (K1pRenaming.weaken scope)
  rw [removeMiddle]
  rw [K1pRawTerm.substitute_instantiate_after_weaken]

private theorem k1qRightAtThreeInstantiated
    {signature : K1pBindingSignature} {scope : Nat}
    (left right witness : K1pRawTerm signature scope) :
    K1pRawTerm.substitute (K1pSubstitution.instantiate witness)
      (K1pRawTerm.substitute (K1pSubstitution.instantiate right).lift
        (K1pRawTerm.substitute (K1pSubstitution.instantiate left).lift.lift
          (K1pRawTerm.rename (k1qClosedRenaming scope).lift.lift.lift
            (k1qRightAtThree signature)))) = right := by
  unfold k1qRightAtThree
  rw [K1pRawTerm.rename_variable]
  rw [K1pRawTerm.substitute_variable]
  change ((right.rename (K1pRenaming.weaken scope)).substitute
    (K1pSubstitution.instantiate witness)) = right
  rw [K1pRawTerm.substitute_instantiate_after_weaken]

/-- A type depending on two retained head variables is unaffected by a third
proof binder once that binder is instantiated; the two received terms are
substituted in their declared order. -/
theorem k1qWidenedTernaryResult
    {signature : K1pBindingSignature} {scope : Nat}
    (body : K1pRawType signature (scope + 2))
    (left right proof : K1pRawTerm signature scope) :
    (((body.rename (K1pRenaming.weaken (scope + 2))).substitute
      (K1pSubstitution.instantiate left).lift.lift).substitute
        (K1pSubstitution.instantiate right).lift).instantiate proof =
      body.instantiateTwo left right := by
  unfold K1pRawType.instantiate K1pRawType.instantiateTwo
  let first := (K1pSubstitution.instantiate left).lift.lift
  let second := (K1pSubstitution.instantiate right).lift
  let third := K1pSubstitution.instantiate proof
  calc
    _ = ((body.rename (K1pRenaming.weaken (scope + 2))).substitute
          (first.compose second)).substitute third :=
      congrArg (fun type => type.substitute third)
        ((body.rename (K1pRenaming.weaken (scope + 2))).substitute_composition
          first second)
    _ = (body.rename (K1pRenaming.weaken (scope + 2))).substitute
          ((first.compose second).compose third) :=
      (body.rename (K1pRenaming.weaken (scope + 2))).substitute_composition
        _ _
    _ = body.substitute (K1pSubstitution.precomposeRenaming
          (K1pRenaming.weaken (scope + 2))
          ((first.compose second).compose third)) :=
      body.substitute_afterRenaming _ _
    _ = body.substitute (K1pSubstitution.instantiateTwo left right) :=
      body.substitute_congr _ _ (fun index => by
        rcases index with ⟨position, bound⟩
        cases position with
        | zero =>
            change K1pRawTerm.substitute third
              (K1pRawTerm.substitute second
                (K1pRawTerm.substitute first
                  (K1pRawTerm.variable
                    (K1pRenaming.weaken (scope + 2) ⟨0, bound⟩)))) = right
            have termExact :
                K1pRawTerm.variable
                    (K1pRenaming.weaken (scope + 2) ⟨0, bound⟩) =
                  (k1qRightAtThree signature).rename
                    (k1qClosedRenaming scope).lift.lift.lift := by
              unfold k1qRightAtThree
              rw [K1pRawTerm.rename_variable]
              apply congrArg K1pRawTerm.variable
              apply Fin.ext
              rfl
            rw [termExact]
            exact k1qRightAtThreeInstantiated left right proof
        | succ position =>
            cases position with
            | zero =>
                change K1pRawTerm.substitute third
                  (K1pRawTerm.substitute second
                    (K1pRawTerm.substitute first
                      (K1pRawTerm.variable
                        (K1pRenaming.weaken (scope + 2) ⟨1, bound⟩)))) = left
                have termExact :
                    K1pRawTerm.variable
                        (K1pRenaming.weaken (scope + 2) ⟨1, bound⟩) =
                      (k1qLeftAtThree signature).rename
                        (k1qClosedRenaming scope).lift.lift.lift := by
                  unfold k1qLeftAtThree
                  rw [K1pRawTerm.rename_variable]
                  apply congrArg K1pRawTerm.variable
                  apply Fin.ext
                  rfl
                rw [termExact]
                exact k1qLeftAtThreeInstantiated left right proof
            | succ position =>
                dsimp [K1pSubstitution.precomposeRenaming,
                  K1pSubstitution.compose, first, second, third,
                  K1pRenaming.weaken, K1pSubstitution.lift]
                let old : Fin scope := ⟨position,
                  Nat.lt_of_succ_lt_succ
                    (Nat.lt_of_succ_lt_succ bound)⟩
                change K1pRawTerm.variable old = K1pRawTerm.variable old
                rfl)

/-- Term-level counterpart of `k1qWidenedTernaryResult`. -/
theorem k1qWidenedTernaryTermResult
    {signature : K1pBindingSignature} {scope : Nat}
    (body : K1pRawTerm signature (scope + 2))
    (left right proof : K1pRawTerm signature scope) :
    (((body.rename (K1pRenaming.weaken (scope + 2))).substitute
      (K1pSubstitution.instantiate left).lift.lift).substitute
        (K1pSubstitution.instantiate right).lift).instantiate proof =
      body.substitute (K1pSubstitution.instantiateTwo left right) := by
  unfold K1pRawTerm.instantiate
  let first := (K1pSubstitution.instantiate left).lift.lift
  let second := (K1pSubstitution.instantiate right).lift
  let third := K1pSubstitution.instantiate proof
  calc
    _ = ((body.rename (K1pRenaming.weaken (scope + 2))).substitute
          (first.compose second)).substitute third :=
      congrArg (fun term => term.substitute third)
        ((body.rename (K1pRenaming.weaken (scope + 2))).substitute_composition
          first second)
    _ = (body.rename (K1pRenaming.weaken (scope + 2))).substitute
          ((first.compose second).compose third) :=
      (body.rename (K1pRenaming.weaken (scope + 2))).substitute_composition
        _ _
    _ = body.substitute (K1pSubstitution.precomposeRenaming
          (K1pRenaming.weaken (scope + 2))
          ((first.compose second).compose third)) :=
      body.substitute_afterRenaming _ _
    _ = body.substitute (K1pSubstitution.instantiateTwo left right) :=
      body.substitute_congr _ _ (fun index => by
        rcases index with ⟨position, bound⟩
        cases position with
        | zero =>
            change K1pRawTerm.substitute third
              (K1pRawTerm.substitute second
                (K1pRawTerm.substitute first
                  (K1pRawTerm.variable
                    (K1pRenaming.weaken (scope + 2) ⟨0, bound⟩)))) = right
            have termExact :
                K1pRawTerm.variable
                    (K1pRenaming.weaken (scope + 2) ⟨0, bound⟩) =
                  (k1qRightAtThree signature).rename
                    (k1qClosedRenaming scope).lift.lift.lift := by
              unfold k1qRightAtThree
              rw [K1pRawTerm.rename_variable]
              apply congrArg K1pRawTerm.variable
              apply Fin.ext
              rfl
            rw [termExact]
            exact k1qRightAtThreeInstantiated left right proof
        | succ position =>
            cases position with
            | zero =>
                change K1pRawTerm.substitute third
                  (K1pRawTerm.substitute second
                    (K1pRawTerm.substitute first
                      (K1pRawTerm.variable
                        (K1pRenaming.weaken (scope + 2) ⟨1, bound⟩)))) = left
                have termExact :
                    K1pRawTerm.variable
                        (K1pRenaming.weaken (scope + 2) ⟨1, bound⟩) =
                      (k1qLeftAtThree signature).rename
                        (k1qClosedRenaming scope).lift.lift.lift := by
                  unfold k1qLeftAtThree
                  rw [K1pRawTerm.rename_variable]
                  apply congrArg K1pRawTerm.variable
                  apply Fin.ext
                  rfl
                rw [termExact]
                exact k1qLeftAtThreeInstantiated left right proof
            | succ position =>
                dsimp [K1pSubstitution.precomposeRenaming,
                  K1pSubstitution.compose, first, second, third,
                  K1pRenaming.weaken, K1pSubstitution.lift]
                let old : Fin scope := ⟨position,
                  Nat.lt_of_succ_lt_succ
                    (Nat.lt_of_succ_lt_succ bound)⟩
                change K1pRawTerm.variable old = K1pRawTerm.variable old
                rfl)

theorem k1qTypeInstantiateTwoAfterWeakenTwo
    {signature : K1pBindingSignature} {scope : Nat}
    (type : K1pRawType signature scope)
    (left right : K1pRawTerm signature scope) :
    ((type.rename (K1pRenaming.weaken scope)).rename
      (K1pRenaming.weaken (scope + 1))).instantiateTwo left right = type := by
  unfold K1pRawType.instantiateTwo
  exact
    (congrArg
      (fun current => current.substitute
        (K1pSubstitution.instantiateTwo left right))
      (type.rename_composition (K1pRenaming.weaken scope)
        (K1pRenaming.weaken (scope + 1)))).trans
    ((type.substitute_afterRenaming
      ((K1pRenaming.weaken scope).compose
        (K1pRenaming.weaken (scope + 1)))
      (K1pSubstitution.instantiateTwo left right)).trans
    ((type.substitute_congr
      (K1pSubstitution.precomposeRenaming
        ((K1pRenaming.weaken scope).compose
          (K1pRenaming.weaken (scope + 1)))
        (K1pSubstitution.instantiateTwo left right))
      (K1pSubstitution.identity signature scope)
      (K1pSubstitution.instantiateTwo_after_weakenTwo left right)).trans
    type.substitute_identity))

theorem k1qTripleLiftTypeResult
    {signature : K1pBindingSignature} {scope : Nat}
    (type : K1pRawType signature scope)
    (left right proof : K1pRawTerm signature scope) :
    let lifted := ((type.rename (K1pRenaming.weaken scope)).rename
      (K1pRenaming.weaken (scope + 1))).rename
        (K1pRenaming.weaken (scope + 2))
    ((lifted.substitute
      (K1pSubstitution.instantiate left).lift.lift).substitute
        (K1pSubstitution.instantiate right).lift).instantiate proof =
      type :=
  (k1qWidenedTernaryResult
    ((type.rename (K1pRenaming.weaken scope)).rename
      (K1pRenaming.weaken (scope + 1))) left right proof).trans
  (k1qTypeInstantiateTwoAfterWeakenTwo type left right)

theorem k1qTripleLiftTermResult
    {signature : K1pBindingSignature} {scope : Nat}
    (term : K1pRawTerm signature scope)
    (left right proof : K1pRawTerm signature scope) :
    let lifted := ((term.rename (K1pRenaming.weaken scope)).rename
      (K1pRenaming.weaken (scope + 1))).rename
        (K1pRenaming.weaken (scope + 2))
    ((lifted.substitute
      (K1pSubstitution.instantiate left).lift.lift).substitute
        (K1pSubstitution.instantiate right).lift).instantiate proof =
      term :=
  (k1qWidenedTernaryTermResult
    ((term.rename (K1pRenaming.weaken scope)).rename
      (K1pRenaming.weaken (scope + 1))) left right proof).trans
  (K1pRawTerm.substitute_instantiateTwo_after_weakenTwo
    term left right)

/-- The calculated codomain of the retained correction law after its three
received arguments is exactly equality of the two executed normal forms. -/
theorem k1qRelatedNormalizesResultExact
    {signature : K1pBindingSignature} {scope : Nat}
    (normal : K1pRawType signature 0)
    (normalize : K1pRawTerm signature 0)
    (left right witness : K1pRawTerm signature scope) :
    let body : K1pRawType signature 3 :=
      .identity
        (k1qWeakenClosedType normal 3)
        (.application (k1qWeakenClosedTerm normalize 3)
          (k1qLeftAtThree signature))
        (.application (k1qWeakenClosedTerm normalize 3)
          (k1qRightAtThree signature))
    (((body.rename (k1qClosedRenaming scope).lift.lift.lift).substitute
        (K1pSubstitution.instantiate left).lift.lift).substitute
          (K1pSubstitution.instantiate right).lift).instantiate witness =
      .identity (k1qWeakenClosedType normal scope)
        (.application (k1qWeakenClosedTerm normalize scope) left)
        (.application (k1qWeakenClosedTerm normalize scope) right) := by
  simp only [K1pRawType.rename, K1pRawTerm.rename,
    K1pRawType.substitute, K1pRawTerm.substitute,
    K1pRawType.instantiate,
    k1qWeakenClosedType_rename, k1qWeakenClosedTerm_rename,
    k1qWeakenClosedType_substitute, k1qWeakenClosedTerm_substitute]
  rw [k1qLeftAtThreeInstantiated left right witness]
  rw [k1qRightAtThreeInstantiated left right witness]

private theorem k1qHeadAtOneInstantiated
    {signature : K1pBindingSignature} {scope : Nat}
    (value : K1pRawTerm signature scope) :
    ((K1pRawTerm.variable
      ⟨0, Nat.zero_lt_succ 0⟩ : K1pRawTerm signature 1).rename
        (k1qClosedRenaming scope).lift).instantiate value = value := by
  unfold K1pRawTerm.instantiate
  rw [K1pRawTerm.rename_variable]
  rw [K1pRawTerm.substitute_variable]
  rfl

/-- The retained right-inverse law, after one received normal form, has the
exact internal identity type needed by the calculated beta witness. -/
theorem k1qRepresentativeNormalizesResultExact
    {signature : K1pBindingSignature} {scope : Nat}
    (normal : K1pRawType signature 0)
    (normalize representative : K1pRawTerm signature 0)
    (value : K1pRawTerm signature scope) :
    let head : K1pRawTerm signature 1 :=
      .variable ⟨0, Nat.zero_lt_succ 0⟩
    let body : K1pRawType signature 1 :=
      .identity (k1qWeakenClosedType normal 1)
        (.application (k1qWeakenClosedTerm normalize 1)
          (.application (k1qWeakenClosedTerm representative 1) head))
        head
    (body.rename (k1qClosedRenaming scope).lift).instantiate value =
      .identity (k1qWeakenClosedType normal scope)
        (.application (k1qWeakenClosedTerm normalize scope)
          (.application (k1qWeakenClosedTerm representative scope) value))
        value := by
  simp only [K1pRawType.rename, K1pRawTerm.rename,
    K1pRawType.substitute, K1pRawTerm.substitute,
    K1pRawType.instantiate,
    k1qWeakenClosedType_rename, k1qWeakenClosedTerm_rename,
    k1qWeakenClosedType_substitute, k1qWeakenClosedTerm_substitute]
  have headExact :
      K1pSubstitution.instantiate value
        ((k1qClosedRenaming scope).lift
          ⟨0, Nat.zero_lt_succ 0⟩) = value := by
    rfl
  rw [headExact]

private theorem k1qLeftAtTwoInstantiated
    {signature : K1pBindingSignature} {scope : Nat}
    (left right : K1pRawTerm signature scope) :
    K1pRawTerm.substitute (K1pSubstitution.instantiate right)
      (((k1qLeftAtTwo signature).rename
        (k1qClosedRenaming scope).lift.lift).substitute
          (K1pSubstitution.instantiate left).lift) = left := by
  unfold k1qLeftAtTwo
  rw [K1pRawTerm.rename_variable]
  rw [K1pRawTerm.substitute_variable]
  change (left.rename (K1pRenaming.weaken scope)).substitute
    (K1pSubstitution.instantiate right) = left
  rw [K1pRawTerm.substitute_instantiate_after_weaken]

private theorem k1qRightAtTwoInstantiated
    {signature : K1pBindingSignature} {scope : Nat}
    (left right : K1pRawTerm signature scope) :
    K1pRawTerm.substitute (K1pSubstitution.instantiate right)
      (((k1qRightAtTwo signature).rename
        (k1qClosedRenaming scope).lift.lift).substitute
          (K1pSubstitution.instantiate left).lift) = right := by
  unfold k1qRightAtTwo
  rw [K1pRawTerm.rename_variable]
  rw [K1pRawTerm.substitute_variable]
  rfl

/-- The third domain of the retained completeness law is exactly equality of
the normal forms of the two received source terms. -/
theorem k1qSameNormalRelatesDomainExact
    {signature : K1pBindingSignature} {scope : Nat}
    (normal : K1pRawType signature 0)
    (normalize : K1pRawTerm signature 0)
    (left right : K1pRawTerm signature scope) :
    let body : K1pRawType signature 2 :=
      .identity (k1qWeakenClosedType normal 2)
        (.application (k1qWeakenClosedTerm normalize 2)
          (k1qLeftAtTwo signature))
        (.application (k1qWeakenClosedTerm normalize 2)
          (k1qRightAtTwo signature))
    ((body.rename (k1qClosedRenaming scope).lift.lift).substitute
      (K1pSubstitution.instantiate left).lift).instantiate right =
      .identity (k1qWeakenClosedType normal scope)
        (.application (k1qWeakenClosedTerm normalize scope) left)
        (.application (k1qWeakenClosedTerm normalize scope) right) := by
  simp only [K1pRawType.rename, K1pRawTerm.rename,
    K1pRawType.substitute, K1pRawTerm.substitute,
    K1pRawType.instantiate,
    k1qWeakenClosedType_rename, k1qWeakenClosedTerm_rename,
    k1qWeakenClosedType_substitute, k1qWeakenClosedTerm_substitute]
  rw [k1qLeftAtTwoInstantiated left right]
  rw [k1qRightAtTwoInstantiated left right]

/-- The result of the retained completeness law is the selected relation
instantiated at the two received endpoints; its proof argument is absent from
that result by construction. -/
theorem k1qSameNormalRelatesResultExact
    {signature : K1pBindingSignature} {scope : Nat}
    (related : K1pRawType signature 2)
    (left right proof : K1pRawTerm signature scope) :
    (((((related.rename (K1pRenaming.weaken 2)).rename
      (k1qClosedRenaming scope).lift.lift.lift).substitute
        (K1pSubstitution.instantiate left).lift.lift).substitute
          (K1pSubstitution.instantiate right).lift).instantiate proof) =
      (related.rename (k1qClosedRenaming scope).lift.lift).instantiateTwo
        left right := by
  have widenedExact :
      (related.rename (K1pRenaming.weaken 2)).rename
          (k1qClosedRenaming scope).lift.lift.lift =
        (related.rename (k1qClosedRenaming scope).lift.lift).rename
          (K1pRenaming.weaken (scope + 2)) :=
    related.rename_weaken_naturality
      (k1qClosedRenaming scope).lift.lift
  exact
    (congrArg
      (fun widened =>
        (((widened.substitute
          (K1pSubstitution.instantiate left).lift.lift).substitute
            (K1pSubstitution.instantiate right).lift).instantiate proof))
      widenedExact).trans
    (k1qWidenedTernaryResult
      (related.rename (k1qClosedRenaming scope).lift.lift)
      left right proof)

/-- After the three arguments of a relation-respect witness are supplied,
its calculated result is exactly the identity between the two mapped
endpoints. -/
theorem k1qRespectsResultExact
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (result : K1qRawType signature scope)
    (map : K1qRawTerm signature scope)
    (left right proof : K1pRawTerm base.signature scope) :
    let body := eraseK1qType signature
      (.identity (k1qLiftTypeThree result)
        (.application (k1qLiftTermThree map)
          (k1qLeftUnderRelation signature scope))
        (.application (k1qLiftTermThree map)
          (k1qRightUnderRelation signature scope)))
    (((body.substitute
      (K1pSubstitution.instantiate left).lift.lift).substitute
        (K1pSubstitution.instantiate right).lift).instantiate proof =
      .identity (eraseK1qType signature result)
        (.application (eraseK1qTerm signature map) left)
        (.application (eraseK1qTerm signature map) right)) := by
  have resultExact := k1qTripleLiftTypeResult
    (eraseK1qType signature result) left right proof
  have mapExact := k1qTripleLiftTermResult
    (eraseK1qTerm signature map) left right proof
  unfold K1pRawType.instantiate at resultExact
  unfold K1pRawTerm.instantiate at mapExact
  dsimp at resultExact mapExact
  simp only [eraseK1qType, eraseK1qTerm, k1qLiftTypeThree,
    k1qLiftTermThree, k1qLiftType, k1qLiftTerm]
  rw [eraseK1qType_rename, eraseK1qType_rename, eraseK1qType_rename]
  rw [eraseK1qTerm_rename, eraseK1qTerm_rename, eraseK1qTerm_rename]
  rw [eraseK1qLeftUnderRelation, eraseK1qRightUnderRelation]
  simp only [K1pRawType.substitute, K1pRawTerm.substitute,
    K1pRawType.instantiate]
  unfold K1qRenaming.weaken
  unfold K1pRenaming.weaken at resultExact mapExact
  rw [resultExact]
  rw [mapExact]
  rw [k1qLeftAtThreeInstantiated]
  rw [k1qRightAtThreeInstantiated]

/-- Applying the calculated commutation body to one source term produces the
exact identity between the candidate on its normal form and the source map. -/
theorem k1qFactorizationCommutesResultExact
    {signature : K1pBindingSignature} {scope : Nat}
    (result : K1pRawType signature scope)
    (map candidate normalize source : K1pRawTerm signature scope) :
    let sourceValue : K1pRawTerm signature (scope + 1) :=
      .variable ⟨0, Nat.zero_lt_succ scope⟩
    let body : K1pRawType signature (scope + 1) :=
      .identity (result.rename (K1pRenaming.weaken scope))
        (.application (candidate.rename (K1pRenaming.weaken scope))
          (.application (normalize.rename (K1pRenaming.weaken scope))
            sourceValue))
        (.application (map.rename (K1pRenaming.weaken scope)) sourceValue)
    body.instantiate source =
      .identity result
        (.application candidate (.application normalize source))
        (.application map source) := by
  simp only [K1pRawType.instantiate, K1pRawType.substitute,
    K1pRawTerm.substitute]
  rw [K1pRawType.substitute_instantiate_after_weaken]
  rw [K1pRawTerm.substitute_instantiate_after_weaken]
  rw [K1pRawTerm.substitute_instantiate_after_weaken]
  rw [K1pRawTerm.substitute_instantiate_after_weaken]
  rfl

/-- Instantiated source formation retained by one quotient presentation. -/
def k1qPresentationSourceFormationAt
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (context : K1pContext base.signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (.wellFormedContext context)) :
    K1pChecking.Derivation base.signature
      (.wellFormedType context
        (k1qWeakenClosedType (signature.presentation symbol).source scope)) :=
  k1qClosedTypeFormationAt context contextFormation
    (signature.presentation symbol).sourceFormation

/-- Instantiated normal-form formation retained by one quotient
presentation. -/
def k1qPresentationNormalFormationAt
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (context : K1pContext base.signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (.wellFormedContext context)) :
    K1pChecking.Derivation base.signature
      (.wellFormedType context
        (k1qWeakenClosedType (signature.presentation symbol).normal scope)) :=
  k1qClosedTypeFormationAt context contextFormation
    (signature.presentation symbol).normalFormation

/-- Instantiated normalizer typing retained by one quotient presentation. -/
def k1qPresentationNormalizeTypingAt
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (context : K1pContext base.signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (.wellFormedContext context)) :
    K1pChecking.Derivation base.signature
      (.hasType context
        (k1qWeakenClosedTerm (signature.presentation symbol).normalize scope)
        (.pi
          (k1qWeakenClosedType (signature.presentation symbol).source scope)
          ((k1qWeakenClosedType
            (signature.presentation symbol).normal scope).rename
            (K1pRenaming.weaken scope)))) :=
  k1qClosedFunctionTypingAt context contextFormation
    (signature.presentation symbol).normalizeTyping

/-- Instantiated representative typing retained by one quotient
presentation. -/
def k1qPresentationRepresentativeTypingAt
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (context : K1pContext base.signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (.wellFormedContext context)) :
    K1pChecking.Derivation base.signature
      (.hasType context
        (k1qWeakenClosedTerm
          (signature.presentation symbol).representative scope)
        (.pi
          (k1qWeakenClosedType (signature.presentation symbol).normal scope)
          ((k1qWeakenClosedType
            (signature.presentation symbol).source scope).rename
            (K1pRenaming.weaken scope)))) :=
  k1qClosedFunctionTypingAt context contextFormation
    (signature.presentation symbol).representativeTyping

/-- Base reflexivity rule applied to one exact typing receipt. -/
def k1qTermReflexivity
    {signature : K1pBindingSignature} {scope : Nat}
    {context : K1pContext signature scope}
    {term : K1pRawTerm signature scope}
    {type : K1pRawType signature scope}
    (typing : K1pChecking.Derivation signature
      (.hasType context term type)) :
    K1pChecking.Derivation signature (.equalTerm context term term type) :=
  .apply
    (K1pChecking.acceptedRule signature
      (.termReflexivity context term type))
    (.cons typing .nil)

/-- Congruence for the argument of a non-dependent function, with every
endpoint typing supplied explicitly. -/
def k1qNondependentApplicationArgumentCongruence
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    {domain result : K1pRawType signature scope}
    {function left right : K1pRawTerm signature scope}
    (leftApplicationTyping : K1pChecking.Derivation signature
      (.hasType context (.application function left) result))
    (rightApplicationTyping : K1pChecking.Derivation signature
      (.hasType context (.application function right) result))
    (functionTyping : K1pChecking.Derivation signature
      (.hasType context function
        (.pi domain (result.rename (K1pRenaming.weaken scope)))))
    (argumentEquality : K1pChecking.Derivation signature
      (.equalTerm context left right domain)) :
    K1pChecking.Derivation signature
      (.equalTerm context (.application function left)
        (.application function right) result) :=
  .apply
    (K1pChecking.acceptedRule signature
      (.nondependentApplicationArgumentCongruence
        context domain result function left right))
    (.cons leftApplicationTyping
      (.cons rightApplicationTyping
        (.cons functionTyping (.cons argumentEquality .nil))))

/-- Structural erasure of the 60 common rule codes.  Quotient-specific rules
return `none` and are realized by the explicit functions below. -/
def eraseK1qBaseRuleCode
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    K1qRuleCode signature → Option (K1pRuleCode base.signature)
  | .contextEmpty => some .contextEmpty
  | .contextExtend context type => some (.contextExtend
      (eraseK1qContext signature context) (eraseK1qType signature type))
  | .typeEmpty context => some (.typeEmpty (eraseK1qContext signature context))
  | .typeUnit context => some (.typeUnit (eraseK1qContext signature context))
  | .typePi context domain codomain => some (.typePi
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain))
  | .typeSigma context domain codomain => some (.typeSigma
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain))
  | .typeSum context left right => some (.typeSum
      (eraseK1qContext signature context) (eraseK1qType signature left)
      (eraseK1qType signature right))
  | .typeIdentity context type left right => some (.typeIdentity
      (eraseK1qContext signature context) (eraseK1qType signature type)
      (eraseK1qTerm signature left) (eraseK1qTerm signature right))
  | .typeRelation context symbol arguments => some (.typeRelation
      (eraseK1qContext signature context) symbol
      (eraseK1qRelationArguments signature arguments))
  | .polynomialConstant context type => some (.polynomialConstant
      (eraseK1qContext signature context) (eraseK1qType signature type))
  | .polynomialRecursive context => some (.polynomialRecursive
      (eraseK1qContext signature context))
  | .polynomialSum context left right => some (.polynomialSum
      (eraseK1qContext signature context) (eraseK1qPolynomial signature left)
      (eraseK1qPolynomial signature right))
  | .polynomialProduct context domain body => some (.polynomialProduct
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qPolynomial signature body))
  | .typeW context code => some (.typeW
      (eraseK1qContext signature context) (eraseK1qPolynomial signature code))
  | .variable context index => some (.variable
      (eraseK1qContext signature context) index)
  | .emptyElim context result absurd => some (.emptyElim
      (eraseK1qContext signature context) (eraseK1qType signature result)
      (eraseK1qTerm signature absurd))
  | .unitIntro context => some (.unitIntro (eraseK1qContext signature context))
  | .unitElim context result case scrutinee => some (.unitElim
      (eraseK1qContext signature context) (eraseK1qType signature result)
      (eraseK1qTerm signature case) (eraseK1qTerm signature scrutinee))
  | .abstraction context domain codomain body => some (.abstraction
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain) (eraseK1qTerm signature body))
  | .application context domain codomain function argument => some (.application
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain) (eraseK1qTerm signature function)
      (eraseK1qTerm signature argument))
  | .sigmaPair context domain codomain first second => some (.sigmaPair
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain) (eraseK1qTerm signature first)
      (eraseK1qTerm signature second))
  | .sigmaFirst context domain codomain pair => some (.sigmaFirst
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain) (eraseK1qTerm signature pair))
  | .sigmaSecond context domain codomain pair => some (.sigmaSecond
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain) (eraseK1qTerm signature pair))
  | .sumLeft context left right value => some (.sumLeft
      (eraseK1qContext signature context) (eraseK1qType signature left)
      (eraseK1qType signature right) (eraseK1qTerm signature value))
  | .sumRight context left right value => some (.sumRight
      (eraseK1qContext signature context) (eraseK1qType signature left)
      (eraseK1qType signature right) (eraseK1qTerm signature value))
  | .sumElim context left right result scrutinee leftCase rightCase =>
      some (.sumElim (eraseK1qContext signature context)
        (eraseK1qType signature left) (eraseK1qType signature right)
        (eraseK1qType signature result) (eraseK1qTerm signature scrutinee)
        (eraseK1qTerm signature leftCase) (eraseK1qTerm signature rightCase))
  | .refl context type value => some (.refl
      (eraseK1qContext signature context) (eraseK1qType signature type)
      (eraseK1qTerm signature value))
  | .identityElim context type left right proof motive reflexiveCase =>
      some (.identityElim (eraseK1qContext signature context)
        (eraseK1qType signature type) (eraseK1qTerm signature left)
        (eraseK1qTerm signature right) (eraseK1qTerm signature proof)
        (eraseK1qType signature motive)
        (eraseK1qTerm signature reflexiveCase))
  | .wSup context code layer => some (.wSup
      (eraseK1qContext signature context) (eraseK1qPolynomial signature code)
      (eraseK1qTerm signature layer))
  | .polynomialMap context code source target function layer =>
      some (.polynomialMap (eraseK1qContext signature context)
        (eraseK1qPolynomial signature code) (eraseK1qType signature source)
        (eraseK1qType signature target) (eraseK1qTerm signature function)
        (eraseK1qTerm signature layer))
  | .wRec context code result step tree => some (.wRec
      (eraseK1qContext signature context) (eraseK1qPolynomial signature code)
      (eraseK1qType signature result) (eraseK1qTerm signature step)
      (eraseK1qTerm signature tree))
  | .typeReflexivity context type => some (.typeReflexivity
      (eraseK1qContext signature context) (eraseK1qType signature type))
  | .typeSymmetry context left right => some (.typeSymmetry
      (eraseK1qContext signature context) (eraseK1qType signature left)
      (eraseK1qType signature right))
  | .typeTransitivity context left middle right => some (.typeTransitivity
      (eraseK1qContext signature context) (eraseK1qType signature left)
      (eraseK1qType signature middle) (eraseK1qType signature right))
  | .termReflexivity context term type => some (.termReflexivity
      (eraseK1qContext signature context) (eraseK1qTerm signature term)
      (eraseK1qType signature type))
  | .termSymmetry context left right type => some (.termSymmetry
      (eraseK1qContext signature context) (eraseK1qTerm signature left)
      (eraseK1qTerm signature right) (eraseK1qType signature type))
  | .termTransitivity context left middle right type => some (.termTransitivity
      (eraseK1qContext signature context) (eraseK1qTerm signature left)
      (eraseK1qTerm signature middle) (eraseK1qTerm signature right)
      (eraseK1qType signature type))
  | .conversion context term source target => some (.conversion
      (eraseK1qContext signature context) (eraseK1qTerm signature term)
      (eraseK1qType signature source) (eraseK1qType signature target))
  | .typeSigmaCongruence context domain left right =>
      some (.typeSigmaCongruence (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qType signature left)
        (eraseK1qType signature right))
  | .sigmaPairCongruence context domain codomain first left right =>
      some (.sigmaPairCongruence (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qType signature codomain)
        (eraseK1qTerm signature first) (eraseK1qTerm signature left)
        (eraseK1qTerm signature right))
  | .typePiCongruence context domain left right =>
      some (.typePiCongruence (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qType signature left)
        (eraseK1qType signature right))
  | .piAbstractionCongruence context domain left right codomain =>
      some (.piAbstractionCongruence (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qTerm signature left)
        (eraseK1qTerm signature right) (eraseK1qType signature codomain))
  | .piApplicationCongruence context left right argument domain codomain =>
      some (.piApplicationCongruence (eraseK1qContext signature context)
        (eraseK1qTerm signature left) (eraseK1qTerm signature right)
        (eraseK1qTerm signature argument) (eraseK1qType signature domain)
        (eraseK1qType signature codomain))
  | .sumLeftCongruence context leftType rightType left right =>
      some (.sumLeftCongruence (eraseK1qContext signature context)
        (eraseK1qType signature leftType) (eraseK1qType signature rightType)
        (eraseK1qTerm signature left) (eraseK1qTerm signature right))
  | .sumRightCongruence context leftType rightType left right =>
      some (.sumRightCongruence (eraseK1qContext signature context)
        (eraseK1qType signature leftType) (eraseK1qType signature rightType)
        (eraseK1qTerm signature left) (eraseK1qTerm signature right))
  | .nondependentApplicationArgumentCongruence
      context domain result function left right =>
      some (.nondependentApplicationArgumentCongruence
        (eraseK1qContext signature context) (eraseK1qType signature domain)
        (eraseK1qType signature result) (eraseK1qTerm signature function)
        (eraseK1qTerm signature left) (eraseK1qTerm signature right))
  | .betaUnit context result case => some (.betaUnit
      (eraseK1qContext signature context) (eraseK1qType signature result)
      (eraseK1qTerm signature case))
  | .betaPi context domain codomain body argument => some (.betaPi
      (eraseK1qContext signature context) (eraseK1qType signature domain)
      (eraseK1qType signature codomain) (eraseK1qTerm signature body)
      (eraseK1qTerm signature argument))
  | .betaPiTypedEndpoints context domain codomain body argument =>
      some (.betaPiTypedEndpoints (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qType signature codomain)
        (eraseK1qTerm signature body) (eraseK1qTerm signature argument))
  | .betaSigmaFirst context domain codomain first second =>
      some (.betaSigmaFirst (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qType signature codomain)
        (eraseK1qTerm signature first) (eraseK1qTerm signature second))
  | .betaSigmaSecond context domain codomain first second =>
      some (.betaSigmaSecond (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qType signature codomain)
        (eraseK1qTerm signature first) (eraseK1qTerm signature second))
  | .betaSumLeft context left right result leftCase rightCase value =>
      some (.betaSumLeft (eraseK1qContext signature context)
        (eraseK1qType signature left) (eraseK1qType signature right)
        (eraseK1qType signature result) (eraseK1qTerm signature leftCase)
        (eraseK1qTerm signature rightCase) (eraseK1qTerm signature value))
  | .betaSumRight context left right result leftCase rightCase value =>
      some (.betaSumRight (eraseK1qContext signature context)
        (eraseK1qType signature left) (eraseK1qType signature right)
        (eraseK1qType signature result) (eraseK1qTerm signature leftCase)
        (eraseK1qTerm signature rightCase) (eraseK1qTerm signature value))
  | .betaIdentity context type value motive reflexiveCase =>
      some (.betaIdentity (eraseK1qContext signature context)
        (eraseK1qType signature type) (eraseK1qTerm signature value)
        (eraseK1qType signature motive)
        (eraseK1qTerm signature reflexiveCase))
  | .betaW context code result step layer => some (.betaW
      (eraseK1qContext signature context) (eraseK1qPolynomial signature code)
      (eraseK1qType signature result) (eraseK1qTerm signature step)
      (eraseK1qTerm signature layer))
  | .betaPolynomialMapConstant context constant source target function layer =>
      some (.betaPolynomialMapConstant (eraseK1qContext signature context)
        (eraseK1qType signature constant) (eraseK1qType signature source)
        (eraseK1qType signature target) (eraseK1qTerm signature function)
        (eraseK1qTerm signature layer))
  | .betaPolynomialMapRecursive context source target function layer =>
      some (.betaPolynomialMapRecursive (eraseK1qContext signature context)
        (eraseK1qType signature source) (eraseK1qType signature target)
        (eraseK1qTerm signature function) (eraseK1qTerm signature layer))
  | .betaPolynomialMapSumLeft
      context left right source target function layer =>
      some (.betaPolynomialMapSumLeft (eraseK1qContext signature context)
        (eraseK1qPolynomial signature left) (eraseK1qPolynomial signature right)
        (eraseK1qType signature source) (eraseK1qType signature target)
        (eraseK1qTerm signature function) (eraseK1qTerm signature layer))
  | .betaPolynomialMapSumRight
      context left right source target function layer =>
      some (.betaPolynomialMapSumRight (eraseK1qContext signature context)
        (eraseK1qPolynomial signature left) (eraseK1qPolynomial signature right)
        (eraseK1qType signature source) (eraseK1qType signature target)
        (eraseK1qTerm signature function) (eraseK1qTerm signature layer))
  | .betaPolynomialMapProduct
      context domain body source target function layer =>
      some (.betaPolynomialMapProduct (eraseK1qContext signature context)
        (eraseK1qType signature domain) (eraseK1qPolynomial signature body)
        (eraseK1qType signature source) (eraseK1qType signature target)
        (eraseK1qTerm signature function) (eraseK1qTerm signature layer))
  | .typeQuotient _ _ | .quotientClass _ _ _ | .quotientLift _ _ _
  | .quotientRead _ _ _ | .quotientElim _ _ _ _ _ _
  | .quotientReadLift _ _ _ | .quotientLiftRead _ _ _
  | .quotientClassNormalize _ _ _ | .quotientRelated _ _ _ _ _
  | .quotientElimCompute _ _ _ _ _ _ | .quotientClassCongruence _ _ _ _
  | .quotientLiftCongruence _ _ _ _ | .quotientReadCongruence _ _ _ _
  | .quotientElimArgumentCongruence _ _ _ _ _ _ _
  | .quotientClassBetaIdentity _ _ _ _ _ _
  | .quotientFactorizationUnique _ _ _ _ _ _ _ => none

theorem eraseK1qBaseRuleCode_premises
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (code : K1qRuleCode signature) (baseCode : K1pRuleCode base.signature)
    (exact : eraseK1qBaseRuleCode signature code = some baseCode) :
    List.map (eraseK1qJudgment signature) code.premises =
      baseCode.premises := by
  cases code <;>
    dsimp only [eraseK1qBaseRuleCode] at exact
  all_goals cases exact
  all_goals
    dsimp only [K1qRuleCode.premises, K1qRuleCode.formationPrefix,
      K1qRuleCode.specificPremises, K1pRuleCode.premises,
      K1pRuleCode.formationPrefix, K1pRuleCode.specificPremises,
      eraseK1qJudgment, eraseK1qContext, eraseK1qType, eraseK1qTerm,
      eraseK1qRelationArguments, eraseK1qPolynomial,
      List.map, List.append]
  all_goals
    repeat
      first
      | rw [List.map_cons]
      | rw [List.map_nil]
      | rw [List.nil_append]
      | rw [List.cons_append]
      | rw [eraseK1qJudgment]
      | rw [eraseK1qContext]
      | rw [eraseK1qType]
      | rw [eraseK1qTerm]
      | rw [eraseK1qPolynomial]
      | rw [eraseK1qContext_append]
      | rw [eraseK1qType_instantiate]
      | rw [eraseK1qTerm_instantiate]
      | rw [eraseK1qPolynomial_action]
      | rw [eraseK1qRelationArguments_formationPremises]
      | rw [eraseK1qIdentityMotiveContext]
      | rw [eraseK1qIdentityReflexiveType]
      | rw [eraseK1qIdentityResultType]
      | rw [eraseK1qWRecursiveFunction]
      | rw [eraseK1qPolynomialProductMapResult]
      | rw [eraseK1qType_rename]
      | rw [eraseK1qTerm_rename]
      | rw [eraseK1qPolynomial_rename]
      | rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]
      | rfl
  all_goals
    first
    | rfl
    | exact congrArg
        (fun lookup =>
          [K1pJudgment.wellFormedContext
              (eraseK1qContext signature _),
            K1pJudgment.wellFormedType
              (eraseK1qContext signature _) lookup])
        (k1qLookupErasureReceipt signature _ _).lookupExact

theorem eraseK1qBaseRuleCode_conclusion
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (code : K1qRuleCode signature) (baseCode : K1pRuleCode base.signature)
    (exact : eraseK1qBaseRuleCode signature code = some baseCode) :
    eraseK1qJudgment signature code.conclusion = baseCode.conclusion := by
  cases code <;>
    dsimp only [eraseK1qBaseRuleCode] at exact
  all_goals cases exact
  all_goals
    dsimp only [K1qRuleCode.conclusion, K1pRuleCode.conclusion,
      eraseK1qJudgment, eraseK1qContext, eraseK1qType, eraseK1qTerm,
      eraseK1qPolynomial, List.map, List.append]
  all_goals
    repeat
      first
      | rw [eraseK1qJudgment]
      | rw [eraseK1qContext]
      | rw [eraseK1qType]
      | rw [eraseK1qTerm]
      | rw [eraseK1qPolynomial]
      | rw [eraseK1qContext_append]
      | rw [eraseK1qType_instantiate]
      | rw [eraseK1qTerm_instantiate]
      | rw [eraseK1qPolynomial_action]
      | rw [eraseK1qIdentityResultType]
      | rw [eraseK1qWRecursiveFunction]
      | rw [eraseK1qPolynomialProductMapResult]
      | rw [eraseK1qType_rename]
      | rw [eraseK1qTerm_rename]
      | rw [eraseK1qPolynomial_rename]
      | rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]
      | rfl
  all_goals
    first
    | rfl
    | exact congrArg
        (fun lookup =>
          K1pJudgment.hasType (eraseK1qContext signature _)
            (.variable _) lookup)
        (k1qLookupErasureReceipt signature _ _).lookupExact

/-- Apply the exact erased base rule to the recursively reflected ordered
premises. -/
def realizeK1qBaseRule
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (code : K1qRuleCode signature) (baseCode : K1pRuleCode base.signature)
    (exact : eraseK1qBaseRuleCode signature code = some baseCode)
    (premises : K1pChecking.DerivationList base.signature
      (List.map (eraseK1qJudgment signature) code.premises)) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature code.conclusion) :=
  transportK1pDerivation
    (eraseK1qBaseRuleCode_conclusion signature code baseCode exact).symm
    (.apply (K1pChecking.acceptedRule base.signature baseCode)
      (CheckedRuleSystem.DerivationList.transport
        (system := k1pRuleSystem base.signature)
        (eraseK1qBaseRuleCode_premises signature code baseCode exact)
        premises))

/-- Realization of quotient-type formation by the retained normal-form
formation receipt. -/
def realizeK1qTypeQuotient
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion (.typeQuotient context symbol))) :=
  k1qPresentationNormalFormationAt signature symbol
    (eraseK1qContext signature context) contextFormation

/-- Realization of class formation executes the retained normalizer. -/
def realizeK1qQuotientClass
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (source : K1qRawTerm signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context)))
    (normalFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.wellFormedType context (.quotient symbol))))
    (sourceTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context source
          (k1qPresentationSource signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion (.quotientClass context symbol source))) :=
  let erasedContext := eraseK1qContext signature context
  let sourceExact := eraseK1qPresentationSource signature symbol scope
  let exactSourceTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature source)
        (k1qWeakenClosedType (signature.presentation symbol).source scope)) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext (eraseK1qTerm signature source))
        sourceExact)
      sourceTyping
  k1qNondependentApplication erasedContext contextFormation normalFormation
    (k1qPresentationNormalizeTypingAt signature symbol
      erasedContext contextFormation)
    exactSourceTyping

/-- Lift is represented by the received normal form itself. -/
def realizeK1qQuotientLift
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (normal : K1qRawTerm signature scope)
    (normalTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context normal
          (k1qPresentationNormal signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion (.quotientLift context symbol normal))) :=
  transportK1pDerivation
    (congrArg
      (K1pJudgment.hasType (eraseK1qContext signature context)
        (eraseK1qTerm signature normal))
      (eraseK1qPresentationNormal signature symbol scope))
    normalTyping

/-- Read is represented by the received quotient term, now typed at the
erased normal-form type. -/
def realizeK1qQuotientRead
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (quotient : K1qRawTerm signature scope)
    (quotientTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context quotient (.quotient symbol)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion (.quotientRead context symbol quotient))) :=
  transportK1pDerivation
    (congrArg
      (K1pJudgment.hasType (eraseK1qContext signature context)
        (eraseK1qTerm signature quotient))
      (eraseK1qPresentationNormal signature symbol scope).symm)
    quotientTyping

/-- The quotient eliminator executes the source map on the retained
representative.  The `respects` typing is consumed as a context authority even
though the erased computational term has no proof argument. -/
def realizeK1qQuotientElim
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (result : K1qRawType signature scope)
    (map respects quotient : K1qRawTerm signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context)))
    (resultFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedType context result)))
    (mapTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context map (quotientMapType signature symbol result))))
    (respectsTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context respects
          (quotientRespectsType signature symbol result map))))
    (quotientTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context quotient (.quotient symbol)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientElim context symbol result map respects quotient))) :=
  let erasedContext := eraseK1qContext signature context
  let contextFromRespects :=
    (k1pFormationInversion base.signature).contextOfTyping respectsTyping
  let sourceFormation := k1qPresentationSourceFormationAt signature symbol
    erasedContext contextFromRespects
  let representativeTyping :=
    k1qPresentationRepresentativeTypingAt signature symbol
      erasedContext contextFormation
  let representedTyping := k1qNondependentApplication erasedContext
    contextFromRespects sourceFormation representativeTyping quotientTyping
  let representedAtMapDomain : K1pChecking.Derivation base.signature
      (.hasType erasedContext
        (.application
          (k1qWeakenClosedTerm
            (signature.presentation symbol).representative scope)
          (eraseK1qTerm signature quotient))
        (eraseK1qType signature
          (k1qPresentationSource signature symbol scope))) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext
          (.application
            (k1qWeakenClosedTerm
              (signature.presentation symbol).representative scope)
            (eraseK1qTerm signature quotient)))
        (eraseK1qPresentationSource signature symbol scope).symm)
      representedTyping
  let exactMapTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature map)
        (.pi
          (eraseK1qType signature
            (k1qPresentationSource signature symbol scope))
          ((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope)))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext
        (eraseK1qTerm signature map))
        (eraseK1qQuotientMapType signature symbol result))
      mapTyping
  k1qNondependentApplication erasedContext contextFormation resultFormation
    exactMapTyping representedAtMapDomain

/-- `read (lift normal)` erases to reflexivity on the received normal. -/
def realizeK1qQuotientReadLift
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (normal : K1qRawTerm signature scope)
    (normalTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context normal
          (k1qPresentationNormal signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion (.quotientReadLift context symbol normal))) :=
  k1qTermReflexivity normalTyping

/-- `lift (read quotient)` erases to reflexivity on the received quotient. -/
def realizeK1qQuotientLiftRead
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (quotient : K1qRawTerm signature scope)
    (quotientTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context quotient (.quotient symbol)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion (.quotientLiftRead context symbol quotient))) :=
  k1qTermReflexivity quotientTyping

/-- Class normalization erases to reflexivity on the executed normalizer. -/
def realizeK1qQuotientClassNormalize
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (source : K1qRawTerm signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context)))
    (sourceTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context source
          (k1qPresentationSource signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientClassNormalize context symbol source))) :=
  let erasedContext := eraseK1qContext signature context
  let sourceExact := eraseK1qPresentationSource signature symbol scope
  let exactSourceTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature source)
        (k1qWeakenClosedType (signature.presentation symbol).source scope)) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext (eraseK1qTerm signature source))
        sourceExact)
      sourceTyping
  let normalFormation := k1qPresentationNormalFormationAt signature symbol
    erasedContext contextFormation
  let normalizedTyping := k1qNondependentApplication erasedContext
    contextFormation normalFormation
    (k1qPresentationNormalizeTypingAt signature symbol
      erasedContext contextFormation)
    exactSourceTyping
  let reflexive := k1qTermReflexivity normalizedTyping
  let rightExact := congrArg
    (fun function =>
      K1pRawTerm.application function (eraseK1qTerm signature source))
    (eraseK1qPresentationNormalize signature symbol scope).symm
  transportK1pDerivation
    (k1qTermEqualityExact erasedContext rfl rightExact rfl)
    reflexive

/-- Quotient eliminator computation is definitional after erasure; the only
transport identifies the instantiated presentation term with its retained
closed representative. -/
def realizeK1qQuotientElimCompute
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (result : K1qRawType signature scope)
    (map respects quotient : K1qRawTerm signature scope)
    (leftTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context
          (.quotientElim symbol result map respects quotient) result))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientElimCompute context symbol result map respects quotient))) :=
  let erasedContext := eraseK1qContext signature context
  let reflexive := k1qTermReflexivity leftTyping
  let representativeExact := congrArg
    (fun representative =>
      K1pRawTerm.application (eraseK1qTerm signature map)
        (.application representative (eraseK1qTerm signature quotient)))
    (eraseK1qPresentationRepresentative signature symbol scope).symm
  transportK1pDerivation
    (k1qTermEqualityExact erasedContext rfl representativeExact rfl)
    reflexive

/-- Congruence of classes is the ordinary argument congruence of the retained
normalizer. -/
def realizeK1qQuotientClassCongruence
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (left right : K1qRawTerm signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context)))
    (leftTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context (.quotientClass symbol left) (.quotient symbol))))
    (rightTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context (.quotientClass symbol right) (.quotient symbol))))
    (argumentEquality : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.equalTerm context left right
          (k1qPresentationSource signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientClassCongruence context symbol left right))) :=
  let erasedContext := eraseK1qContext signature context
  let exactArgumentEquality : K1pChecking.Derivation base.signature
      (.equalTerm erasedContext (eraseK1qTerm signature left)
        (eraseK1qTerm signature right)
        (k1qWeakenClosedType (signature.presentation symbol).source scope)) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.equalTerm erasedContext
          (eraseK1qTerm signature left) (eraseK1qTerm signature right))
        (eraseK1qPresentationSource signature symbol scope))
      argumentEquality
  k1qNondependentApplicationArgumentCongruence erasedContext
    leftTyping rightTyping
    (k1qPresentationNormalizeTypingAt signature symbol
      erasedContext contextFormation)
    exactArgumentEquality

/-- Lift congruence is exactly the received equality of normal forms after
transporting its calculated presentation type. -/
def realizeK1qQuotientLiftCongruence
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (left right : K1qRawTerm signature scope)
    (normalEquality : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.equalTerm context left right
          (k1qPresentationNormal signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientLiftCongruence context symbol left right))) :=
  transportK1pDerivation
    (congrArg
      (K1pJudgment.equalTerm (eraseK1qContext signature context)
        (eraseK1qTerm signature left) (eraseK1qTerm signature right))
      (eraseK1qPresentationNormal signature symbol scope))
    normalEquality

/-- Read congruence is exactly the received quotient equality after
transporting it to the instantiated normal-form type. -/
def realizeK1qQuotientReadCongruence
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (left right : K1qRawTerm signature scope)
    (quotientEquality : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.equalTerm context left right (.quotient symbol)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientReadCongruence context symbol left right))) :=
  transportK1pDerivation
    (congrArg
      (K1pJudgment.equalTerm (eraseK1qContext signature context)
        (eraseK1qTerm signature left) (eraseK1qTerm signature right))
      (eraseK1qPresentationNormal signature symbol scope).symm)
    quotientEquality

/-- A relation witness erases to the retained correction term applied to the
two received endpoints and their received relation proof.  Each dependent
application obtains its codomain formation by typed substitution. -/
def realizeK1qQuotientRelated
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (left right witness : K1qRawTerm signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context)))
    (identityFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.wellFormedType context
          (.identity (.quotient symbol)
            (.quotientClass symbol left) (.quotientClass symbol right)))))
    (leftTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context left
          (k1qPresentationSource signature symbol scope))))
    (rightTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context right
          (k1qPresentationSource signature symbol scope))))
    (witnessTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context witness
          ((k1qPresentationRelated signature symbol scope).instantiateTwo
            left right)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientRelated context symbol left right witness))) :=
  let erasedContext := eraseK1qContext signature context
  let contextFromIdentity :=
    (k1pFormationInversion base.signature).contextOfType identityFormation
  let sourceExact := eraseK1qPresentationSource signature symbol scope
  let exactLeftTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature left)
        (k1qWeakenClosedType (signature.presentation symbol).source scope)) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext (eraseK1qTerm signature left))
        sourceExact)
      leftTyping
  let exactRightTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature right)
        (k1qWeakenClosedType (signature.presentation symbol).source scope)) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext (eraseK1qTerm signature right))
        sourceExact)
      rightTyping
  let lawTyping := k1qClosedPiTypingAt erasedContext contextFormation
    (signature.presentation symbol).relatedNormalizesTyping
  let exactLawTyping := k1qTransportPiDomain
    (k1qWeakenClosedType_eq_rename
      (signature.presentation symbol).source scope).symm
    lawTyping
  let atLeft := k1qDependentApplication erasedContext contextFormation
    (domain :=
      k1qWeakenClosedType (signature.presentation symbol).source scope)
    (function := k1qWeakenClosedTerm
      (signature.presentation symbol).relatedNormalizes scope)
    (argument := eraseK1qTerm signature left)
    exactLawTyping exactLeftTyping
  let exactAtLeft := k1qTransportPiDomain
    (k1qInstantiatedClosedWeakening
      (signature.presentation symbol).source
      (eraseK1qTerm signature left))
    atLeft
  let atRight := k1qDependentApplication erasedContext contextFromIdentity
    (domain :=
      k1qWeakenClosedType (signature.presentation symbol).source scope)
    (function := .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).relatedNormalizes scope)
      (eraseK1qTerm signature left))
    (argument := eraseK1qTerm signature right)
    exactAtLeft exactRightTyping
  let relationDomainExact :
      (((signature.presentation symbol).related.rename
          (k1qClosedRenaming scope).lift.lift).substitute
          (K1pSubstitution.instantiate
            (eraseK1qTerm signature left)).lift).instantiate
          (eraseK1qTerm signature right) =
        eraseK1qType signature
          ((k1qPresentationRelated signature symbol scope).instantiateTwo
            left right) :=
    (k1qSequentialInstantiation
      ((signature.presentation symbol).related.rename
        (k1qClosedRenaming scope).lift.lift)
      (eraseK1qTerm signature left) (eraseK1qTerm signature right)).trans
    ((congrArg
      (fun relation : K1pRawType base.signature (scope + 2) =>
        relation.instantiateTwo (eraseK1qTerm signature left)
          (eraseK1qTerm signature right))
      (eraseK1qPresentationRelated signature symbol scope).symm).trans
    (eraseK1qType_instantiateTwo signature
      (k1qPresentationRelated signature symbol scope) left right).symm)
  let exactAtRight := k1qTransportPiDomain relationDomainExact atRight
  let raw := k1qDependentApplication erasedContext contextFormation
    (domain := eraseK1qType signature
      ((k1qPresentationRelated signature symbol scope).instantiateTwo
        left right))
    (function := .application
      (.application
        (k1qWeakenClosedTerm
          (signature.presentation symbol).relatedNormalizes scope)
        (eraseK1qTerm signature left))
      (eraseK1qTerm signature right))
    (argument := eraseK1qTerm signature witness)
    exactAtRight witnessTyping
  transportK1pDerivation
    (congrArg
      (K1pJudgment.hasType erasedContext
        (.application
          (.application
            (.application
              (k1qWeakenClosedTerm
                (signature.presentation symbol).relatedNormalizes scope)
              (eraseK1qTerm signature left))
            (eraseK1qTerm signature right))
          (eraseK1qTerm signature witness)))
      (k1qRelatedNormalizesResultExact
        (signature.presentation symbol).normal
        (signature.presentation symbol).normalize
        (eraseK1qTerm signature left) (eraseK1qTerm signature right)
        (eraseK1qTerm signature witness)))
    raw

/-- The calculated beta witness is reconstructed from the retained
right-inverse and completeness laws and the received relation-respect term.
Every application is typed in the exact received context. -/
def realizeK1qQuotientClassBetaIdentity
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (result : K1qRawType signature scope)
    (map respects source : K1qRawTerm signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context)))
    (identityFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.wellFormedType context
          (.identity result
            (.quotientElim symbol result map respects
              (.quotientClass symbol source))
            (.application map source)))))
    (resultFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedType context result)))
    (mapTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context map (quotientMapType signature symbol result))))
    (respectsTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context respects
          (quotientRespectsType signature symbol result map))))
    (sourceTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context source
          (k1qPresentationSource signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientClassBetaIdentity context symbol result map respects
            source))) :=
  let erasedContext := eraseK1qContext signature context
  let contextFromIdentity :=
    (k1pFormationInversion base.signature).contextOfType identityFormation
  let contextFromResult :=
    (k1pFormationInversion base.signature).contextOfType resultFormation
  let contextFromMap :=
    (k1pFormationInversion base.signature).contextOfTyping mapTyping
  let sourceExact := eraseK1qPresentationSource signature symbol scope
  let exactSourceTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature source)
        (k1qWeakenClosedType (signature.presentation symbol).source scope)) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext (eraseK1qTerm signature source))
        sourceExact)
      sourceTyping
  let normalFormation := k1qPresentationNormalFormationAt signature symbol
    erasedContext contextFromResult
  let normalizedTyping := k1qNondependentApplication erasedContext
    contextFromResult normalFormation
    (k1qPresentationNormalizeTypingAt signature symbol erasedContext
      contextFromResult)
    exactSourceTyping
  let sourceFormation := k1qPresentationSourceFormationAt signature symbol
    erasedContext contextFromMap
  let representativeTyping := k1qPresentationRepresentativeTypingAt
    signature symbol erasedContext contextFromMap
  let representedTyping := k1qNondependentApplication erasedContext
    contextFromMap sourceFormation representativeTyping normalizedTyping
  let rightInverseLaw := k1qClosedPiTypingAt erasedContext contextFormation
    (signature.presentation symbol).representativeNormalizesTyping
  let exactRightInverseLaw := k1qTransportPiDomain
    (k1qWeakenClosedType_eq_rename
      (signature.presentation symbol).normal scope).symm
    rightInverseLaw
  let rawRightInverse := k1qDependentApplication erasedContext
    contextFromIdentity exactRightInverseLaw normalizedTyping
  let exactRightInverse : K1pChecking.Derivation base.signature
      (.hasType erasedContext
        (.application
          (k1qWeakenClosedTerm
            (signature.presentation symbol).representativeNormalizes scope)
          (.application
            (k1qWeakenClosedTerm
              (signature.presentation symbol).normalize scope)
            (eraseK1qTerm signature source)))
        (.identity
          (k1qWeakenClosedType (signature.presentation symbol).normal scope)
          (.application
            (k1qWeakenClosedTerm
              (signature.presentation symbol).normalize scope)
            (.application
              (k1qWeakenClosedTerm
                (signature.presentation symbol).representative scope)
              (.application
                (k1qWeakenClosedTerm
                  (signature.presentation symbol).normalize scope)
                (eraseK1qTerm signature source))))
          (.application
            (k1qWeakenClosedTerm
              (signature.presentation symbol).normalize scope)
            (eraseK1qTerm signature source)))) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext
          (.application
            (k1qWeakenClosedTerm
              (signature.presentation symbol).representativeNormalizes scope)
            (.application
              (k1qWeakenClosedTerm
                (signature.presentation symbol).normalize scope)
              (eraseK1qTerm signature source))))
        (k1qRepresentativeNormalizesResultExact
          (signature.presentation symbol).normal
          (signature.presentation symbol).normalize
          (signature.presentation symbol).representative
          (.application
            (k1qWeakenClosedTerm
              (signature.presentation symbol).normalize scope)
            (eraseK1qTerm signature source))))
      rawRightInverse
  let completenessLaw := k1qClosedPiTypingAt erasedContext contextFormation
    (signature.presentation symbol).sameNormalRelatesTyping
  let exactCompletenessLaw := k1qTransportPiDomain
    (k1qWeakenClosedType_eq_rename
      (signature.presentation symbol).source scope).symm
    completenessLaw
  let completenessAtRepresentative := k1qDependentApplication erasedContext
    contextFormation exactCompletenessLaw representedTyping
  let exactCompletenessAtRepresentative := k1qTransportPiDomain
    (k1qInstantiatedClosedWeakening
      (signature.presentation symbol).source
      (.application
        (k1qWeakenClosedTerm
          (signature.presentation symbol).representative scope)
        (.application
          (k1qWeakenClosedTerm
            (signature.presentation symbol).normalize scope)
          (eraseK1qTerm signature source))))
    completenessAtRepresentative
  let completenessAtSource := k1qDependentApplication erasedContext
    contextFormation exactCompletenessAtRepresentative exactSourceTyping
  let exactCompletenessAtSource := k1qTransportPiDomain
    (k1qSameNormalRelatesDomainExact
      (signature.presentation symbol).normal
      (signature.presentation symbol).normalize
      (.application
        (k1qWeakenClosedTerm
          (signature.presentation symbol).representative scope)
        (.application
          (k1qWeakenClosedTerm
            (signature.presentation symbol).normalize scope)
          (eraseK1qTerm signature source)))
      (eraseK1qTerm signature source))
    completenessAtSource
  let rawRelatedProof := k1qDependentApplication erasedContext contextFormation
    exactCompletenessAtSource exactRightInverse
  let represented : K1pRawTerm base.signature scope :=
    .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representative scope)
      (.application
        (k1qWeakenClosedTerm
          (signature.presentation symbol).normalize scope)
        (eraseK1qTerm signature source))
  let rightInverseProof : K1pRawTerm base.signature scope :=
    .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representativeNormalizes scope)
      (.application
        (k1qWeakenClosedTerm
          (signature.presentation symbol).normalize scope)
        (eraseK1qTerm signature source))
  let relatedResultExact :
      (((((signature.presentation symbol).related.rename
        (K1pRenaming.weaken 2)).rename
          (k1qClosedRenaming scope).lift.lift.lift).substitute
            (K1pSubstitution.instantiate represented).lift.lift).substitute
              (K1pSubstitution.instantiate
                (eraseK1qTerm signature source)).lift).instantiate
                  rightInverseProof =
        ((eraseK1qType signature
          (k1qPresentationRelated signature symbol scope)).substitute
            (K1pSubstitution.instantiate represented).lift).instantiate
              (eraseK1qTerm signature source) :=
    (k1qSameNormalRelatesResultExact
      (signature.presentation symbol).related represented
      (eraseK1qTerm signature source) rightInverseProof).trans
    ((congrArg
      (fun relation : K1pRawType base.signature (scope + 2) =>
        relation.instantiateTwo represented (eraseK1qTerm signature source))
      (eraseK1qPresentationRelated signature symbol scope).symm).trans
    (k1qSequentialInstantiation
      (eraseK1qType signature
        (k1qPresentationRelated signature symbol scope))
      represented (eraseK1qTerm signature source)).symm)
  let exactRelatedProof : K1pChecking.Derivation base.signature
      (.hasType erasedContext
        (.application
          (.application
            (.application
              (k1qWeakenClosedTerm
                (signature.presentation symbol).sameNormalRelates scope)
              represented)
            (eraseK1qTerm signature source))
          rightInverseProof)
        (K1pRawType.instantiate
          ((eraseK1qType signature
            (k1qPresentationRelated signature symbol scope)).substitute
              (K1pSubstitution.instantiate represented).lift)
          (eraseK1qTerm signature source))) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext
          (.application
            (.application
              (.application
                (k1qWeakenClosedTerm
                  (signature.presentation symbol).sameNormalRelates scope)
                represented)
              (eraseK1qTerm signature source))
            rightInverseProof))
        relatedResultExact)
      rawRelatedProof
  -- The final `respects` applications are checked against the exact erased
  -- support type received as a premise.
  let exactRepresentedTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext represented
        (eraseK1qType signature
          (k1qPresentationSource signature symbol scope))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext represented)
        sourceExact.symm)
      representedTyping
  let respectsAtRepresentative := k1qDependentApplication erasedContext
    contextFormation respectsTyping exactRepresentedTyping
  let exactRespectsAtRepresentative := k1qTransportPiDomain
    (eraseK1qLiftType_instantiate signature
      (k1qPresentationSource signature symbol scope) represented)
    respectsAtRepresentative
  let respectsAtSource := k1qDependentApplication erasedContext
    contextFormation exactRespectsAtRepresentative sourceTyping
  let raw := k1qDependentApplication erasedContext contextFromIdentity
    respectsAtSource exactRelatedProof
  let relatedProof : K1pRawTerm base.signature scope :=
    .application
      (.application
        (.application
          (k1qWeakenClosedTerm
            (signature.presentation symbol).sameNormalRelates scope)
          represented)
        (eraseK1qTerm signature source))
      rightInverseProof
  transportK1pDerivation
    (k1qTypingExact erasedContext
      (eraseK1qQuotientClassBetaProof signature symbol respects source).symm
      (k1qRespectsResultExact signature result map represented
        (eraseK1qTerm signature source) relatedProof))
    raw

private theorem k1qDoubleWeakenCodomainAtEndpoint
    {signature : K1pBindingSignature} {scope : Nat}
    (result : K1pRawType signature scope) :
    ((((result.rename (K1pRenaming.weaken scope)).rename
      (K1pRenaming.weaken scope).lift).rename
        (K1pRenaming.weaken (scope + 1)).lift).instantiate
          (.variable ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩)) =
      ((result.rename (K1pRenaming.weaken scope)).rename
        (K1pRenaming.weaken (scope + 1))) := by
  unfold K1pRawType.instantiate
  let first := K1pRenaming.weaken scope
  let second := (K1pRenaming.weaken scope).lift
  let third := (K1pRenaming.weaken (scope + 1)).lift
  let endpoint : K1pRawTerm signature (scope + 2) :=
    .variable ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩
  calc
    _ = (result.rename ((first.compose second).compose third)).substitute
          (K1pSubstitution.instantiate endpoint) :=
      congrArg
        (fun current => current.substitute
          (K1pSubstitution.instantiate endpoint))
        ((congrArg (fun current => current.rename third)
          (result.rename_composition first second)).trans
        (result.rename_composition (first.compose second) third))
    _ = result.substitute
          (K1pSubstitution.precomposeRenaming
            ((first.compose second).compose third)
            (K1pSubstitution.instantiate endpoint)) :=
      result.substitute_afterRenaming _ _
    _ = result.substitute
          (first.compose (K1pRenaming.weaken (scope + 1))).toSubstitution :=
      result.substitute_congr _ _ (fun index => by
        rcases index with ⟨position, bound⟩
        rfl)
    _ = result.rename
          (first.compose (K1pRenaming.weaken (scope + 1))) :=
      result.substitute_ofRenaming _
    _ = (result.rename (K1pRenaming.weaken scope)).rename
          (K1pRenaming.weaken (scope + 1)) :=
      (result.rename_composition _ _).symm

/-- Pointwise factorization uniqueness is realized by the corrected based
identity eliminator.  The retained right-inverse path is the path argument,
and the received commutation witness at the retained representative is the
fixed reflexive branch. -/
def realizeK1qQuotientFactorizationUnique
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (result : K1qRawType signature scope)
    (map candidate commutes normal : K1qRawTerm signature scope)
    (contextFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedContext context)))
    (identityFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.wellFormedType context
          (.identity result (.application candidate normal)
            (quotientCanonicalFactorizationValue signature symbol map
              normal)))))
    (resultFormation : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature (.wellFormedType context result)))
    (mapTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context map (quotientMapType signature symbol result))))
    (candidateTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context candidate
          (quotientFactorizationCandidateType signature symbol result))))
    (commutesTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context commutes
          (quotientFactorizationCommutesType signature symbol result map
            candidate))))
    (normalTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context normal
          (k1qPresentationNormal signature symbol scope)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientFactorizationUnique context symbol result map candidate
            commutes normal))) :=
  let erasedContext := eraseK1qContext signature context
  let normalType :=
    k1qWeakenClosedType (signature.presentation symbol).normal scope
  let sourceType :=
    k1qWeakenClosedType (signature.presentation symbol).source scope
  let representative : K1pRawTerm base.signature scope :=
    .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representative scope)
      (eraseK1qTerm signature normal)
  let normalizedRepresentative : K1pRawTerm base.signature scope :=
    .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).normalize scope)
      representative
  let rightInverse : K1pRawTerm base.signature scope :=
    .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representativeNormalizes scope)
      (eraseK1qTerm signature normal)
  let contextFromIdentity :=
    (k1pFormationInversion base.signature).contextOfType identityFormation
  let normalFormation := k1qPresentationNormalFormationAt signature symbol
    erasedContext contextFormation
  let sourceFormation := k1qPresentationSourceFormationAt signature symbol
    erasedContext contextFormation
  let exactNormalTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature normal) normalType) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext (eraseK1qTerm signature normal))
        (eraseK1qPresentationNormal signature symbol scope))
      normalTyping
  let representativeTyping := k1qPresentationRepresentativeTypingAt
    signature symbol erasedContext contextFormation
  let representedTyping := k1qNondependentApplication erasedContext
    contextFormation sourceFormation representativeTyping exactNormalTyping
  let normalizeTyping := k1qPresentationNormalizeTypingAt signature symbol
    erasedContext contextFormation
  let normalizedRepresentativeTyping := k1qNondependentApplication
    erasedContext contextFormation normalFormation normalizeTyping
    representedTyping
  let rightInverseLaw := k1qClosedPiTypingAt erasedContext contextFormation
    (signature.presentation symbol).representativeNormalizesTyping
  let exactRightInverseLaw := k1qTransportPiDomain
    (k1qWeakenClosedType_eq_rename
      (signature.presentation symbol).normal scope).symm
    rightInverseLaw
  let rawRightInverse := k1qDependentApplication erasedContext
    contextFromIdentity exactRightInverseLaw exactNormalTyping
  let exactRightInverse : K1pChecking.Derivation base.signature
      (.hasType erasedContext rightInverse
        (.identity normalType normalizedRepresentative
          (eraseK1qTerm signature normal))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext rightInverse)
        (k1qRepresentativeNormalizesResultExact
          (signature.presentation symbol).normal
          (signature.presentation symbol).normalize
          (signature.presentation symbol).representative
          (eraseK1qTerm signature normal)))
      rawRightInverse
  let exactMapTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature map)
        (.pi (eraseK1qType signature
          (k1qPresentationSource signature symbol scope))
          ((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope)))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext
        (eraseK1qTerm signature map))
        (eraseK1qQuotientMapType signature symbol result))
      mapTyping
  let representedAtMapDomain : K1pChecking.Derivation base.signature
      (.hasType erasedContext representative
        (eraseK1qType signature
          (k1qPresentationSource signature symbol scope))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext representative)
        (eraseK1qPresentationSource signature symbol scope).symm)
      representedTyping
  let canonicalTyping := k1qNondependentApplication erasedContext
    contextFormation resultFormation exactMapTyping representedAtMapDomain
  let exactCandidateTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature candidate)
        (.pi normalType
          ((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope)))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext
        (eraseK1qTerm signature candidate))
        (eraseK1qQuotientFactorizationCandidateType signature symbol result))
      candidateTyping
  let exactCommutesTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature commutes)
        (.pi sourceType
          (.identity
            ((eraseK1qType signature result).rename
              (K1pRenaming.weaken scope))
            (.application
              ((eraseK1qTerm signature candidate).rename
                (K1pRenaming.weaken scope))
              (.application
                ((k1qWeakenClosedTerm
                  (signature.presentation symbol).normalize scope).rename
                    (K1pRenaming.weaken scope))
                (.variable ⟨0, Nat.zero_lt_succ scope⟩)))
            (.application
              ((eraseK1qTerm signature map).rename
                (K1pRenaming.weaken scope))
              (.variable ⟨0, Nat.zero_lt_succ scope⟩))))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext
        (eraseK1qTerm signature commutes))
        (eraseK1qQuotientFactorizationCommutesType signature symbol result
          map candidate))
      commutesTyping
  let rawCommutesAtRepresentative := k1qDependentApplication erasedContext
    contextFormation exactCommutesTyping representedTyping
  let exactCommutesAtRepresentative : K1pChecking.Derivation base.signature
      (.hasType erasedContext
        (.application (eraseK1qTerm signature commutes) representative)
        (.identity (eraseK1qType signature result)
          (.application (eraseK1qTerm signature candidate)
            normalizedRepresentative)
          (.application (eraseK1qTerm signature map) representative))) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext
          (.application (eraseK1qTerm signature commutes) representative))
        (k1qFactorizationCommutesResultExact
          (eraseK1qType signature result) (eraseK1qTerm signature map)
          (eraseK1qTerm signature candidate)
          (k1qWeakenClosedTerm
            (signature.presentation symbol).normalize scope)
          representative))
      rawCommutesAtRepresentative
  let endpointContextFormation :=
    extendK1pContextFormation contextFromIdentity normalFormation
  let normalAtEndpointFormation :=
    k1qWeakenTypeFormationAtEnd normalFormation normalFormation
  let normalizedAtEndpointTyping :=
    k1qWeakenTypingAtEnd normalFormation normalizedRepresentativeTyping
  let endpointTyping := k1qVariableTyping endpointContextFormation
    ⟨0, Nat.zero_lt_succ scope⟩
  let pathTypeFormation : K1pChecking.Derivation base.signature
      (.wellFormedType (erasedContext.append normalType)
        (.identity (normalType.rename (K1pRenaming.weaken scope))
          (normalizedRepresentative.rename (K1pRenaming.weaken scope))
          (.variable ⟨0, Nat.zero_lt_succ scope⟩))) :=
    .apply
      (K1pChecking.acceptedRule base.signature
        (.typeIdentity (erasedContext.append normalType)
          (normalType.rename (K1pRenaming.weaken scope))
          (normalizedRepresentative.rename (K1pRenaming.weaken scope))
          (.variable ⟨0, Nat.zero_lt_succ scope⟩)))
      (.cons endpointContextFormation
        (.cons normalAtEndpointFormation
          (.cons normalizedAtEndpointTyping (.cons endpointTyping .nil))))
  let motiveContextFormation :=
    extendK1pContextFormation endpointContextFormation pathTypeFormation
  let resultAtEndpoint :=
    k1qWeakenTypeFormationAtEnd normalFormation resultFormation
  let resultAtTwo :=
    k1qWeakenTypeFormationAtEnd pathTypeFormation resultAtEndpoint
  let candidateAtEndpoint :=
    k1qWeakenTypingAtEnd normalFormation exactCandidateTyping
  let candidateAtTwo :=
    k1qWeakenTypingAtEnd pathTypeFormation candidateAtEndpoint
  let canonicalAtEndpoint :=
    k1qWeakenTypingAtEnd normalFormation canonicalTyping
  let canonicalAtTwo :=
    k1qWeakenTypingAtEnd pathTypeFormation canonicalAtEndpoint
  let motiveEndpointTyping := k1qVariableTyping motiveContextFormation
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩
  let candidateAtMotiveEndpoint := k1qDependentApplication
    (K1pRuleSupport.identityMotiveContext erasedContext normalType
      normalizedRepresentative)
    motiveContextFormation candidateAtTwo motiveEndpointTyping
  let exactCandidateAtMotiveEndpoint :
      K1pChecking.Derivation base.signature
        (.hasType
          (K1pRuleSupport.identityMotiveContext erasedContext normalType
            normalizedRepresentative)
          (.application
            (((eraseK1qTerm signature candidate).rename
              (K1pRenaming.weaken scope)).rename
                (K1pRenaming.weaken (scope + 1)))
            (.variable
              ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩))
          (((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope)).rename
              (K1pRenaming.weaken (scope + 1)))) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType
          (K1pRuleSupport.identityMotiveContext erasedContext normalType
            normalizedRepresentative)
          (.application
            (((eraseK1qTerm signature candidate).rename
              (K1pRenaming.weaken scope)).rename
                (K1pRenaming.weaken (scope + 1)))
            (.variable
              ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩)))
        (k1qDoubleWeakenCodomainAtEndpoint
          (eraseK1qType signature result)))
      candidateAtMotiveEndpoint
  let rawMotiveFormation : K1pChecking.Derivation base.signature
      (.wellFormedType
        (K1pRuleSupport.identityMotiveContext erasedContext normalType
          normalizedRepresentative)
        (.identity
          (((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope)).rename
              (K1pRenaming.weaken (scope + 1)))
          (.application
            (((eraseK1qTerm signature candidate).rename
              (K1pRenaming.weaken scope)).rename
                (K1pRenaming.weaken (scope + 1)))
            (.variable
              ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩))
          (((K1pRawTerm.application
              (eraseK1qTerm signature map) representative).rename
            (K1pRenaming.weaken scope)).rename
              (K1pRenaming.weaken (scope + 1))))) :=
    .apply
      (K1pChecking.acceptedRule base.signature
        (.typeIdentity
          (K1pRuleSupport.identityMotiveContext erasedContext normalType
            normalizedRepresentative)
          (((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope)).rename
              (K1pRenaming.weaken (scope + 1)))
          (.application
            (((eraseK1qTerm signature candidate).rename
              (K1pRenaming.weaken scope)).rename
                (K1pRenaming.weaken (scope + 1)))
            (.variable
              ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩))
          (((K1pRawTerm.application
              (eraseK1qTerm signature map) representative).rename
            (K1pRenaming.weaken scope)).rename
              (K1pRenaming.weaken (scope + 1)))))
      (.cons motiveContextFormation
        (.cons resultAtTwo
          (.cons exactCandidateAtMotiveEndpoint
            (.cons canonicalAtTwo .nil))))
  let motiveFormation : K1pChecking.Derivation base.signature
      (.wellFormedType
        (K1pRuleSupport.identityMotiveContext erasedContext normalType
          normalizedRepresentative)
        (eraseK1qType signature
          (quotientFactorizationUniquenessMotive signature symbol result map
            candidate normal))) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.wellFormedType
          (K1pRuleSupport.identityMotiveContext erasedContext normalType
            normalizedRepresentative))
        (eraseK1qQuotientFactorizationUniquenessMotive signature symbol
          result map candidate normal).symm)
      rawMotiveFormation
  let branchTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext
        (.application (eraseK1qTerm signature commutes) representative)
        (K1pRuleSupport.identityReflexiveType
          (eraseK1qType signature
            (quotientFactorizationUniquenessMotive signature symbol result map
              candidate normal))
          normalizedRepresentative)) :=
    transportK1pDerivation
      (congrArg
        (K1pJudgment.hasType erasedContext
          (.application (eraseK1qTerm signature commutes) representative))
        (eraseK1qQuotientFactorizationReflexiveType signature symbol result
          map candidate normal).symm)
      exactCommutesAtRepresentative
  let resultTypeExact := eraseK1qQuotientFactorizationResultType signature
    symbol result map candidate normal rightInverse
  let exactResultFormation : K1pChecking.Derivation base.signature
      (.wellFormedType erasedContext
        (K1pRuleSupport.identityResultType
          (eraseK1qType signature
            (quotientFactorizationUniquenessMotive signature symbol result map
              candidate normal))
          (eraseK1qTerm signature normal) rightInverse)) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.wellFormedType erasedContext)
        resultTypeExact.symm)
      identityFormation
  let raw : K1pChecking.Derivation base.signature
      (.hasType erasedContext
        (.identityElim
          (eraseK1qType signature
            (quotientFactorizationUniquenessMotive signature symbol result map
              candidate normal))
          (.application (eraseK1qTerm signature commutes) representative)
          normalizedRepresentative (eraseK1qTerm signature normal)
          rightInverse)
        (K1pRuleSupport.identityResultType
          (eraseK1qType signature
            (quotientFactorizationUniquenessMotive signature symbol result map
              candidate normal))
          (eraseK1qTerm signature normal) rightInverse)) :=
    .apply
      (K1pChecking.acceptedRule base.signature
        (.identityElim erasedContext normalType normalizedRepresentative
          (eraseK1qTerm signature normal) rightInverse
          (eraseK1qType signature
            (quotientFactorizationUniquenessMotive signature symbol result map
              candidate normal))
          (.application (eraseK1qTerm signature commutes) representative)))
      (.cons contextFromIdentity
        (.cons exactResultFormation
          (.cons normalFormation
            (.cons normalizedRepresentativeTyping
              (.cons exactNormalTyping
                (.cons exactRightInverse
                  (.cons motiveFormation (.cons branchTyping .nil))))))))
  transportK1pDerivation
    (k1qTypingExact erasedContext
      (eraseK1qQuotientFactorizationUniqueProof signature symbol result map
        candidate commutes normal).symm
      resultTypeExact)
    raw

/-- Congruence of quotient elimination is obtained by congruence of the
retained representative followed by congruence of the received source map.
Both endpoint typings from the calculated formation prefix are consumed. -/
def realizeK1qQuotientElimArgumentCongruence
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (symbol : Fin signature.presentationCount)
    (result : K1qRawType signature scope)
    (map respects left right : K1qRawTerm signature scope)
    (leftElimTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context (.quotientElim symbol result map respects left)
          result)))
    (rightElimTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context (.quotientElim symbol result map respects right)
          result)))
    (mapTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context map (quotientMapType signature symbol result))))
    (respectsTyping : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.hasType context respects
          (quotientRespectsType signature symbol result map))))
    (quotientEquality : K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (.equalTerm context left right (.quotient symbol)))) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature
        (K1qRuleCode.conclusion
          (.quotientElimArgumentCongruence context symbol result map respects
            left right))) :=
  let erasedContext := eraseK1qContext signature context
  let contextFormation :=
    (k1pFormationInversion base.signature).contextOfTyping respectsTyping
  let exactMapTyping : K1pChecking.Derivation base.signature
      (.hasType erasedContext (eraseK1qTerm signature map)
        (.pi
          (k1qWeakenClosedType
            (signature.presentation symbol).source scope)
          ((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope)))) :=
    transportK1pDerivation
      (congrArg (K1pJudgment.hasType erasedContext
        (eraseK1qTerm signature map))
        ((eraseK1qQuotientMapType signature symbol result).trans
          (congrArg
            (fun domain =>
              K1pRawType.pi domain
                ((eraseK1qType signature result).rename
                  (K1pRenaming.weaken scope)))
            (eraseK1qPresentationSource signature symbol scope))))
      mapTyping
  let exactQuotientEquality : K1pChecking.Derivation base.signature
      (.equalTerm erasedContext (eraseK1qTerm signature left)
        (eraseK1qTerm signature right)
        (k1qWeakenClosedType (signature.presentation symbol).normal scope)) :=
    quotientEquality
  let leftTyping :=
    (k1pFormationInversion base.signature).leftTypingOfEquality
      exactQuotientEquality
  let rightTyping :=
    (k1pFormationInversion base.signature).rightTypingOfEquality
      exactQuotientEquality
  let sourceFormation := k1qPresentationSourceFormationAt signature symbol
    erasedContext contextFormation
  let representativeTyping :=
    k1qPresentationRepresentativeTypingAt signature symbol erasedContext
      contextFormation
  let leftRepresentativeTyping := k1qNondependentApplication erasedContext
    contextFormation sourceFormation representativeTyping leftTyping
  let rightRepresentativeTyping := k1qNondependentApplication erasedContext
    contextFormation sourceFormation representativeTyping rightTyping
  let representedEquality :=
    k1qNondependentApplicationArgumentCongruence erasedContext
      leftRepresentativeTyping rightRepresentativeTyping representativeTyping
      exactQuotientEquality
  k1qNondependentApplicationArgumentCongruence erasedContext
    leftElimTyping rightElimTyping exactMapTyping representedEquality

/-- Dispatch every quotient-specific rule after the structural base-rule
erasure has certified that no common rule code is present. -/
def realizeK1qQuotientRule
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (code : K1qRuleCode signature)
    (noBase : eraseK1qBaseRuleCode signature code = none)
    (premises : K1pChecking.DerivationList base.signature
      (List.map (eraseK1qJudgment signature) code.premises)) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature code.conclusion) := by
  cases code
  case typeQuotient context symbol =>
      exact match premises with
      | .cons contextFormation .nil =>
          realizeK1qTypeQuotient signature context symbol contextFormation
  case quotientClass context symbol source =>
      exact match premises with
      | .cons contextFormation (.cons normalFormation
          (.cons sourceTyping .nil)) =>
          realizeK1qQuotientClass signature context symbol source
            contextFormation normalFormation sourceTyping
  case quotientLift context symbol normal =>
      exact match premises with
      | .cons _contextFormation (.cons _normalFormation
          (.cons normalTyping .nil)) =>
          realizeK1qQuotientLift signature context symbol normal normalTyping
  case quotientRead context symbol quotient =>
      exact match premises with
      | .cons _contextFormation (.cons _normalFormation
          (.cons quotientTyping .nil)) =>
          realizeK1qQuotientRead signature context symbol quotient quotientTyping
  case quotientElim context symbol result map respects quotient =>
      exact match premises with
      | .cons contextFormation (.cons resultFormation
          (.cons _specificResultFormation (.cons mapTyping
            (.cons respectsTyping (.cons quotientTyping .nil))))) =>
          realizeK1qQuotientElim signature context symbol result map respects
            quotient contextFormation resultFormation mapTyping respectsTyping
            quotientTyping
  case quotientReadLift context symbol normal =>
      exact match premises with
      | .cons _leftTyping (.cons _rightTyping
          (.cons normalTyping .nil)) =>
          realizeK1qQuotientReadLift signature context symbol normal normalTyping
  case quotientLiftRead context symbol quotient =>
      exact match premises with
      | .cons _leftTyping (.cons _rightTyping
          (.cons quotientTyping .nil)) =>
          realizeK1qQuotientLiftRead signature context symbol quotient
            quotientTyping
  case quotientClassNormalize context symbol source =>
      exact match premises with
      | .cons leftTyping (.cons _rightTyping
          (.cons sourceTyping .nil)) =>
          realizeK1qQuotientClassNormalize signature context symbol source
            ((k1pFormationInversion base.signature).contextOfTyping leftTyping)
            sourceTyping
  case quotientRelated context symbol left right witness =>
      exact match premises with
      | .cons contextFormation (.cons identityFormation
          (.cons leftTyping (.cons rightTyping
            (.cons witnessTyping .nil)))) =>
          realizeK1qQuotientRelated signature context symbol left right witness
            contextFormation identityFormation leftTyping rightTyping
            witnessTyping
  case quotientElimCompute context symbol result map respects quotient =>
      exact match premises with
      | .cons leftTyping (.cons _rightTyping
          (.cons _resultFormation (.cons _mapTyping
            (.cons _respectsTyping (.cons _quotientTyping .nil))))) =>
          realizeK1qQuotientElimCompute signature context symbol result map
            respects quotient leftTyping
  case quotientClassCongruence context symbol left right =>
      exact match premises with
      | .cons leftTyping (.cons rightTyping
          (.cons argumentEquality .nil)) =>
          realizeK1qQuotientClassCongruence signature context symbol left right
            ((k1pFormationInversion base.signature).contextOfTyping leftTyping)
            leftTyping rightTyping argumentEquality
  case quotientLiftCongruence context symbol left right =>
      exact match premises with
      | .cons _leftTyping (.cons _rightTyping
          (.cons normalEquality .nil)) =>
          realizeK1qQuotientLiftCongruence signature context symbol left right
            normalEquality
  case quotientReadCongruence context symbol left right =>
      exact match premises with
      | .cons _leftTyping (.cons _rightTyping
          (.cons quotientEquality .nil)) =>
          realizeK1qQuotientReadCongruence signature context symbol left right
            quotientEquality
  case quotientElimArgumentCongruence
      context symbol result map respects left right =>
      exact match premises with
      | .cons leftTyping (.cons rightTyping
          (.cons _resultFormation (.cons mapTyping
            (.cons respectsTyping (.cons quotientEquality .nil))))) =>
          realizeK1qQuotientElimArgumentCongruence signature context symbol
            result map respects left right leftTyping rightTyping mapTyping
            respectsTyping quotientEquality
  case quotientClassBetaIdentity context symbol result map respects source =>
      exact match premises with
      | .cons contextFormation (.cons identityFormation
          (.cons resultFormation (.cons mapTyping
            (.cons respectsTyping (.cons sourceTyping .nil))))) =>
          realizeK1qQuotientClassBetaIdentity signature context symbol result
            map respects source contextFormation identityFormation
            resultFormation mapTyping respectsTyping sourceTyping
  case quotientFactorizationUnique
      context symbol result map candidate commutes normal =>
      exact match premises with
      | .cons contextFormation (.cons identityFormation
          (.cons resultFormation (.cons mapTyping
            (.cons candidateTyping (.cons commutesTyping
              (.cons normalTyping .nil)))))) =>
          realizeK1qQuotientFactorizationUnique signature context symbol result
            map candidate commutes normal contextFormation identityFormation
            resultFormation mapTyping candidateTyping commutesTyping
            normalTyping
  all_goals
    change some _ = none at noBase
    contradiction

/-- Total closed realization of every `K1q` rule after exact erasure of its
ordered premise list. -/
def realizeK1qRule
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (code : K1qRuleCode signature)
    (premises : K1pChecking.DerivationList base.signature
      (List.map (eraseK1qJudgment signature) code.premises)) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature code.conclusion) :=
  match exact : eraseK1qBaseRuleCode signature code with
  | some baseCode =>
      realizeK1qBaseRule signature code baseCode exact premises
  | none => realizeK1qQuotientRule signature code exact premises

/-- The intermediate checked system whose rule applications retain every
mapped `K1q` premise as an exact open leaf.  It is distinct from `K1p`: the
later compiler may erase provenance, while this layer cannot. -/
abbrev k1qPremiseRetainingSystem
    {base : ReconstructibleTheory} (signature : K1qSignature base) :=
  CheckedRuleSystem.premiseRetainingSystem
    (k1qRuleSystem signature) (k1pRuleSystem base.signature)
    (eraseK1qJudgment signature)

/-- Position-preserving translation of every accepted `K1q` rule into the
premise-retaining compiled system. -/
def k1qDerivedRuleTranslation
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    DerivedRuleTranslation (k1qRuleSystem signature)
      (k1qPremiseRetainingSystem signature) :=
  CheckedRuleSystem.PremiseRetaining.translation

/-- Extensional compiler from retained `K1q` macro-rules to `K1p`.  Its only
rule authority is the already established total realizer. -/
def k1qPremiseRetainingCompiler
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    CheckedRuleSystem.PremiseRetainingCompiler
      (k1qRuleSystem signature) (k1pRuleSystem base.signature)
      (eraseK1qJudgment signature) where
  realizeRule rule premises := realizeK1qRule signature rule.1 premises

/-- Retain the complete ordered premise provenance of a quotient derivation
before any extensional readout. -/
def retainK1qDerivation
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {judgment : K1qJudgment signature}
    (derivation : K1qChecking.Derivation signature judgment) :
    (k1qPremiseRetainingSystem signature).Derivation
      (eraseK1qJudgment signature judgment) :=
  (k1qDerivedRuleTranslation signature).mapDerivation derivation

/-- Ordered-list counterpart of `retainK1qDerivation`. -/
def retainK1qDerivationList
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {judgments : List (K1qJudgment signature)}
    (derivations : K1qChecking.DerivationList signature judgments) :
    (k1qPremiseRetainingSystem signature).DerivationList
      (judgments.map (eraseK1qJudgment signature)) :=
  (k1qDerivedRuleTranslation signature).mapDerivationList derivations

/-- Compile a provenance-retaining quotient derivation to its extensional
`K1p` readout. -/
def compileRetainedK1qDerivation
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {judgment : K1pJudgment base.signature}
    (derivation : (k1qPremiseRetainingSystem signature).Derivation judgment) :
    K1pChecking.Derivation base.signature judgment :=
  (k1qPremiseRetainingCompiler signature).mapDerivation derivation

/-- Ordered-list counterpart of `compileRetainedK1qDerivation`. -/
def compileRetainedK1qDerivationList
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {judgments : List (K1pJudgment base.signature)}
    (derivations :
      (k1qPremiseRetainingSystem signature).DerivationList judgments) :
    K1pChecking.DerivationList base.signature judgments :=
  (k1qPremiseRetainingCompiler signature).mapDerivationList derivations

/-- Reflect an ordered `K1q` derivation list through the mandatory retained
provenance layer, then through the explicit extensional compiler. -/
def reflectK1qDerivationList
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {judgments : List (K1qJudgment signature)}
    (derivations : K1qChecking.DerivationList signature judgments) :
    K1pChecking.DerivationList base.signature
      (judgments.map (eraseK1qJudgment signature)) :=
  compileRetainedK1qDerivationList signature
    (retainK1qDerivationList signature derivations)

/-- Reflect every quotient derivation through the premise-retaining compiled
system.  The final `K1p` derivation is an extensional readout, not the carrier
of the source-premise provenance certificate. -/
def reflectK1qDerivation
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {judgment : K1qJudgment signature}
    (derivation : K1qChecking.Derivation signature judgment) :
    K1pChecking.Derivation base.signature
      (eraseK1qJudgment signature judgment) :=
  compileRetainedK1qDerivation signature
    (retainK1qDerivation signature derivation)

/-- Total conservativity of the effective-quotient extension over the exact
closed reconstructible base. -/
def k1qConservativeTranslation (theory : K1qTheory) :
    ConservativeTranslation theory.base.ruleSystem theory.ruleSystem where
  forward := k1pK1qRuleEmbedding theory
  reflectDerivation := fun {judgment} derivation =>
    transportK1pDerivation
      (eraseK1qJudgment_embedK1p theory.signature judgment)
      (reflectK1qDerivation theory.signature derivation)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qEmptyContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qClosedTypedRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qClosedTypeFormationAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qClosedTypingAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qClosedFunctionTypingAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qNondependentApplication
#print axioms ConstitutiveSearch.TheoryReconstruction.weakenDerivationAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qAuthorityVariableTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qVariableTyping
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTypedInstantiation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qInstantiateDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qDependentApplication
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationSourceFormationAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationNormalFormationAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationNormalizeTypingAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPresentationRepresentativeTypingAt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qTermReflexivity
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qNondependentApplicationArgumentCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qBaseRuleCode
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qBaseRuleCode_premises
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qBaseRuleCode_conclusion
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qBaseRule
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qTypeQuotient
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientClass
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientLift
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientRead
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientElim
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientReadLift
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientLiftRead
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientClassNormalize
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientElimCompute
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientClassCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientLiftCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientReadCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientRelated
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientClassBetaIdentity
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientFactorizationUnique
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientElimArgumentCongruence
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qQuotientRule
#print axioms ConstitutiveSearch.TheoryReconstruction.realizeK1qRule
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPremiseRetainingSystem
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qDerivedRuleTranslation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qPremiseRetainingCompiler
#print axioms ConstitutiveSearch.TheoryReconstruction.retainK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.retainK1qDerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.compileRetainedK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.compileRetainedK1qDerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK1qDerivationList
#print axioms ConstitutiveSearch.TheoryReconstruction.reflectK1qDerivation
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qConservativeTranslation
/- AXIOM_AUDIT_END -/
