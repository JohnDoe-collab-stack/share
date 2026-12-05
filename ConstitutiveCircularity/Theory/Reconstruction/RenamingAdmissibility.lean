import ConstitutiveCircularity.Theory.Reconstruction.SubstitutionAdmissibility

/-!
# Typed renaming derived through substitution

A typed renaming retains the exact variable authorities of its target. Its
arbitrary derivation action is obtained by converting those data to a typed
substitution and then invoking substitution admissibility.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

open K1pChecking

/-- A proof-relevant renaming between two formed contexts.  Every source
variable is accompanied by the exact target typing that authorizes its image. -/
structure K1pTypedRenaming
    (signature : K1pBindingSignature)
    {sourceScope targetScope : Nat}
    (sourceContext : K1pContext signature sourceScope)
    (targetContext : K1pContext signature targetScope) : Type where
  map : K1pRenaming sourceScope targetScope
  sourceFormation :
    Derivation signature (.wellFormedContext sourceContext)
  targetFormation :
    Derivation signature (.wellFormedContext targetContext)
  variableTyping : (index : Fin sourceScope) →
    Derivation signature
      (.hasType targetContext (.variable (map index))
        ((sourceContext.lookup index).rename map))
def K1pTypedRenaming.liftFromWeakening
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedRenaming signature sourceContext targetContext)
    (sourceType : K1pRawType signature sourceScope)
    (sourceTypeFormation :
      Derivation signature (.wellFormedType sourceContext sourceType))
    (targetTypeFormation :
      Derivation signature
        (.wellFormedType targetContext (sourceType.rename typed.map)))
    (weakenedTargetTypeFormation :
      Derivation signature
        (.wellFormedType
          (targetContext.append (sourceType.rename typed.map))
          ((sourceType.rename typed.map).rename
            (K1pRenaming.weaken targetScope))))
    (weakenedOldTyping : (index : Fin sourceScope) →
      Derivation signature
        (.hasType
          (targetContext.append (sourceType.rename typed.map))
          ((K1pRawTerm.variable (signature := signature) (typed.map index)).rename
            (K1pRenaming.weaken targetScope))
          (((sourceContext.lookup index).rename typed.map).rename
            (K1pRenaming.weaken targetScope)))) :
    K1pTypedRenaming signature
      (sourceContext.append sourceType)
      (targetContext.append (sourceType.rename typed.map)) :=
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
                (targetContext.append (sourceType.rename typed.map))
                (.variable head)
                ((targetContext.append (sourceType.rename typed.map)).lookup
                  head)) :=
            .apply
              (K1pChecking.acceptedRule signature
                (.variable
                  (targetContext.append (sourceType.rename typed.map)) head))
              (.cons targetExtended
                (.cons weakenedTargetTypeFormation .nil))
          transportK1pDerivation
            (congrArg
              (fun expected =>
                K1pJudgment.hasType
                  (targetContext.append (sourceType.rename typed.map))
                  (.variable head) expected)
              (sourceType.rename_weaken_naturality typed.map).symm)
            headTyping
      | ⟨position + 1, bound⟩ =>
          let oldIndex : Fin sourceScope :=
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          transportK1pDerivation
            (congrArg
              (fun expected =>
                K1pJudgment.hasType
                  (targetContext.append (sourceType.rename typed.map))
                  (.variable (typed.map oldIndex).succ) expected)
              ((sourceContext.lookup oldIndex).rename_weaken_naturality
                typed.map).symm)
            (weakenedOldTyping oldIndex) }

/-- Context formation is transported by consuming the target authority stored
in the typed renaming receipt. -/
def K1pTypedRenaming.renameContextFormation
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedRenaming signature sourceContext targetContext)
    (_received : Derivation signature (.wellFormedContext sourceContext)) :
    Derivation signature (.wellFormedContext targetContext) :=
  typed.targetFormation

/-- The variable case of renaming admissibility is exactly the pointwise
typing receipt, not a reconstructed checker result. -/
def K1pTypedRenaming.renameVariable
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedRenaming signature sourceContext targetContext)
    (index : Fin sourceScope)
    (_received : Derivation signature
      (.hasType sourceContext (.variable index)
        (sourceContext.lookup index))) :
    Derivation signature
      (.hasType targetContext (.variable (typed.map index))
        ((sourceContext.lookup index).rename typed.map)) :=
  typed.variableTyping index

/-- Regard a typed renaming as the typed substitution by its variable images.
The exact variable typing receipt is transported only along the structural
law identifying substitution by variables with renaming. -/
def K1pTypedRenaming.toTypedSubstitution
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    {targetContext : K1pContext signature targetScope}
    (typed : K1pTypedRenaming signature sourceContext targetContext) :
    K1pTypedSubstitution signature sourceContext targetContext where
  map := typed.map.toSubstitution
  sourceFormation := typed.sourceFormation
  targetFormation := typed.targetFormation
  variableTyping := fun index =>
    transportK1pDerivation
      (congrArg
        (fun expected => K1pJudgment.hasType targetContext
          (.variable (typed.map index)) expected)
        ((sourceContext.lookup index).substitute_ofRenaming typed.map).symm)
      (typed.variableTyping index)

private theorem renamedTypingExact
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

private theorem renamedTypeEqualityExact
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope)
    {leftSource rightSource leftTarget rightTarget :
      K1pRawType signature scope}
    (sourceExact : leftSource = rightSource)
    (targetExact : leftTarget = rightTarget) :
    K1pJudgment.equalType context leftSource leftTarget =
      K1pJudgment.equalType context rightSource rightTarget := by
  cases sourceExact
  cases targetExact
  rfl

private theorem renamedTermEqualityExact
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

/-- Substitution by the variables of a renaming calculates the same indexed
judgment as the direct renaming action. -/
theorem K1pJudgmentAt.substitute_toRenaming
    {signature : K1pBindingSignature} {sourceScope targetScope : Nat}
    {sourceContext : K1pContext signature sourceScope}
    (targetContext : K1pContext signature targetScope)
    (rho : K1pRenaming sourceScope targetScope)
    (judgment : K1pJudgmentAt signature sourceContext) :
    (judgment.substitute targetContext rho.toSubstitution).judgment =
      (judgment.rename targetContext rho).judgment := by
  cases judgment with
  | contextFormation => rfl
  | typeFormation type =>
      exact congrArg (K1pJudgment.wellFormedType targetContext)
        (type.substitute_ofRenaming rho)
  | polynomialFormation code =>
      exact congrArg (K1pJudgment.wellFormedPolynomial targetContext)
        (code.substitute_ofRenaming rho)
  | typing term type =>
      exact renamedTypingExact targetContext
        (term.substitute_ofRenaming rho) (type.substitute_ofRenaming rho)
  | typeEquality left right =>
      exact renamedTypeEqualityExact targetContext
        (left.substitute_ofRenaming rho) (right.substitute_ofRenaming rho)
  | termEquality left right type =>
      exact renamedTermEqualityExact targetContext
        (left.substitute_ofRenaming rho) (right.substitute_ofRenaming rho)
        (type.substitute_ofRenaming rho)

/-- Renaming admissibility is derived through the unique recursive
substitution action.  The received variable authorities are first converted
to a typed substitution, then the result is transported along the proved
agreement between substitution by variables and direct renaming. -/
def renameDerivationAt
    {signature : K1pBindingSignature} {targetScope : Nat}
    {judgment : K1pJudgment signature}
    (target : K1pContext signature targetScope)
    (typed : K1pTypedRenaming signature judgment.context target)
    (received : Derivation signature judgment) :
    Derivation signature
      ((judgment.view.rename target typed.map).judgment) :=
  transportK1pDerivation
    (K1pJudgmentAt.substitute_toRenaming target typed.map judgment.view)
    (substituteDerivationAt target typed.toTypedSubstitution received)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedRenaming.liftFromWeakening
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedRenaming.renameContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedRenaming.renameVariable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pTypedRenaming.toTypedSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pJudgmentAt.substitute_toRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.renameDerivationAt
/- AXIOM_AUDIT_END -/
