import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.SubstitutionAdmissibility

/-!
# Typed renaming derived through substitution for `K1Infinity`

A typed renaming retains the exact variable authorities of its target. Its
arbitrary derivation action is obtained by converting those data to a typed
substitution and then invoking substitution admissibility.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

variable {base : ReconstructibleTheory}

open K1InfinityChecking

/-- A proof-relevant renaming between two formed contexts. Every source
variable is accompanied by the exact target typing that authorizes its image. -/
structure K1InfinityTypedRenaming
    (signature : K1InfinitySignature base)
    {sourceScope targetScope : Nat}
    (sourceContext : K1InfinityContext signature sourceScope)
    (targetContext : K1InfinityContext signature targetScope) : Type where
  map : K1InfinityRenaming sourceScope targetScope
  sourceFormation :
    Derivation signature (.wellFormedContext sourceContext)
  targetFormation :
    Derivation signature (.wellFormedContext targetContext)
  variableTyping : (index : Fin sourceScope) →
    Derivation signature
      (.hasType targetContext (.variable (map index))
        ((sourceContext.lookup index).rename map))

def K1InfinityTypedRenaming.liftFromWeakening
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedRenaming signature sourceContext targetContext)
    (sourceType : K1InfinityRawType signature sourceScope)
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
            (K1InfinityRenaming.weaken targetScope))))
    (weakenedOldTyping : (index : Fin sourceScope) →
      Derivation signature
        (.hasType
          (targetContext.append (sourceType.rename typed.map))
          ((K1InfinityRawTerm.variable (signature := signature)
            (typed.map index)).rename
              (K1InfinityRenaming.weaken targetScope))
          (((sourceContext.lookup index).rename typed.map).rename
            (K1InfinityRenaming.weaken targetScope)))) :
    K1InfinityTypedRenaming signature
      (sourceContext.append sourceType)
      (targetContext.append (sourceType.rename typed.map)) :=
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
                (targetContext.append (sourceType.rename typed.map))
                (.variable head)
                ((targetContext.append (sourceType.rename typed.map)).lookup
                  head)) :=
            .apply
              (K1InfinityChecking.acceptedRule signature
                (.variable
                  (targetContext.append (sourceType.rename typed.map)) head))
              (.cons targetExtended
                (.cons weakenedTargetTypeFormation .nil))
          transportK1InfinityDerivation
            (congrArg
              (fun expected =>
                K1InfinityJudgment.hasType
                  (targetContext.append (sourceType.rename typed.map))
                  (.variable head) expected)
              (sourceType.rename_weaken_naturality typed.map).symm)
            headTyping
      | ⟨position + 1, bound⟩ =>
          let oldIndex : Fin sourceScope :=
            ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          transportK1InfinityDerivation
            (congrArg
              (fun expected =>
                K1InfinityJudgment.hasType
                  (targetContext.append (sourceType.rename typed.map))
                  (.variable (typed.map oldIndex).succ) expected)
              ((sourceContext.lookup oldIndex).rename_weaken_naturality
                typed.map).symm)
            (weakenedOldTyping oldIndex) }

/-- Context formation is transported by consuming the target authority stored
in the typed renaming receipt. -/
def K1InfinityTypedRenaming.renameContextFormation
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedRenaming signature sourceContext targetContext)
    (_received : Derivation signature (.wellFormedContext sourceContext)) :
    Derivation signature (.wellFormedContext targetContext) :=
  typed.targetFormation

/-- The variable case of renaming admissibility is exactly the pointwise
typing receipt, not a reconstructed checker result. -/
def K1InfinityTypedRenaming.renameVariable
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedRenaming signature sourceContext targetContext)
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
def K1InfinityTypedRenaming.toTypedSubstitution
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    {targetContext : K1InfinityContext signature targetScope}
    (typed : K1InfinityTypedRenaming signature sourceContext targetContext) :
    K1InfinityTypedSubstitution signature sourceContext targetContext where
  map := typed.map.toSubstitution
  sourceFormation := typed.sourceFormation
  targetFormation := typed.targetFormation
  variableTyping := fun index =>
    transportK1InfinityDerivation
      (congrArg
        (fun expected => K1InfinityJudgment.hasType targetContext
          (.variable (typed.map index)) expected)
        ((sourceContext.lookup index).substitute_ofRenaming typed.map).symm)
      (typed.variableTyping index)

private theorem renamedTypingExact
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    {leftTerm rightTerm : K1InfinityRawTerm signature scope}
    {leftType rightType : K1InfinityRawType signature scope}
    (termExact : leftTerm = rightTerm)
    (typeExact : leftType = rightType) :
    K1InfinityJudgment.hasType context leftTerm leftType =
      K1InfinityJudgment.hasType context rightTerm rightType := by
  cases termExact
  cases typeExact
  rfl

private theorem renamedTypeEqualityExact
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    {leftSource rightSource leftTarget rightTarget :
      K1InfinityRawType signature scope}
    (sourceExact : leftSource = rightSource)
    (targetExact : leftTarget = rightTarget) :
    K1InfinityJudgment.equalType context leftSource leftTarget =
      K1InfinityJudgment.equalType context rightSource rightTarget := by
  cases sourceExact
  cases targetExact
  rfl

private theorem renamedTermEqualityExact
    {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope)
    {leftSource rightSource leftTarget rightTarget :
      K1InfinityRawTerm signature scope}
    {leftType rightType : K1InfinityRawType signature scope}
    (sourceExact : leftSource = rightSource)
    (targetExact : leftTarget = rightTarget)
    (typeExact : leftType = rightType) :
    K1InfinityJudgment.equalTerm context leftSource leftTarget leftType =
      K1InfinityJudgment.equalTerm context rightSource rightTarget rightType := by
  cases sourceExact
  cases targetExact
  cases typeExact
  rfl

/-- Substitution by the variables of a renaming calculates the same indexed
judgment as the direct renaming action. -/
theorem K1InfinityJudgmentAt.substitute_toRenaming
    {signature : K1InfinitySignature base} {sourceScope targetScope : Nat}
    {sourceContext : K1InfinityContext signature sourceScope}
    (targetContext : K1InfinityContext signature targetScope)
    (rho : K1InfinityRenaming sourceScope targetScope)
    (judgment : K1InfinityJudgmentAt signature sourceContext) :
    (judgment.substitute targetContext rho.toSubstitution).judgment =
      (judgment.rename targetContext rho).judgment := by
  cases judgment with
  | contextFormation => rfl
  | typeFormation type =>
      exact congrArg (K1InfinityJudgment.wellFormedType targetContext)
        (type.substitute_ofRenaming rho)
  | polynomialFormation code =>
      exact congrArg (K1InfinityJudgment.wellFormedPolynomial targetContext)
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
substitution action. The received variable authorities are first converted
to a typed substitution, then the result is transported along the proved
agreement between substitution by variables and direct renaming. -/
def renameK1InfinityDerivationAt
    {signature : K1InfinitySignature base} {targetScope : Nat}
    {judgment : K1InfinityJudgment signature}
    (target : K1InfinityContext signature targetScope)
    (typed : K1InfinityTypedRenaming signature judgment.context target)
    (received : Derivation signature judgment) :
    Derivation signature
      ((judgment.view.rename target typed.map).judgment) :=
  transportK1InfinityDerivation
    (K1InfinityJudgmentAt.substitute_toRenaming target typed.map judgment.view)
    (k1InfinitySubstituteDerivationAt target typed.toTypedSubstitution received)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedRenaming.liftFromWeakening
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedRenaming.renameContextFormation
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedRenaming.renameVariable
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityTypedRenaming.toTypedSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgmentAt.substitute_toRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.renameK1InfinityDerivationAt
/- AXIOM_AUDIT_END -/
