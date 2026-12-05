import ConstitutiveCircularity.Theory.Contextual.RuleCode

/-!
# Typing admissibilities of the closed contextual rule system

The declarations below apply only accepted constructors of `RawRuleCode`.
They introduce neither another rule family nor another derivation type.
Substitution and weakening consume the exact component typings carried by the
substitution rule.  The beta receipt exposes the source and target typings
already present in the accepted beta rule's premises.
-/

structure AdmissibleRule
    {Judgment : Type}
    (system : CheckedRuleSystem Judgment)
    (premises : List Judgment)
    (conclusion : Judgment) : Type where
  apply : system.DerivationList premises → system.Derivation conclusion

def substitutionTypingAdmissible
    {signature : ContextualSignature}
    (source target : RawContextCode signature)
    (substitution : RawSubstitutionCode signature source target)
    (term : RawTermCode signature target)
    (type : RawTypeCode signature target)
    (termTypingEnabled : signature.ruleRegime.termTyping = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises
        (.nonBeta
          (.substitutionTyping source target substitution term type)))
      (.hasType source
        (substituteTerm (fun index => substitution.termAt index) term)
        (substituteType (fun index => substitution.termAt index) type)) where
  apply premises :=
    .apply
      (acceptedNonBetaRule
        (.substitutionTyping source target substitution term type)
        termTypingEnabled)
      premises

def weakeningSubstitution
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (type : RawType signature scope) :
    RawSubstitutionCode signature
      (rawContextCode (.extend context type))
      (rawContextCode context) :=
  (RawRenamingCode.weakenSource
    (source := rawContextCode context)
    (target := rawContextCode context)
    type (RawRenamingCode.identity (rawContextCode context))).toSubstitution

theorem weakeningSubstitution_termAt
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (type : RawType signature scope)
    (index : Fin scope) :
    (weakeningSubstitution context type).termAt index =
      .var (weakenRenaming index) := by
  change
    (RawRenamingCode.weakenSource
      (source := rawContextCode context)
      (target := rawContextCode context)
      type (RawRenamingCode.identity (rawContextCode context))).toSubstitution.termAt
        index = .var (weakenRenaming index)
  exact
    (RawRenamingCode.termAt_toSubstitution
      (RawRenamingCode.weakenSource
        (source := rawContextCode context)
        (target := rawContextCode context)
        type (RawRenamingCode.identity (rawContextCode context)))
      index).trans
      (congrArg RawTerm.var
        ((RawRenamingCode.termAt_weakenSource type
          (RawRenamingCode.identity (rawContextCode context)) index).trans
          (congrArg Fin.succ
            (RawRenamingCode.termAt_identity
              (rawContextCode context) index))))

def weakeningTypingAdmissible
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (extensionType termType : RawType signature scope)
    (term : RawTerm signature scope)
    (termTypingEnabled : signature.ruleRegime.termTyping = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises
        (.nonBeta
          (.substitutionTyping
            (rawContextCode (.extend context extensionType))
            (rawContextCode context)
            (weakeningSubstitution context extensionType)
            term termType)))
      (.hasType (rawContextCode (.extend context extensionType))
        (renameTerm (weakenRenaming (scope := scope)) term)
        (renameType (weakenRenaming (scope := scope)) termType)) where
  apply premises := by
    let admitted :=
      substitutionTypingAdmissible
        (rawContextCode (.extend context extensionType))
        (rawContextCode context)
        (weakeningSubstitution context extensionType)
        term termType termTypingEnabled
    have termExact :
        substituteTerm
            (fun index =>
              (weakeningSubstitution context extensionType).termAt index)
            term =
          renameTerm (weakenRenaming (scope := scope)) term :=
      (substituteTerm_congr
        (fun index =>
          (weakeningSubstitution context extensionType).termAt index)
        (renamingSubstitution (weakenRenaming (scope := scope)))
        (weakeningSubstitution_termAt context extensionType)
        term).trans
        (substituteTerm_ofRenaming
          (weakenRenaming (scope := scope)) term)
    have typeExact :
        substituteType
            (fun index =>
              (weakeningSubstitution context extensionType).termAt index)
            termType =
          renameType (weakenRenaming (scope := scope)) termType :=
      (substituteType_congr
        (fun index =>
          (weakeningSubstitution context extensionType).termAt index)
        (renamingSubstitution (weakenRenaming (scope := scope)))
        (weakeningSubstitution_termAt context extensionType)
        termType).trans
        (substituteType_ofRenaming
          (weakenRenaming (scope := scope)) termType)
    have judgmentExact :
        RawJudgment.hasType
            (rawContextCode (.extend context extensionType))
            (substituteTerm
              (fun index =>
                (weakeningSubstitution context extensionType).termAt index)
              term)
            (substituteType
              (fun index =>
                (weakeningSubstitution context extensionType).termAt index)
              termType) =
          RawJudgment.hasType
            (rawContextCode (.extend context extensionType))
            (renameTerm (weakenRenaming (scope := scope)) term)
            (renameType (weakenRenaming (scope := scope)) termType) := by
      exact
        (congrArg
          (fun weakenedTerm =>
            RawJudgment.hasType
              (rawContextCode (.extend context extensionType))
              weakenedTerm
              (substituteType
                (fun index =>
                  (weakeningSubstitution context extensionType).termAt index)
                termType))
          termExact).trans
        (congrArg
          (fun weakenedType =>
            RawJudgment.hasType
              (rawContextCode (.extend context extensionType))
              (renameTerm (weakenRenaming (scope := scope)) term)
              weakenedType)
          typeExact)
    exact judgmentExact ▸ admitted.apply premises

structure BetaTypingPremises
    {signature : ContextualSignature}
    (payload : RawBetaRulePayload signature) : Type where
  sourceTyping :
    (rawRuleSystem signature).Derivation
      (.hasType (rawContextCode payload.context)
        (betaSourceTerm payload.domain payload.body payload.argument)
        (betaTargetType payload.codomain payload.argument))
  targetTyping :
    (rawRuleSystem signature).Derivation
      (.hasType (rawContextCode payload.context)
        (betaTargetTerm payload.body payload.argument)
        (betaTargetType payload.codomain payload.argument))

def betaTypingPremises
    {signature : ContextualSignature}
    (payload : RawBetaRulePayload signature)
    (premises :
      (rawRuleSystem signature).DerivationList
        (rawRulePremises (.beta payload))) :
    BetaTypingPremises payload :=
  match premises with
  | .cons source (.cons target (.cons _ (.cons _ .nil))) => ⟨source, target⟩

def betaSubjectPreservation
    {signature : ContextualSignature}
    (payload : RawBetaRulePayload signature)
    (premises :
      (rawRuleSystem signature).DerivationList
        (rawRulePremises (.beta payload))) :
    (rawRuleSystem signature).Derivation
      (.hasType (rawContextCode payload.context)
        (betaTargetTerm payload.body payload.argument)
        (betaTargetType payload.codomain payload.argument)) :=
  (betaTypingPremises payload premises).targetTyping

/- AXIOM_AUDIT_BEGIN -/
#print axioms AdmissibleRule
#print axioms substitutionTypingAdmissible
#print axioms weakeningSubstitution
#print axioms weakeningSubstitution_termAt
#print axioms weakeningTypingAdmissible
#print axioms BetaTypingPremises
#print axioms betaTypingPremises
#print axioms betaSubjectPreservation
/- AXIOM_AUDIT_END -/
