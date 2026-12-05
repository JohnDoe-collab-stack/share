import ConstitutiveCircularity.Theory.Contextual.Typing

/-!
# Equality admissibilities of the closed contextual rule system

Every construction below applies a constructor already present in
`RawRuleCode`.  The required regime equality is consumed when the checked rule
is formed, so the resulting derivation cannot bypass the executable checker.
-/

def betaEqualityAdmissible
    {signature : ContextualSignature}
    (payload : RawBetaRulePayload signature)
    (termEqualityEnabled : signature.ruleRegime.termEquality = true)
    (betaEnabled : signature.ruleRegime.beta = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises (.beta payload))
      (rawRuleConclusion (.beta payload)) where
  apply premises :=
    .apply (acceptedBetaRule payload (by
      rw [termEqualityEnabled, betaEnabled]
      rfl)) premises

def typeReflexivityAdmissible
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (type : RawType signature scope)
    (typeEqualityEnabled : signature.ruleRegime.typeEquality = true)
    (reflexivityEnabled : signature.ruleRegime.reflexivity = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises (.nonBeta (.typeReflexivity context type)))
      (.equalType (rawContextCode context) type type) where
  apply premises :=
    .apply
      (acceptedNonBetaRule (.typeReflexivity context type)
        (show
          (signature.ruleRegime.typeEquality &&
            signature.ruleRegime.reflexivity) = true by
          rw [typeEqualityEnabled, reflexivityEnabled]
          rfl))
      premises

def termReflexivityAdmissible
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (term : RawTerm signature scope)
    (type : RawType signature scope)
    (termEqualityEnabled : signature.ruleRegime.termEquality = true)
    (reflexivityEnabled : signature.ruleRegime.reflexivity = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises (.nonBeta (.termReflexivity context term type)))
      (.equalTerm (rawContextCode context) term term type) where
  apply premises :=
    .apply
      (acceptedNonBetaRule (.termReflexivity context term type)
        (show
          (signature.ruleRegime.termEquality &&
            signature.ruleRegime.reflexivity) = true by
          rw [termEqualityEnabled, reflexivityEnabled]
          rfl))
      premises

def typeSymmetryAdmissible
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left right : RawType signature scope)
    (typeEqualityEnabled : signature.ruleRegime.typeEquality = true)
    (symmetryEnabled : signature.ruleRegime.symmetry = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises (.nonBeta (.typeSymmetry context left right)))
      (.equalType (rawContextCode context) right left) where
  apply premises :=
    .apply
      (acceptedNonBetaRule (.typeSymmetry context left right)
        (show
          (signature.ruleRegime.typeEquality &&
            signature.ruleRegime.symmetry) = true by
          rw [typeEqualityEnabled, symmetryEnabled]
          rfl))
      premises

def termSymmetryAdmissible
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left right : RawTerm signature scope)
    (type : RawType signature scope)
    (termEqualityEnabled : signature.ruleRegime.termEquality = true)
    (symmetryEnabled : signature.ruleRegime.symmetry = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises (.nonBeta (.termSymmetry context left right type)))
      (.equalTerm (rawContextCode context) right left type) where
  apply premises :=
    .apply
      (acceptedNonBetaRule (.termSymmetry context left right type)
        (show
          (signature.ruleRegime.termEquality &&
            signature.ruleRegime.symmetry) = true by
          rw [termEqualityEnabled, symmetryEnabled]
          rfl))
      premises

def typeTransitivityAdmissible
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left middle right : RawType signature scope)
    (typeEqualityEnabled : signature.ruleRegime.typeEquality = true)
    (transitivityEnabled : signature.ruleRegime.transitivity = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises
        (.nonBeta (.typeTransitivity context left middle right)))
      (.equalType (rawContextCode context) left right) where
  apply premises :=
    .apply
      (acceptedNonBetaRule (.typeTransitivity context left middle right)
        (show
          (signature.ruleRegime.typeEquality &&
            signature.ruleRegime.transitivity) = true by
          rw [typeEqualityEnabled, transitivityEnabled]
          rfl))
      premises

def termTransitivityAdmissible
    {signature : ContextualSignature} {scope : Nat}
    (context : Context signature scope)
    (left middle right : RawTerm signature scope)
    (type : RawType signature scope)
    (termEqualityEnabled : signature.ruleRegime.termEquality = true)
    (transitivityEnabled : signature.ruleRegime.transitivity = true) :
    AdmissibleRule (rawRuleSystem signature)
      (rawRulePremises
        (.nonBeta (.termTransitivity context left middle right type)))
      (.equalTerm (rawContextCode context) left right type) where
  apply premises :=
    .apply
      (acceptedNonBetaRule
        (.termTransitivity context left middle right type)
        (show
          (signature.ruleRegime.termEquality &&
            signature.ruleRegime.transitivity) = true by
          rw [termEqualityEnabled, transitivityEnabled]
          rfl))
      premises

/- AXIOM_AUDIT_BEGIN -/
#print axioms betaEqualityAdmissible
#print axioms typeReflexivityAdmissible
#print axioms termReflexivityAdmissible
#print axioms typeSymmetryAdmissible
#print axioms termSymmetryAdmissible
#print axioms typeTransitivityAdmissible
#print axioms termTransitivityAdmissible
/- AXIOM_AUDIT_END -/
