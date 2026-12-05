import ConstitutiveCircularity.Theory.Core.DerivedRuleTranslation

/-!
# Premise-retaining compilation of derived rules

Some conservative extensions have source premises which become extensionally
redundant after erasure. Such a rule cannot in general be translated directly
into the erased target while also proving `usesEveryPremise`. This module
separates two authorities: a compiled rule system retains every mapped premise
as an open leaf, then an explicit compiler produces the extensional target
derivation. The latter projection may forget provenance; it is never confused
with the first translation.
-/

set_option autoImplicit false

namespace CheckedRuleSystem

/-- Target-judgment presentation of every accepted source rule. The raw rule
carrier is already the positively checked source rule, and its mapped premise
list is retained verbatim. -/
def premiseRetainingSystem
    {SourceJudgment TargetJudgment : Type}
    (Source : CheckedRuleSystem SourceJudgment)
    (Target : CheckedRuleSystem TargetJudgment)
    (mapJudgment : SourceJudgment → TargetJudgment) :
    CheckedRuleSystem TargetJudgment where
  judgmentEquality := Target.judgmentEquality
  RawRuleCode := Source.Rule
  ruleWellFormed := fun _rule => true
  rawPremises := fun rule => (Source.premises rule).map mapJudgment
  rawConclusion := fun rule => mapJudgment (Source.conclusion rule)

def premiseRetainingRule
    {SourceJudgment TargetJudgment : Type}
    {Source : CheckedRuleSystem SourceJudgment}
    {Target : CheckedRuleSystem TargetJudgment}
    {mapJudgment : SourceJudgment → TargetJudgment}
    (rule : Source.Rule) :
    (premiseRetainingSystem Source Target mapJudgment).Rule :=
  ⟨rule, rfl⟩

namespace PremiseRetaining

variable {SourceJudgment TargetJudgment : Type}
variable {Source : CheckedRuleSystem SourceJudgment}
variable {Target : CheckedRuleSystem TargetJudgment}
variable {mapJudgment : SourceJudgment → TargetJudgment}

private def mappedPremiseLeavesFrom
    {original : List SourceJudgment} :
    (current : List SourceJudgment) →
    ({judgment : SourceJudgment} →
      OrderedPremiseReference current judgment →
        MappedPremiseReference mapJudgment original
          (mapJudgment judgment)) →
    (premiseRetainingSystem Source Target mapJudgment).RelativeDerivationList
      (MappedPremiseReference mapJudgment original)
      (current.map mapJudgment)
  | [], _embed => .nil
  | _head :: tail, embed =>
      .cons (.leaf (embed .head))
        (mappedPremiseLeavesFrom tail
          (fun reference => embed (.tail reference)))

/-- One open leaf at every mapped source-premise position, in exact order. -/
def mappedPremiseLeaves :
    (judgments : List SourceJudgment) →
    (premiseRetainingSystem Source Target mapJudgment).RelativeDerivationList
      (MappedPremiseReference mapJudgment judgments)
      (judgments.map mapJudgment)
  | [] => .nil
  | head :: tail =>
      mappedPremiseLeavesFrom (head :: tail)
        (fun reference => MappedPremiseReference.ofSource mapJudgment reference)

private def mappedPremiseLeavesFromContains
    {original : List SourceJudgment} :
    {current : List SourceJudgment} →
    (embed : {judgment : SourceJudgment} →
      OrderedPremiseReference current judgment →
        MappedPremiseReference mapJudgment original
          (mapJudgment judgment)) →
    {judgment : SourceJudgment} →
    (reference : OrderedPremiseReference current judgment) →
      RelativeDerivationListContains
        (premiseRetainingSystem Source Target mapJudgment)
        (embed reference)
        (mappedPremiseLeavesFrom current embed)
  | _head :: _tail, _embed, _, .head => .head .leaf
  | _head :: tail, embed, _, .tail reference =>
      .tail
        (mappedPremiseLeavesFromContains
          (current := tail)
          (fun retained => embed (.tail retained)) reference)

/-- Every exact source-premise reference occurs in the retained leaf list. -/
def mappedPremiseLeavesContains :
    {judgments : List SourceJudgment} →
    {judgment : SourceJudgment} →
    (reference : OrderedPremiseReference judgments judgment) →
      RelativeDerivationListContains
        (premiseRetainingSystem Source Target mapJudgment)
        (MappedPremiseReference.ofSource mapJudgment reference)
        (mappedPremiseLeaves judgments)
  | head :: tail, _, reference =>
      mappedPremiseLeavesFromContains
        (current := head :: tail)
        (fun retained =>
          MappedPremiseReference.ofSource mapJudgment retained)
        reference

/-- Canonical derived translation into the premise-retaining target. -/
def translation :
    DerivedRuleTranslation Source
      (premiseRetainingSystem Source Target mapJudgment) where
  mapJudgment := mapJudgment
  realizeRule rule :=
    { derivation :=
        .apply (premiseRetainingRule (Target := Target) rule)
          (mappedPremiseLeaves (Source.premises rule))
      usesEveryPremise := fun reference =>
        .apply (mappedPremiseLeavesContains reference) }

end PremiseRetaining

/-- Extensional realization of every retained source rule in the final target
system. This compiler is deliberately distinct from the premise-retaining
translation. -/
structure PremiseRetainingCompiler
    {SourceJudgment TargetJudgment : Type}
    (Source : CheckedRuleSystem SourceJudgment)
    (Target : CheckedRuleSystem TargetJudgment)
    (mapJudgment : SourceJudgment → TargetJudgment) : Type where
  realizeRule : (rule : Source.Rule) →
    Target.DerivationList ((Source.premises rule).map mapJudgment) →
      Target.Derivation (mapJudgment (Source.conclusion rule))

namespace PremiseRetainingCompiler

variable {SourceJudgment TargetJudgment : Type}
variable {Source : CheckedRuleSystem SourceJudgment}
variable {Target : CheckedRuleSystem TargetJudgment}
variable {mapJudgment : SourceJudgment → TargetJudgment}

mutual
  def mapDerivationList
      (compiler : PremiseRetainingCompiler Source Target mapJudgment) :
      {judgments : List TargetJudgment} →
        (premiseRetainingSystem Source Target mapJudgment).DerivationList
          judgments →
        Target.DerivationList judgments
    | _, .nil => .nil
    | _, .cons head tail =>
        .cons (mapDerivation compiler head) (mapDerivationList compiler tail)

  def mapDerivation
      (compiler : PremiseRetainingCompiler Source Target mapJudgment) :
      {judgment : TargetJudgment} →
        (premiseRetainingSystem Source Target mapJudgment).Derivation judgment →
        Target.Derivation judgment
    | _, .apply rule premises =>
        compiler.realizeRule rule.1 (mapDerivationList compiler premises)
end

end PremiseRetainingCompiler
end CheckedRuleSystem

/- AXIOM_AUDIT_BEGIN -/
#print axioms CheckedRuleSystem.premiseRetainingSystem
#print axioms CheckedRuleSystem.premiseRetainingRule
#print axioms CheckedRuleSystem.PremiseRetaining.mappedPremiseLeaves
#print axioms CheckedRuleSystem.PremiseRetaining.mappedPremiseLeavesContains
#print axioms CheckedRuleSystem.PremiseRetaining.translation
#print axioms CheckedRuleSystem.PremiseRetainingCompiler
#print axioms CheckedRuleSystem.PremiseRetainingCompiler.mapDerivationList
#print axioms CheckedRuleSystem.PremiseRetainingCompiler.mapDerivation
/- AXIOM_AUDIT_END -/
