import ConstitutiveCircularity.Reference.ReconstructiveDependent.RawJudgment

/-!
# Constructive codes for the independent reference syntax and judgments

Two mutually recursive ordinary codes carry syntax and exact relation-argument
lists.  Structurally recursive decoders are indexed by the requested category,
scope and relation arity. Equality is therefore decided downstream on these
non-dependent codes and reflected back through exact decoding, without
importing the extensionality dependency of generated equality for indexed
inductives.
-/

set_option autoImplicit false

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveDependent

mutual
  inductive ReferenceSyntaxCode : Type
  | typeEmpty
  | typeUnit
  | typePi : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | typeSigma : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | typeSum : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | typeIdentity : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceSyntaxCode
  | typeRelation : Nat → ReferenceArgumentCodeList →
      ReferenceSyntaxCode
  | typeW : ReferenceSyntaxCode → ReferenceSyntaxCode
  | termVariable : Nat → ReferenceSyntaxCode
  | termEmptyElim : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termUnit
  | termUnitElim : ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceSyntaxCode → ReferenceSyntaxCode
  | termAbstraction : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termApplication : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termPair : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termFirst : ReferenceSyntaxCode → ReferenceSyntaxCode
  | termSecond : ReferenceSyntaxCode → ReferenceSyntaxCode
  | termLeft : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termRight : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termSumElim : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceSyntaxCode → ReferenceSyntaxCode
  | termRefl : ReferenceSyntaxCode → ReferenceSyntaxCode
  | termIdentityElim : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termWSup : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termPolynomialMap : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | termWRec : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceSyntaxCode → ReferenceSyntaxCode
  | polynomialConstant : ReferenceSyntaxCode → ReferenceSyntaxCode
  | polynomialRecursive
  | polynomialSum : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  | polynomialProduct : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceSyntaxCode
  deriving DecidableEq

  inductive ReferenceArgumentCodeList : Type
    | nil
    | cons : ReferenceSyntaxCode → ReferenceSyntaxCode → ReferenceArgumentCodeList →
        ReferenceArgumentCodeList
    deriving DecidableEq
end

mutual
  def encodeReferenceType {signature : ReferenceSignature} {scope : Nat} :
      ReferenceType signature scope → ReferenceSyntaxCode
    | .empty => .typeEmpty
    | .unit => .typeUnit
    | .pi domain codomain =>
        .typePi (encodeReferenceType domain) (encodeReferenceType codomain)
    | .sigma domain codomain =>
        .typeSigma (encodeReferenceType domain) (encodeReferenceType codomain)
    | .sum left right => .typeSum (encodeReferenceType left) (encodeReferenceType right)
    | .identity type left right =>
        .typeIdentity (encodeReferenceType type) (encodeReferenceTerm left)
          (encodeReferenceTerm right)
    | .relation symbol arguments =>
        .typeRelation symbol.val (encodeReferenceRelationArguments arguments)
    | .w code => .typeW (encodeReferencePolynomial code)

  def encodeReferenceTerm {signature : ReferenceSignature} {scope : Nat} :
      ReferenceTerm signature scope → ReferenceSyntaxCode
    | .variable index => .termVariable index.val
    | .emptyElim result absurd =>
        .termEmptyElim (encodeReferenceType result) (encodeReferenceTerm absurd)
    | .unitIntro => .termUnit
    | .unitElim result case scrutinee =>
        .termUnitElim (encodeReferenceType result) (encodeReferenceTerm case)
          (encodeReferenceTerm scrutinee)
    | .abstraction domain body =>
        .termAbstraction (encodeReferenceType domain) (encodeReferenceTerm body)
    | .application function argument =>
        .termApplication (encodeReferenceTerm function) (encodeReferenceTerm argument)
    | .pair first second =>
        .termPair (encodeReferenceTerm first) (encodeReferenceTerm second)
    | .first pair => .termFirst (encodeReferenceTerm pair)
    | .second pair => .termSecond (encodeReferenceTerm pair)
    | .left right value =>
        .termLeft (encodeReferenceType right) (encodeReferenceTerm value)
    | .right left value =>
        .termRight (encodeReferenceType left) (encodeReferenceTerm value)
    | .sumElim result scrutinee leftCase rightCase =>
        .termSumElim (encodeReferenceType result) (encodeReferenceTerm scrutinee)
          (encodeReferenceTerm leftCase) (encodeReferenceTerm rightCase)
    | .refl value => .termRefl (encodeReferenceTerm value)
    | .identityElim motive reflexiveCase left right proof =>
        .termIdentityElim (encodeReferenceType motive)
          (encodeReferenceTerm reflexiveCase) (encodeReferenceTerm left)
          (encodeReferenceTerm right) (encodeReferenceTerm proof)
    | .wSup code layer =>
        .termWSup (encodeReferencePolynomial code) (encodeReferenceTerm layer)
    | .polynomialMap code source target function layer =>
        .termPolynomialMap (encodeReferencePolynomial code) (encodeReferenceType source)
          (encodeReferenceType target) (encodeReferenceTerm function) (encodeReferenceTerm layer)
    | .wRec code result step tree =>
        .termWRec (encodeReferencePolynomial code) (encodeReferenceType result)
          (encodeReferenceTerm step) (encodeReferenceTerm tree)

  def encodeReferenceRelationArguments
      {signature : ReferenceSignature} {scope arity : Nat} :
      ReferenceRelationArguments signature scope arity → ReferenceArgumentCodeList
    | .nil => .nil
    | .cons domain term tail =>
        .cons (encodeReferenceType domain) (encodeReferenceTerm term)
          (encodeReferenceRelationArguments tail)

  def encodeReferencePolynomial
      {signature : ReferenceSignature} {scope : Nat} :
      ReferencePolynomial signature scope → ReferenceSyntaxCode
    | .constant type => .polynomialConstant (encodeReferenceType type)
    | .recursive => .polynomialRecursive
    | .sum left right =>
        .polynomialSum (encodeReferencePolynomial left) (encodeReferencePolynomial right)
    | .product domain body =>
        .polynomialProduct (encodeReferenceType domain) (encodeReferencePolynomial body)
end

def referenceFinOfNat? (bound value : Nat) : Option (Fin bound) :=
  if inside : value < bound then some ⟨value, inside⟩ else none

theorem referenceFinOfNat?_exact {bound : Nat} (value : Fin bound) :
    referenceFinOfNat? bound value.val = some value := by
  unfold referenceFinOfNat?
  rw [dif_pos value.isLt]

mutual
  def decodeReferenceType (signature : ReferenceSignature) (scope : Nat)
      (code : ReferenceSyntaxCode) : Option (ReferenceType signature scope) :=
    match code with
    | .typeEmpty => some .empty
    | .typeUnit => some .unit
    | .typePi domainCode codomainCode =>
        match decodeReferenceType signature scope domainCode with
        | some domain =>
            match decodeReferenceType signature (scope + 1) codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .typeSigma domainCode codomainCode =>
        match decodeReferenceType signature scope domainCode with
        | some domain =>
            match decodeReferenceType signature (scope + 1) codomainCode with
            | some codomain => some (.sigma domain codomain)
            | none => none
        | none => none
    | .typeSum leftCode rightCode =>
        match decodeReferenceType signature scope leftCode with
        | some left =>
            match decodeReferenceType signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .typeIdentity typeCode leftCode rightCode =>
        match decodeReferenceType signature scope typeCode with
        | some type =>
            match decodeReferenceTerm signature scope leftCode with
            | some left =>
                match decodeReferenceTerm signature scope rightCode with
                | some right => some (.identity type left right)
                | none => none
            | none => none
        | none => none
    | .typeRelation symbolCode argumentCodes =>
        match referenceFinOfNat? signature.relationCount symbolCode with
        | some symbol =>
            match decodeReferenceRelationArguments signature scope
                (signature.relationArity symbol) argumentCodes with
            | some arguments => some (.relation symbol arguments)
            | none => none
        | none => none
    | .typeW polynomialCode =>
        match decodeReferencePolynomial signature scope polynomialCode with
        | some code => some (.w code)
        | none => none
    | .termVariable _
    | .termEmptyElim _ _
    | .termUnit
    | .termUnitElim _ _ _
    | .termAbstraction _ _
    | .termApplication _ _
    | .termPair _ _
    | .termFirst _
    | .termSecond _
    | .termLeft _ _
    | .termRight _ _
    | .termSumElim _ _ _ _
    | .termRefl _
    | .termIdentityElim _ _ _ _ _
    | .termWSup _ _
    | .termPolynomialMap _ _ _ _ _
    | .termWRec _ _ _ _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _ => none

  def decodeReferenceTerm (signature : ReferenceSignature) (scope : Nat)
      (code : ReferenceSyntaxCode) : Option (ReferenceTerm signature scope) :=
    match code with
    | .termVariable indexCode =>
        match referenceFinOfNat? scope indexCode with
        | some index => some (.variable index)
        | none => none
    | .termEmptyElim resultCode absurdCode =>
        match decodeReferenceType signature scope resultCode with
        | some result =>
            match decodeReferenceTerm signature scope absurdCode with
            | some absurd => some (.emptyElim result absurd)
            | none => none
        | none => none
    | .termUnit => some .unitIntro
    | .termUnitElim resultCode caseCode scrutineeCode =>
        match decodeReferenceType signature scope resultCode with
        | some result =>
            match decodeReferenceTerm signature scope caseCode with
            | some case =>
                match decodeReferenceTerm signature scope scrutineeCode with
                | some scrutinee => some (.unitElim result case scrutinee)
                | none => none
            | none => none
        | none => none
    | .termAbstraction domainCode bodyCode =>
        match decodeReferenceType signature scope domainCode with
        | some domain =>
            match decodeReferenceTerm signature (scope + 1) bodyCode with
            | some body => some (.abstraction domain body)
            | none => none
        | none => none
    | .termApplication functionCode argumentCode =>
        match decodeReferenceTerm signature scope functionCode with
        | some function =>
            match decodeReferenceTerm signature scope argumentCode with
            | some argument => some (.application function argument)
            | none => none
        | none => none
    | .termPair firstCode secondCode =>
        match decodeReferenceTerm signature scope firstCode with
        | some first =>
            match decodeReferenceTerm signature scope secondCode with
            | some second => some (.pair first second)
            | none => none
        | none => none
    | .termFirst pairCode =>
        match decodeReferenceTerm signature scope pairCode with
        | some pair => some (.first pair)
        | none => none
    | .termSecond pairCode =>
        match decodeReferenceTerm signature scope pairCode with
        | some pair => some (.second pair)
        | none => none
    | .termLeft rightCode valueCode =>
        match decodeReferenceType signature scope rightCode with
        | some right =>
            match decodeReferenceTerm signature scope valueCode with
            | some value => some (.left right value)
            | none => none
        | none => none
    | .termRight leftCode valueCode =>
        match decodeReferenceType signature scope leftCode with
        | some left =>
            match decodeReferenceTerm signature scope valueCode with
            | some value => some (.right left value)
            | none => none
        | none => none
    | .termSumElim resultCode scrutineeCode leftCode rightCode =>
        match decodeReferenceType signature scope resultCode with
        | some result =>
            match decodeReferenceTerm signature scope scrutineeCode with
            | some scrutinee =>
                match decodeReferenceTerm signature (scope + 1) leftCode with
                | some leftCase =>
                    match decodeReferenceTerm signature (scope + 1) rightCode with
                    | some rightCase =>
                        some (.sumElim result scrutinee leftCase rightCase)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termRefl valueCode =>
        match decodeReferenceTerm signature scope valueCode with
        | some value => some (.refl value)
        | none => none
    | .termIdentityElim motiveCode reflexiveCode leftCode rightCode proofCode =>
        match decodeReferenceType signature (scope + 2) motiveCode with
        | some motive =>
            match decodeReferenceTerm signature scope reflexiveCode with
            | some reflexiveCase =>
                match decodeReferenceTerm signature scope leftCode with
                | some left =>
                    match decodeReferenceTerm signature scope rightCode with
                    | some right =>
                        match decodeReferenceTerm signature scope proofCode with
                        | some proof =>
                            some (.identityElim motive reflexiveCase
                              left right proof)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWSup code layerCode =>
        match decodeReferencePolynomial signature scope code with
        | some polynomial =>
            match decodeReferenceTerm signature scope layerCode with
            | some layer => some (.wSup polynomial layer)
            | none => none
        | none => none
    | .termPolynomialMap code sourceCode targetCode functionCode layerCode =>
        match decodeReferencePolynomial signature scope code with
        | some polynomial =>
            match decodeReferenceType signature scope sourceCode with
            | some source =>
                match decodeReferenceType signature scope targetCode with
                | some target =>
                    match decodeReferenceTerm signature scope functionCode with
                    | some function =>
                        match decodeReferenceTerm signature scope layerCode with
                        | some layer =>
                            some (.polynomialMap polynomial source target
                              function layer)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWRec code resultCode stepCode treeCode =>
        match decodeReferencePolynomial signature scope code with
        | some polynomial =>
            match decodeReferenceType signature scope resultCode with
            | some result =>
                match decodeReferenceTerm signature scope stepCode with
                | some step =>
                    match decodeReferenceTerm signature scope treeCode with
                    | some tree => some (.wRec polynomial result step tree)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .typeEmpty
    | .typeUnit
    | .typePi _ _
    | .typeSigma _ _
    | .typeSum _ _
    | .typeIdentity _ _ _
    | .typeRelation _ _
    | .typeW _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _ => none

  def decodeReferenceRelationArguments
      (signature : ReferenceSignature) (scope arity : Nat)
      (codes : ReferenceArgumentCodeList) :
      Option (ReferenceRelationArguments signature scope arity) :=
    match arity, codes with
    | 0, .nil => some .nil
    | arity + 1, .cons domainCode termCode tailCodes =>
        match decodeReferenceType signature scope domainCode with
        | some domain =>
            match decodeReferenceTerm signature scope termCode with
            | some term =>
                match decodeReferenceRelationArguments signature scope arity
                    tailCodes with
                | some tail => some (.cons domain term tail)
                | none => none
            | none => none
        | none => none
    | 0, .cons _ _ _ => none
    | _ + 1, .nil => none

  def decodeReferencePolynomial (signature : ReferenceSignature) (scope : Nat)
      (code : ReferenceSyntaxCode) : Option (ReferencePolynomial signature scope) :=
    match code with
    | .polynomialConstant typeCode =>
        match decodeReferenceType signature scope typeCode with
        | some type => some (.constant type)
        | none => none
    | .polynomialRecursive => some .recursive
    | .polynomialSum leftCode rightCode =>
        match decodeReferencePolynomial signature scope leftCode with
        | some left =>
            match decodeReferencePolynomial signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .polynomialProduct domainCode bodyCode =>
        match decodeReferenceType signature scope domainCode with
        | some domain =>
            match decodeReferencePolynomial signature (scope + 1) bodyCode with
            | some body => some (.product domain body)
            | none => none
        | none => none
    | .typeEmpty
    | .typeUnit
    | .typePi _ _
    | .typeSigma _ _
    | .typeSum _ _
    | .typeIdentity _ _ _
    | .typeRelation _ _
    | .typeW _
    | .termVariable _
    | .termEmptyElim _ _
    | .termUnit
    | .termUnitElim _ _ _
    | .termAbstraction _ _
    | .termApplication _ _
    | .termPair _ _
    | .termFirst _
    | .termSecond _
    | .termLeft _ _
    | .termRight _ _
    | .termSumElim _ _ _ _
    | .termRefl _
    | .termIdentityElim _ _ _ _ _
    | .termWSup _ _
    | .termPolynomialMap _ _ _ _ _
    | .termWRec _ _ _ _ => none
end

set_option linter.defProp false in
mutual
  def decode_encode_reference_type
      {signature : ReferenceSignature} {scope : Nat}
      (type : ReferenceType signature scope) :
      decodeReferenceType signature scope (encodeReferenceType type) = some type :=
    match type with
    | .empty => rfl
    | .unit => rfl
    | .pi domain codomain => by
        simp only [encodeReferenceType, decodeReferenceType]
        rw [decode_encode_reference_type domain, decode_encode_reference_type codomain]
    | .sigma domain codomain => by
        simp only [encodeReferenceType, decodeReferenceType]
        rw [decode_encode_reference_type domain, decode_encode_reference_type codomain]
    | .sum left right => by
        simp only [encodeReferenceType, decodeReferenceType]
        rw [decode_encode_reference_type left, decode_encode_reference_type right]
    | .identity type left right => by
        simp only [encodeReferenceType, decodeReferenceType]
        rw [decode_encode_reference_type type, decode_encode_reference_term left,
          decode_encode_reference_term right]
    | .relation symbol arguments => by
        simp only [encodeReferenceType, decodeReferenceType]
        rw [referenceFinOfNat?_exact]
        simp only
        rw [decode_encode_reference_relation_arguments arguments]
    | .w code => by
        simp only [encodeReferenceType, decodeReferenceType]
        rw [decode_encode_reference_polynomial code]

  def decode_encode_reference_term
      {signature : ReferenceSignature} {scope : Nat}
      (term : ReferenceTerm signature scope) :
      decodeReferenceTerm signature scope (encodeReferenceTerm term) = some term :=
    match term with
    | .variable index => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [referenceFinOfNat?_exact]
    | .emptyElim result absurd => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_type result, decode_encode_reference_term absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_type result, decode_encode_reference_term case,
          decode_encode_reference_term scrutinee]
    | .abstraction domain body => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_type domain, decode_encode_reference_term body]
    | .application function argument => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_term function,
          decode_encode_reference_term argument]
    | .pair first second => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_term first, decode_encode_reference_term second]
    | .first pair => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_term pair]
    | .second pair => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_term pair]
    | .left right value => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_type right, decode_encode_reference_term value]
    | .right left value => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_type left, decode_encode_reference_term value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_type result, decode_encode_reference_term scrutinee,
          decode_encode_reference_term leftCase,
          decode_encode_reference_term rightCase]
    | .refl value => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_term value]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_type motive,
          decode_encode_reference_term reflexiveCase,
          decode_encode_reference_term left, decode_encode_reference_term right,
          decode_encode_reference_term proof]
    | .wSup code layer => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_polynomial code,
          decode_encode_reference_term layer]
    | .polynomialMap code source target function layer => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_polynomial code,
          decode_encode_reference_type source, decode_encode_reference_type target,
          decode_encode_reference_term function, decode_encode_reference_term layer]
    | .wRec code result step tree => by
        simp only [encodeReferenceTerm, decodeReferenceTerm]
        rw [decode_encode_reference_polynomial code,
          decode_encode_reference_type result, decode_encode_reference_term step,
          decode_encode_reference_term tree]

  def decode_encode_reference_relation_arguments
      {signature : ReferenceSignature} {scope arity : Nat}
      (arguments : ReferenceRelationArguments signature scope arity) :
      decodeReferenceRelationArguments signature scope arity
          (encodeReferenceRelationArguments arguments) = some arguments :=
    match arguments with
    | .nil => rfl
    | .cons domain term tail => by
        simp only [encodeReferenceRelationArguments, decodeReferenceRelationArguments]
        rw [decode_encode_reference_type domain, decode_encode_reference_term term,
          decode_encode_reference_relation_arguments tail]

  def decode_encode_reference_polynomial
      {signature : ReferenceSignature} {scope : Nat}
      (code : ReferencePolynomial signature scope) :
      decodeReferencePolynomial signature scope (encodeReferencePolynomial code) =
        some code :=
    match code with
    | .constant type => by
        simp only [encodeReferencePolynomial, decodeReferencePolynomial]
        rw [decode_encode_reference_type type]
    | .recursive => rfl
    | .sum left right => by
        simp only [encodeReferencePolynomial, decodeReferencePolynomial]
        rw [decode_encode_reference_polynomial left,
          decode_encode_reference_polynomial right]
    | .product domain body => by
        simp only [encodeReferencePolynomial, decodeReferencePolynomial]
        rw [decode_encode_reference_type domain,
          decode_encode_reference_polynomial body]
end

structure ReferenceContextCode : Type where
  scope : Nat
  entries : List ReferenceSyntaxCode
  deriving DecidableEq

def encodeReferenceContext {signature : ReferenceSignature} {scope : Nat} :
    ReferenceContext signature scope → List ReferenceSyntaxCode
  | .empty => []
  | .extend initial type => encodeReferenceType type :: encodeReferenceContext initial

def decodeReferenceContext (signature : ReferenceSignature) :
    (scope : Nat) → List ReferenceSyntaxCode → Option (ReferenceContext signature scope)
  | 0, [] => some .empty
  | scope + 1, typeCode :: initialCodes =>
      match decodeReferenceType signature scope typeCode with
      | some type =>
          match decodeReferenceContext signature scope initialCodes with
          | some initial => some (.extend initial type)
          | none => none
      | none => none
  | 0, _ :: _ => none
  | _ + 1, [] => none

set_option linter.defProp false in
def decode_encode_reference_context
    {signature : ReferenceSignature} {scope : Nat}
    (context : ReferenceContext signature scope) :
    decodeReferenceContext signature scope (encodeReferenceContext context) =
      some context :=
  match context with
  | .empty => rfl
  | .extend initial type => by
      simp only [encodeReferenceContext, decodeReferenceContext]
      rw [decode_encode_reference_type type]
      rw [decode_encode_reference_context initial]

inductive ReferenceJudgmentCode : Type
  | wellFormedContext : ReferenceContextCode → ReferenceJudgmentCode
  | wellFormedType : ReferenceContextCode → ReferenceSyntaxCode → ReferenceJudgmentCode
  | wellFormedPolynomial : ReferenceContextCode → ReferenceSyntaxCode → ReferenceJudgmentCode
  | hasType : ReferenceContextCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceJudgmentCode
  | equalType : ReferenceContextCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceJudgmentCode
  | equalTerm : ReferenceContextCode → ReferenceSyntaxCode → ReferenceSyntaxCode →
      ReferenceSyntaxCode → ReferenceJudgmentCode
  deriving DecidableEq

private def contextCode {signature : ReferenceSignature} {scope : Nat}
    (context : ReferenceContext signature scope) : ReferenceContextCode :=
  ⟨scope, encodeReferenceContext context⟩

def encodeReferenceJudgment {signature : ReferenceSignature} :
    ReferenceJudgment signature → ReferenceJudgmentCode
  | .wellFormedContext context => .wellFormedContext (contextCode context)
  | .wellFormedType context type =>
      .wellFormedType (contextCode context) (encodeReferenceType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (contextCode context) (encodeReferencePolynomial code)
  | .hasType context term type =>
      .hasType (contextCode context) (encodeReferenceTerm term) (encodeReferenceType type)
  | .equalType context left right =>
      .equalType (contextCode context) (encodeReferenceType left)
        (encodeReferenceType right)
  | .equalTerm context left right type =>
      .equalTerm (contextCode context) (encodeReferenceTerm left)
        (encodeReferenceTerm right) (encodeReferenceType type)

def decodeReferenceJudgment (signature : ReferenceSignature) :
    ReferenceJudgmentCode → Option (ReferenceJudgment signature)
  | .wellFormedContext ⟨scope, entries⟩ =>
      match decodeReferenceContext signature scope entries with
      | some context => some (.wellFormedContext context)
      | none => none
  | .wellFormedType ⟨scope, entries⟩ typeCode =>
      match decodeReferenceContext signature scope entries with
      | some context =>
          match decodeReferenceType signature scope typeCode with
          | some type => some (.wellFormedType context type)
          | none => none
      | none => none
  | .wellFormedPolynomial ⟨scope, entries⟩ polynomialCode =>
      match decodeReferenceContext signature scope entries with
      | some context =>
          match decodeReferencePolynomial signature scope polynomialCode with
          | some code => some (.wellFormedPolynomial context code)
          | none => none
      | none => none
  | .hasType ⟨scope, entries⟩ termCode typeCode =>
      match decodeReferenceContext signature scope entries with
      | some context =>
          match decodeReferenceTerm signature scope termCode with
          | some term =>
              match decodeReferenceType signature scope typeCode with
              | some type => some (.hasType context term type)
              | none => none
          | none => none
      | none => none
  | .equalType ⟨scope, entries⟩ leftCode rightCode =>
      match decodeReferenceContext signature scope entries with
      | some context =>
          match decodeReferenceType signature scope leftCode with
          | some left =>
              match decodeReferenceType signature scope rightCode with
              | some right => some (.equalType context left right)
              | none => none
          | none => none
      | none => none
  | .equalTerm ⟨scope, entries⟩ leftCode rightCode typeCode =>
      match decodeReferenceContext signature scope entries with
      | some context =>
          match decodeReferenceTerm signature scope leftCode with
          | some left =>
              match decodeReferenceTerm signature scope rightCode with
              | some right =>
                  match decodeReferenceType signature scope typeCode with
                  | some type => some (.equalTerm context left right type)
                  | none => none
              | none => none
          | none => none
      | none => none

set_option linter.defProp false in
def decode_encode_reference_judgment {signature : ReferenceSignature}
    (judgment : ReferenceJudgment signature) :
    decodeReferenceJudgment signature (encodeReferenceJudgment judgment) =
      some judgment :=
  match judgment with
  | .wellFormedContext context => by
      simp only [encodeReferenceJudgment, decodeReferenceJudgment, contextCode]
      rw [decode_encode_reference_context context]
  | .wellFormedType context type => by
      simp only [encodeReferenceJudgment, decodeReferenceJudgment, contextCode]
      rw [decode_encode_reference_context context, decode_encode_reference_type type]
  | .wellFormedPolynomial context code => by
      simp only [encodeReferenceJudgment, decodeReferenceJudgment, contextCode]
      rw [decode_encode_reference_context context,
        decode_encode_reference_polynomial code]
  | .hasType context term type => by
      simp only [encodeReferenceJudgment, decodeReferenceJudgment, contextCode]
      rw [decode_encode_reference_context context, decode_encode_reference_term term,
        decode_encode_reference_type type]
  | .equalType context left right => by
      simp only [encodeReferenceJudgment, decodeReferenceJudgment, contextCode]
      rw [decode_encode_reference_context context, decode_encode_reference_type left,
        decode_encode_reference_type right]
  | .equalTerm context left right type => by
      simp only [encodeReferenceJudgment, decodeReferenceJudgment, contextCode]
      rw [decode_encode_reference_context context, decode_encode_reference_term left,
        decode_encode_reference_term right, decode_encode_reference_type type]

theorem encodeReferenceJudgment_injective {signature : ReferenceSignature} :
    Function.Injective (@encodeReferenceJudgment signature) := by
  intro left right exact
  have decoded := congrArg (decodeReferenceJudgment signature) exact
  rw [decode_encode_reference_judgment left,
    decode_encode_reference_judgment right] at decoded
  exact Option.some.inj decoded

def referenceJudgmentEquality {signature : ReferenceSignature}
    (left right : ReferenceJudgment signature) : Decidable (left = right) :=
  match decEq (encodeReferenceJudgment left) (encodeReferenceJudgment right) with
  | isTrue exact => isTrue (encodeReferenceJudgment_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeReferenceJudgment exact))

end ReconstructiveDependent
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceSyntaxCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.instDecidableEqReferenceSyntaxCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.instDecidableEqReferenceArgumentCodeList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeReferenceType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeReferenceTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeReferenceRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeReferencePolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decodeReferenceType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decodeReferenceTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decodeReferenceRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decodeReferencePolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decode_encode_reference_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decode_encode_reference_term
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decode_encode_reference_relation_arguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decode_encode_reference_polynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceContextCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.instDecidableEqReferenceContextCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeReferenceContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decodeReferenceContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decode_encode_reference_context
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.ReferenceJudgmentCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.instDecidableEqReferenceJudgmentCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeReferenceJudgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decodeReferenceJudgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.decode_encode_reference_judgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.encodeReferenceJudgment_injective
#print axioms ConstitutiveCircularity.Reference.ReconstructiveDependent.referenceJudgmentEquality
/- AXIOM_AUDIT_END -/
