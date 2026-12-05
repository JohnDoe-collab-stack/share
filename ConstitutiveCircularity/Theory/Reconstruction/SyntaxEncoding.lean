import ConstitutiveCircularity.Theory.Reconstruction.Judgment

/-!
# Constructive codes for `K1p` syntax and judgments

Two mutually recursive ordinary codes carry syntax and exact relation-argument
lists.  Structurally recursive decoders are indexed by the requested category,
scope and relation arity. Equality is therefore decided downstream on these
non-dependent codes and reflected back through exact decoding, without
importing the extensionality dependency of generated equality for indexed
inductives.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

mutual
  inductive K1pSyntaxCode : Type
  | typeEmpty
  | typeUnit
  | typePi : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | typeSigma : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | typeSum : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | typeIdentity : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pSyntaxCode
  | typeRelation : Nat → K1pArgumentCodeList →
      K1pSyntaxCode
  | typeW : K1pSyntaxCode → K1pSyntaxCode
  | termVariable : Nat → K1pSyntaxCode
  | termEmptyElim : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termUnit
  | termUnitElim : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pSyntaxCode
  | termAbstraction : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termApplication : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termPair : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termFirst : K1pSyntaxCode → K1pSyntaxCode
  | termSecond : K1pSyntaxCode → K1pSyntaxCode
  | termLeft : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termRight : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termSumElim : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pSyntaxCode → K1pSyntaxCode
  | termRefl : K1pSyntaxCode → K1pSyntaxCode
  | termIdentityElim : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termWSup : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termPolynomialMap : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | termWRec : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pSyntaxCode → K1pSyntaxCode
  | polynomialConstant : K1pSyntaxCode → K1pSyntaxCode
  | polynomialRecursive
  | polynomialSum : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  | polynomialProduct : K1pSyntaxCode → K1pSyntaxCode → K1pSyntaxCode
  deriving DecidableEq

  inductive K1pArgumentCodeList : Type
    | nil
    | cons : K1pSyntaxCode → K1pSyntaxCode → K1pArgumentCodeList →
        K1pArgumentCodeList
    deriving DecidableEq
end

mutual
  def encodeK1pType {signature : K1pBindingSignature} {scope : Nat} :
      K1pRawType signature scope → K1pSyntaxCode
    | .empty => .typeEmpty
    | .unit => .typeUnit
    | .pi domain codomain =>
        .typePi (encodeK1pType domain) (encodeK1pType codomain)
    | .sigma domain codomain =>
        .typeSigma (encodeK1pType domain) (encodeK1pType codomain)
    | .sum left right => .typeSum (encodeK1pType left) (encodeK1pType right)
    | .identity type left right =>
        .typeIdentity (encodeK1pType type) (encodeK1pTerm left)
          (encodeK1pTerm right)
    | .relation symbol arguments =>
        .typeRelation symbol.val (encodeK1pRelationArguments arguments)
    | .w code => .typeW (encodeK1pPolynomial code)

  def encodeK1pTerm {signature : K1pBindingSignature} {scope : Nat} :
      K1pRawTerm signature scope → K1pSyntaxCode
    | .variable index => .termVariable index.val
    | .emptyElim result absurd =>
        .termEmptyElim (encodeK1pType result) (encodeK1pTerm absurd)
    | .unitIntro => .termUnit
    | .unitElim result case scrutinee =>
        .termUnitElim (encodeK1pType result) (encodeK1pTerm case)
          (encodeK1pTerm scrutinee)
    | .abstraction domain body =>
        .termAbstraction (encodeK1pType domain) (encodeK1pTerm body)
    | .application function argument =>
        .termApplication (encodeK1pTerm function) (encodeK1pTerm argument)
    | .pair first second =>
        .termPair (encodeK1pTerm first) (encodeK1pTerm second)
    | .first pair => .termFirst (encodeK1pTerm pair)
    | .second pair => .termSecond (encodeK1pTerm pair)
    | .left right value =>
        .termLeft (encodeK1pType right) (encodeK1pTerm value)
    | .right left value =>
        .termRight (encodeK1pType left) (encodeK1pTerm value)
    | .sumElim result scrutinee leftCase rightCase =>
        .termSumElim (encodeK1pType result) (encodeK1pTerm scrutinee)
          (encodeK1pTerm leftCase) (encodeK1pTerm rightCase)
    | .refl value => .termRefl (encodeK1pTerm value)
    | .identityElim motive reflexiveCase left right proof =>
        .termIdentityElim (encodeK1pType motive)
          (encodeK1pTerm reflexiveCase) (encodeK1pTerm left)
          (encodeK1pTerm right) (encodeK1pTerm proof)
    | .wSup code layer =>
        .termWSup (encodeK1pPolynomial code) (encodeK1pTerm layer)
    | .polynomialMap code source target function layer =>
        .termPolynomialMap (encodeK1pPolynomial code) (encodeK1pType source)
          (encodeK1pType target) (encodeK1pTerm function) (encodeK1pTerm layer)
    | .wRec code result step tree =>
        .termWRec (encodeK1pPolynomial code) (encodeK1pType result)
          (encodeK1pTerm step) (encodeK1pTerm tree)

  def encodeK1pRelationArguments
      {signature : K1pBindingSignature} {scope arity : Nat} :
      K1pRelationArguments signature scope arity → K1pArgumentCodeList
    | .nil => .nil
    | .cons domain term tail =>
        .cons (encodeK1pType domain) (encodeK1pTerm term)
          (encodeK1pRelationArguments tail)

  def encodeK1pPolynomial
      {signature : K1pBindingSignature} {scope : Nat} :
      K1pPolynomialCode signature scope → K1pSyntaxCode
    | .constant type => .polynomialConstant (encodeK1pType type)
    | .recursive => .polynomialRecursive
    | .sum left right =>
        .polynomialSum (encodeK1pPolynomial left) (encodeK1pPolynomial right)
    | .product domain body =>
        .polynomialProduct (encodeK1pType domain) (encodeK1pPolynomial body)
end

def k1pFinOfNat? (bound value : Nat) : Option (Fin bound) :=
  if inside : value < bound then some ⟨value, inside⟩ else none

theorem k1pFinOfNat?_exact {bound : Nat} (value : Fin bound) :
    k1pFinOfNat? bound value.val = some value := by
  unfold k1pFinOfNat?
  rw [dif_pos value.isLt]

mutual
  def decodeK1pType (signature : K1pBindingSignature) (scope : Nat)
      (code : K1pSyntaxCode) : Option (K1pRawType signature scope) :=
    match code with
    | .typeEmpty => some .empty
    | .typeUnit => some .unit
    | .typePi domainCode codomainCode =>
        match decodeK1pType signature scope domainCode with
        | some domain =>
            match decodeK1pType signature (scope + 1) codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .typeSigma domainCode codomainCode =>
        match decodeK1pType signature scope domainCode with
        | some domain =>
            match decodeK1pType signature (scope + 1) codomainCode with
            | some codomain => some (.sigma domain codomain)
            | none => none
        | none => none
    | .typeSum leftCode rightCode =>
        match decodeK1pType signature scope leftCode with
        | some left =>
            match decodeK1pType signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .typeIdentity typeCode leftCode rightCode =>
        match decodeK1pType signature scope typeCode with
        | some type =>
            match decodeK1pTerm signature scope leftCode with
            | some left =>
                match decodeK1pTerm signature scope rightCode with
                | some right => some (.identity type left right)
                | none => none
            | none => none
        | none => none
    | .typeRelation symbolCode argumentCodes =>
        match k1pFinOfNat? signature.relationCount symbolCode with
        | some symbol =>
            match decodeK1pRelationArguments signature scope
                (signature.relationArity symbol) argumentCodes with
            | some arguments => some (.relation symbol arguments)
            | none => none
        | none => none
    | .typeW polynomialCode =>
        match decodeK1pPolynomial signature scope polynomialCode with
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

  def decodeK1pTerm (signature : K1pBindingSignature) (scope : Nat)
      (code : K1pSyntaxCode) : Option (K1pRawTerm signature scope) :=
    match code with
    | .termVariable indexCode =>
        match k1pFinOfNat? scope indexCode with
        | some index => some (.variable index)
        | none => none
    | .termEmptyElim resultCode absurdCode =>
        match decodeK1pType signature scope resultCode with
        | some result =>
            match decodeK1pTerm signature scope absurdCode with
            | some absurd => some (.emptyElim result absurd)
            | none => none
        | none => none
    | .termUnit => some .unitIntro
    | .termUnitElim resultCode caseCode scrutineeCode =>
        match decodeK1pType signature scope resultCode with
        | some result =>
            match decodeK1pTerm signature scope caseCode with
            | some case =>
                match decodeK1pTerm signature scope scrutineeCode with
                | some scrutinee => some (.unitElim result case scrutinee)
                | none => none
            | none => none
        | none => none
    | .termAbstraction domainCode bodyCode =>
        match decodeK1pType signature scope domainCode with
        | some domain =>
            match decodeK1pTerm signature (scope + 1) bodyCode with
            | some body => some (.abstraction domain body)
            | none => none
        | none => none
    | .termApplication functionCode argumentCode =>
        match decodeK1pTerm signature scope functionCode with
        | some function =>
            match decodeK1pTerm signature scope argumentCode with
            | some argument => some (.application function argument)
            | none => none
        | none => none
    | .termPair firstCode secondCode =>
        match decodeK1pTerm signature scope firstCode with
        | some first =>
            match decodeK1pTerm signature scope secondCode with
            | some second => some (.pair first second)
            | none => none
        | none => none
    | .termFirst pairCode =>
        match decodeK1pTerm signature scope pairCode with
        | some pair => some (.first pair)
        | none => none
    | .termSecond pairCode =>
        match decodeK1pTerm signature scope pairCode with
        | some pair => some (.second pair)
        | none => none
    | .termLeft rightCode valueCode =>
        match decodeK1pType signature scope rightCode with
        | some right =>
            match decodeK1pTerm signature scope valueCode with
            | some value => some (.left right value)
            | none => none
        | none => none
    | .termRight leftCode valueCode =>
        match decodeK1pType signature scope leftCode with
        | some left =>
            match decodeK1pTerm signature scope valueCode with
            | some value => some (.right left value)
            | none => none
        | none => none
    | .termSumElim resultCode scrutineeCode leftCode rightCode =>
        match decodeK1pType signature scope resultCode with
        | some result =>
            match decodeK1pTerm signature scope scrutineeCode with
            | some scrutinee =>
                match decodeK1pTerm signature (scope + 1) leftCode with
                | some leftCase =>
                    match decodeK1pTerm signature (scope + 1) rightCode with
                    | some rightCase =>
                        some (.sumElim result scrutinee leftCase rightCase)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termRefl valueCode =>
        match decodeK1pTerm signature scope valueCode with
        | some value => some (.refl value)
        | none => none
    | .termIdentityElim motiveCode reflexiveCode leftCode rightCode proofCode =>
        match decodeK1pType signature (scope + 2) motiveCode with
        | some motive =>
            match decodeK1pTerm signature scope reflexiveCode with
            | some reflexiveCase =>
                match decodeK1pTerm signature scope leftCode with
                | some left =>
                    match decodeK1pTerm signature scope rightCode with
                    | some right =>
                        match decodeK1pTerm signature scope proofCode with
                        | some proof =>
                            some (.identityElim motive reflexiveCase
                              left right proof)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWSup code layerCode =>
        match decodeK1pPolynomial signature scope code with
        | some polynomial =>
            match decodeK1pTerm signature scope layerCode with
            | some layer => some (.wSup polynomial layer)
            | none => none
        | none => none
    | .termPolynomialMap code sourceCode targetCode functionCode layerCode =>
        match decodeK1pPolynomial signature scope code with
        | some polynomial =>
            match decodeK1pType signature scope sourceCode with
            | some source =>
                match decodeK1pType signature scope targetCode with
                | some target =>
                    match decodeK1pTerm signature scope functionCode with
                    | some function =>
                        match decodeK1pTerm signature scope layerCode with
                        | some layer =>
                            some (.polynomialMap polynomial source target
                              function layer)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWRec code resultCode stepCode treeCode =>
        match decodeK1pPolynomial signature scope code with
        | some polynomial =>
            match decodeK1pType signature scope resultCode with
            | some result =>
                match decodeK1pTerm signature scope stepCode with
                | some step =>
                    match decodeK1pTerm signature scope treeCode with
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

  def decodeK1pRelationArguments
      (signature : K1pBindingSignature) (scope arity : Nat)
      (codes : K1pArgumentCodeList) :
      Option (K1pRelationArguments signature scope arity) :=
    match arity, codes with
    | 0, .nil => some .nil
    | arity + 1, .cons domainCode termCode tailCodes =>
        match decodeK1pType signature scope domainCode with
        | some domain =>
            match decodeK1pTerm signature scope termCode with
            | some term =>
                match decodeK1pRelationArguments signature scope arity
                    tailCodes with
                | some tail => some (.cons domain term tail)
                | none => none
            | none => none
        | none => none
    | 0, .cons _ _ _ => none
    | _ + 1, .nil => none

  def decodeK1pPolynomial (signature : K1pBindingSignature) (scope : Nat)
      (code : K1pSyntaxCode) : Option (K1pPolynomialCode signature scope) :=
    match code with
    | .polynomialConstant typeCode =>
        match decodeK1pType signature scope typeCode with
        | some type => some (.constant type)
        | none => none
    | .polynomialRecursive => some .recursive
    | .polynomialSum leftCode rightCode =>
        match decodeK1pPolynomial signature scope leftCode with
        | some left =>
            match decodeK1pPolynomial signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .polynomialProduct domainCode bodyCode =>
        match decodeK1pType signature scope domainCode with
        | some domain =>
            match decodeK1pPolynomial signature (scope + 1) bodyCode with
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
  def decode_encode_k1p_type
      {signature : K1pBindingSignature} {scope : Nat}
      (type : K1pRawType signature scope) :
      decodeK1pType signature scope (encodeK1pType type) = some type :=
    match type with
    | .empty => rfl
    | .unit => rfl
    | .pi domain codomain => by
        simp only [encodeK1pType, decodeK1pType]
        rw [decode_encode_k1p_type domain, decode_encode_k1p_type codomain]
    | .sigma domain codomain => by
        simp only [encodeK1pType, decodeK1pType]
        rw [decode_encode_k1p_type domain, decode_encode_k1p_type codomain]
    | .sum left right => by
        simp only [encodeK1pType, decodeK1pType]
        rw [decode_encode_k1p_type left, decode_encode_k1p_type right]
    | .identity type left right => by
        simp only [encodeK1pType, decodeK1pType]
        rw [decode_encode_k1p_type type, decode_encode_k1p_term left,
          decode_encode_k1p_term right]
    | .relation symbol arguments => by
        simp only [encodeK1pType, decodeK1pType]
        rw [k1pFinOfNat?_exact]
        simp only
        rw [decode_encode_k1p_relation_arguments arguments]
    | .w code => by
        simp only [encodeK1pType, decodeK1pType]
        rw [decode_encode_k1p_polynomial code]

  def decode_encode_k1p_term
      {signature : K1pBindingSignature} {scope : Nat}
      (term : K1pRawTerm signature scope) :
      decodeK1pTerm signature scope (encodeK1pTerm term) = some term :=
    match term with
    | .variable index => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [k1pFinOfNat?_exact]
    | .emptyElim result absurd => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_type result, decode_encode_k1p_term absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_type result, decode_encode_k1p_term case,
          decode_encode_k1p_term scrutinee]
    | .abstraction domain body => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_type domain, decode_encode_k1p_term body]
    | .application function argument => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_term function,
          decode_encode_k1p_term argument]
    | .pair first second => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_term first, decode_encode_k1p_term second]
    | .first pair => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_term pair]
    | .second pair => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_term pair]
    | .left right value => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_type right, decode_encode_k1p_term value]
    | .right left value => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_type left, decode_encode_k1p_term value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_type result, decode_encode_k1p_term scrutinee,
          decode_encode_k1p_term leftCase,
          decode_encode_k1p_term rightCase]
    | .refl value => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_term value]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_type motive,
          decode_encode_k1p_term reflexiveCase,
          decode_encode_k1p_term left, decode_encode_k1p_term right,
          decode_encode_k1p_term proof]
    | .wSup code layer => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_polynomial code,
          decode_encode_k1p_term layer]
    | .polynomialMap code source target function layer => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_polynomial code,
          decode_encode_k1p_type source, decode_encode_k1p_type target,
          decode_encode_k1p_term function, decode_encode_k1p_term layer]
    | .wRec code result step tree => by
        simp only [encodeK1pTerm, decodeK1pTerm]
        rw [decode_encode_k1p_polynomial code,
          decode_encode_k1p_type result, decode_encode_k1p_term step,
          decode_encode_k1p_term tree]

  def decode_encode_k1p_relation_arguments
      {signature : K1pBindingSignature} {scope arity : Nat}
      (arguments : K1pRelationArguments signature scope arity) :
      decodeK1pRelationArguments signature scope arity
          (encodeK1pRelationArguments arguments) = some arguments :=
    match arguments with
    | .nil => rfl
    | .cons domain term tail => by
        simp only [encodeK1pRelationArguments, decodeK1pRelationArguments]
        rw [decode_encode_k1p_type domain, decode_encode_k1p_term term,
          decode_encode_k1p_relation_arguments tail]

  def decode_encode_k1p_polynomial
      {signature : K1pBindingSignature} {scope : Nat}
      (code : K1pPolynomialCode signature scope) :
      decodeK1pPolynomial signature scope (encodeK1pPolynomial code) =
        some code :=
    match code with
    | .constant type => by
        simp only [encodeK1pPolynomial, decodeK1pPolynomial]
        rw [decode_encode_k1p_type type]
    | .recursive => rfl
    | .sum left right => by
        simp only [encodeK1pPolynomial, decodeK1pPolynomial]
        rw [decode_encode_k1p_polynomial left,
          decode_encode_k1p_polynomial right]
    | .product domain body => by
        simp only [encodeK1pPolynomial, decodeK1pPolynomial]
        rw [decode_encode_k1p_type domain,
          decode_encode_k1p_polynomial body]
end

structure K1pContextCode : Type where
  scope : Nat
  entries : List K1pSyntaxCode
  deriving DecidableEq

def encodeK1pContext {signature : K1pBindingSignature} {scope : Nat} :
    K1pContext signature scope → List K1pSyntaxCode
  | .empty => []
  | .extend initial type => encodeK1pType type :: encodeK1pContext initial

def decodeK1pContext (signature : K1pBindingSignature) :
    (scope : Nat) → List K1pSyntaxCode → Option (K1pContext signature scope)
  | 0, [] => some .empty
  | scope + 1, typeCode :: initialCodes =>
      match decodeK1pType signature scope typeCode with
      | some type =>
          match decodeK1pContext signature scope initialCodes with
          | some initial => some (.extend initial type)
          | none => none
      | none => none
  | 0, _ :: _ => none
  | _ + 1, [] => none

set_option linter.defProp false in
def decode_encode_k1p_context
    {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope) :
    decodeK1pContext signature scope (encodeK1pContext context) =
      some context :=
  match context with
  | .empty => rfl
  | .extend initial type => by
      simp only [encodeK1pContext, decodeK1pContext]
      rw [decode_encode_k1p_type type]
      rw [decode_encode_k1p_context initial]

inductive K1pJudgmentCode : Type
  | wellFormedContext : K1pContextCode → K1pJudgmentCode
  | wellFormedType : K1pContextCode → K1pSyntaxCode → K1pJudgmentCode
  | wellFormedPolynomial : K1pContextCode → K1pSyntaxCode → K1pJudgmentCode
  | hasType : K1pContextCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pJudgmentCode
  | equalType : K1pContextCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pJudgmentCode
  | equalTerm : K1pContextCode → K1pSyntaxCode → K1pSyntaxCode →
      K1pSyntaxCode → K1pJudgmentCode
  deriving DecidableEq

private def contextCode {signature : K1pBindingSignature} {scope : Nat}
    (context : K1pContext signature scope) : K1pContextCode :=
  ⟨scope, encodeK1pContext context⟩

def encodeK1pJudgment {signature : K1pBindingSignature} :
    K1pJudgment signature → K1pJudgmentCode
  | .wellFormedContext context => .wellFormedContext (contextCode context)
  | .wellFormedType context type =>
      .wellFormedType (contextCode context) (encodeK1pType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (contextCode context) (encodeK1pPolynomial code)
  | .hasType context term type =>
      .hasType (contextCode context) (encodeK1pTerm term) (encodeK1pType type)
  | .equalType context left right =>
      .equalType (contextCode context) (encodeK1pType left)
        (encodeK1pType right)
  | .equalTerm context left right type =>
      .equalTerm (contextCode context) (encodeK1pTerm left)
        (encodeK1pTerm right) (encodeK1pType type)

def decodeK1pJudgment (signature : K1pBindingSignature) :
    K1pJudgmentCode → Option (K1pJudgment signature)
  | .wellFormedContext ⟨scope, entries⟩ =>
      match decodeK1pContext signature scope entries with
      | some context => some (.wellFormedContext context)
      | none => none
  | .wellFormedType ⟨scope, entries⟩ typeCode =>
      match decodeK1pContext signature scope entries with
      | some context =>
          match decodeK1pType signature scope typeCode with
          | some type => some (.wellFormedType context type)
          | none => none
      | none => none
  | .wellFormedPolynomial ⟨scope, entries⟩ polynomialCode =>
      match decodeK1pContext signature scope entries with
      | some context =>
          match decodeK1pPolynomial signature scope polynomialCode with
          | some code => some (.wellFormedPolynomial context code)
          | none => none
      | none => none
  | .hasType ⟨scope, entries⟩ termCode typeCode =>
      match decodeK1pContext signature scope entries with
      | some context =>
          match decodeK1pTerm signature scope termCode with
          | some term =>
              match decodeK1pType signature scope typeCode with
              | some type => some (.hasType context term type)
              | none => none
          | none => none
      | none => none
  | .equalType ⟨scope, entries⟩ leftCode rightCode =>
      match decodeK1pContext signature scope entries with
      | some context =>
          match decodeK1pType signature scope leftCode with
          | some left =>
              match decodeK1pType signature scope rightCode with
              | some right => some (.equalType context left right)
              | none => none
          | none => none
      | none => none
  | .equalTerm ⟨scope, entries⟩ leftCode rightCode typeCode =>
      match decodeK1pContext signature scope entries with
      | some context =>
          match decodeK1pTerm signature scope leftCode with
          | some left =>
              match decodeK1pTerm signature scope rightCode with
              | some right =>
                  match decodeK1pType signature scope typeCode with
                  | some type => some (.equalTerm context left right type)
                  | none => none
              | none => none
          | none => none
      | none => none

set_option linter.defProp false in
def decode_encode_k1p_judgment {signature : K1pBindingSignature}
    (judgment : K1pJudgment signature) :
    decodeK1pJudgment signature (encodeK1pJudgment judgment) =
      some judgment :=
  match judgment with
  | .wellFormedContext context => by
      simp only [encodeK1pJudgment, decodeK1pJudgment, contextCode]
      rw [decode_encode_k1p_context context]
  | .wellFormedType context type => by
      simp only [encodeK1pJudgment, decodeK1pJudgment, contextCode]
      rw [decode_encode_k1p_context context, decode_encode_k1p_type type]
  | .wellFormedPolynomial context code => by
      simp only [encodeK1pJudgment, decodeK1pJudgment, contextCode]
      rw [decode_encode_k1p_context context,
        decode_encode_k1p_polynomial code]
  | .hasType context term type => by
      simp only [encodeK1pJudgment, decodeK1pJudgment, contextCode]
      rw [decode_encode_k1p_context context, decode_encode_k1p_term term,
        decode_encode_k1p_type type]
  | .equalType context left right => by
      simp only [encodeK1pJudgment, decodeK1pJudgment, contextCode]
      rw [decode_encode_k1p_context context, decode_encode_k1p_type left,
        decode_encode_k1p_type right]
  | .equalTerm context left right type => by
      simp only [encodeK1pJudgment, decodeK1pJudgment, contextCode]
      rw [decode_encode_k1p_context context, decode_encode_k1p_term left,
        decode_encode_k1p_term right, decode_encode_k1p_type type]

theorem encodeK1pJudgment_injective {signature : K1pBindingSignature} :
    Function.Injective (@encodeK1pJudgment signature) := by
  intro left right exact
  have decoded := congrArg (decodeK1pJudgment signature) exact
  rw [decode_encode_k1p_judgment left,
    decode_encode_k1p_judgment right] at decoded
  exact Option.some.inj decoded

def k1pJudgmentEquality {signature : K1pBindingSignature}
    (left right : K1pJudgment signature) : Decidable (left = right) :=
  match decEq (encodeK1pJudgment left) (encodeK1pJudgment right) with
  | isTrue exact => isTrue (encodeK1pJudgment_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeK1pJudgment exact))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pSyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1pSyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1pArgumentCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1pType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1pTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1pRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1pPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1pType
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1pTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1pRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1pPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1p_type
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1p_term
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1p_relation_arguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1p_polynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1pContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1pContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1pContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1p_context
#print axioms ConstitutiveSearch.TheoryReconstruction.K1pJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1pJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1pJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1pJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1p_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1pJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k1pJudgmentEquality
/- AXIOM_AUDIT_END -/
