import ConstitutiveCircularity.Theory.Reconstruction.Coinductive.Judgment

/-!
# Constructive codes for `K1Infinity` syntax and judgments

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
  inductive K1InfinitySyntaxCode : Type
  | typeEmpty
  | typeUnit
  | typePi : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | typeSigma : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | typeSum : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | typeIdentity : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode
  | typeRelation : Nat → K1InfinityArgumentCodeList →
      K1InfinitySyntaxCode
  | typeW : K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | typeNu : Nat → K1InfinitySyntaxCode
  | termVariable : Nat → K1InfinitySyntaxCode
  | termEmptyElim : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termUnit
  | termUnitElim : K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termAbstraction : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termApplication : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termPair : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termFirst : K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termSecond : K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termLeft : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termRight : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termSumElim : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termRefl : K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termIdentityElim : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termWSup : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termPolynomialMap : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termWRec : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termOut : Nat → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | termCoiter : Nat → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | polynomialConstant : K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | polynomialRecursive
  | polynomialSum : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  | polynomialProduct : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode
  deriving DecidableEq

  inductive K1InfinityArgumentCodeList : Type
    | nil
    | cons : K1InfinitySyntaxCode → K1InfinitySyntaxCode → K1InfinityArgumentCodeList →
        K1InfinityArgumentCodeList
    deriving DecidableEq
end

mutual
  def encodeK1InfinityType {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat} :
      K1InfinityRawType signature scope → K1InfinitySyntaxCode
    | .empty => .typeEmpty
    | .unit => .typeUnit
    | .pi domain codomain =>
        .typePi (encodeK1InfinityType domain) (encodeK1InfinityType codomain)
    | .sigma domain codomain =>
        .typeSigma (encodeK1InfinityType domain) (encodeK1InfinityType codomain)
    | .sum left right => .typeSum (encodeK1InfinityType left) (encodeK1InfinityType right)
    | .identity type left right =>
        .typeIdentity (encodeK1InfinityType type) (encodeK1InfinityTerm left)
          (encodeK1InfinityTerm right)
    | .relation symbol arguments =>
        .typeRelation symbol.val (encodeK1InfinityRelationArguments arguments)
    | .w code => .typeW (encodeK1InfinityPolynomial code)
    | .nu symbol => .typeNu symbol.val

  def encodeK1InfinityTerm {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat} :
      K1InfinityRawTerm signature scope → K1InfinitySyntaxCode
    | .variable index => .termVariable index.val
    | .emptyElim result absurd =>
        .termEmptyElim (encodeK1InfinityType result) (encodeK1InfinityTerm absurd)
    | .unitIntro => .termUnit
    | .unitElim result case scrutinee =>
        .termUnitElim (encodeK1InfinityType result)
          (encodeK1InfinityTerm case) (encodeK1InfinityTerm scrutinee)
    | .abstraction domain body =>
        .termAbstraction (encodeK1InfinityType domain) (encodeK1InfinityTerm body)
    | .application function argument =>
        .termApplication (encodeK1InfinityTerm function) (encodeK1InfinityTerm argument)
    | .pair first second =>
        .termPair (encodeK1InfinityTerm first) (encodeK1InfinityTerm second)
    | .first pair => .termFirst (encodeK1InfinityTerm pair)
    | .second pair => .termSecond (encodeK1InfinityTerm pair)
    | .left right value =>
        .termLeft (encodeK1InfinityType right) (encodeK1InfinityTerm value)
    | .right left value =>
        .termRight (encodeK1InfinityType left) (encodeK1InfinityTerm value)
    | .sumElim result scrutinee leftCase rightCase =>
        .termSumElim (encodeK1InfinityType result) (encodeK1InfinityTerm scrutinee)
          (encodeK1InfinityTerm leftCase) (encodeK1InfinityTerm rightCase)
    | .refl value => .termRefl (encodeK1InfinityTerm value)
    | .identityElim motive reflexiveCase left right proof =>
        .termIdentityElim (encodeK1InfinityType motive)
          (encodeK1InfinityTerm reflexiveCase) (encodeK1InfinityTerm left)
          (encodeK1InfinityTerm right) (encodeK1InfinityTerm proof)
    | .wSup code layer =>
        .termWSup (encodeK1InfinityPolynomial code) (encodeK1InfinityTerm layer)
    | .polynomialMap code source target function layer =>
        .termPolynomialMap (encodeK1InfinityPolynomial code) (encodeK1InfinityType source)
          (encodeK1InfinityType target) (encodeK1InfinityTerm function) (encodeK1InfinityTerm layer)
    | .wRec code result step tree =>
        .termWRec (encodeK1InfinityPolynomial code) (encodeK1InfinityType result)
          (encodeK1InfinityTerm step) (encodeK1InfinityTerm tree)
    | .out symbol value =>
        .termOut symbol.val (encodeK1InfinityTerm value)
    | .coiter symbol carrier step seed =>
        .termCoiter symbol.val (encodeK1InfinityType carrier)
          (encodeK1InfinityTerm step) (encodeK1InfinityTerm seed)

  def encodeK1InfinityRelationArguments
      {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope arity : Nat} :
      K1InfinityRelationArguments signature scope arity → K1InfinityArgumentCodeList
    | .nil => .nil
    | .cons domain term tail =>
        .cons (encodeK1InfinityType domain) (encodeK1InfinityTerm term)
          (encodeK1InfinityRelationArguments tail)

  def encodeK1InfinityPolynomial
      {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat} :
      K1InfinityPolynomialCode signature scope → K1InfinitySyntaxCode
    | .constant type => .polynomialConstant (encodeK1InfinityType type)
    | .recursive => .polynomialRecursive
    | .sum left right =>
        .polynomialSum (encodeK1InfinityPolynomial left) (encodeK1InfinityPolynomial right)
    | .product domain body =>
        .polynomialProduct (encodeK1InfinityType domain) (encodeK1InfinityPolynomial body)
end

def k1InfinityFinOfNat? (bound value : Nat) : Option (Fin bound) :=
  if inside : value < bound then some ⟨value, inside⟩ else none

theorem k1InfinityFinOfNat?_exact {bound : Nat} (value : Fin bound) :
    k1InfinityFinOfNat? bound value.val = some value := by
  unfold k1InfinityFinOfNat?
  rw [dif_pos value.isLt]

mutual
  def decodeK1InfinityType {base : ReconstructibleTheory} (signature : K1InfinitySignature base) (scope : Nat)
      (code : K1InfinitySyntaxCode) : Option (K1InfinityRawType signature scope) :=
    match code with
    | .typeEmpty => some .empty
    | .typeUnit => some .unit
    | .typePi domainCode codomainCode =>
        match decodeK1InfinityType signature scope domainCode with
        | some domain =>
            match decodeK1InfinityType signature (scope + 1) codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .typeSigma domainCode codomainCode =>
        match decodeK1InfinityType signature scope domainCode with
        | some domain =>
            match decodeK1InfinityType signature (scope + 1) codomainCode with
            | some codomain => some (.sigma domain codomain)
            | none => none
        | none => none
    | .typeSum leftCode rightCode =>
        match decodeK1InfinityType signature scope leftCode with
        | some left =>
            match decodeK1InfinityType signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .typeIdentity typeCode leftCode rightCode =>
        match decodeK1InfinityType signature scope typeCode with
        | some type =>
            match decodeK1InfinityTerm signature scope leftCode with
            | some left =>
                match decodeK1InfinityTerm signature scope rightCode with
                | some right => some (.identity type left right)
                | none => none
            | none => none
        | none => none
    | .typeRelation symbolCode argumentCodes =>
        match k1InfinityFinOfNat? base.signature.relationCount symbolCode with
        | some symbol =>
            match decodeK1InfinityRelationArguments signature scope
                (base.signature.relationArity symbol) argumentCodes with
            | some arguments => some (.relation symbol arguments)
            | none => none
        | none => none
    | .typeW polynomialCode =>
        match decodeK1InfinityPolynomial signature scope polynomialCode with
        | some code => some (.w code)
        | none => none
    | .typeNu symbolCode =>
        match k1InfinityFinOfNat? signature.coalgebraCount symbolCode with
        | some symbol => some (.nu symbol)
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
    | .termOut _ _
    | .termCoiter _ _ _ _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _ => none

  def decodeK1InfinityTerm {base : ReconstructibleTheory} (signature : K1InfinitySignature base) (scope : Nat)
      (code : K1InfinitySyntaxCode) : Option (K1InfinityRawTerm signature scope) :=
    match code with
    | .termVariable indexCode =>
        match k1InfinityFinOfNat? scope indexCode with
        | some index => some (.variable index)
        | none => none
    | .termEmptyElim resultCode absurdCode =>
        match decodeK1InfinityType signature scope resultCode with
        | some result =>
            match decodeK1InfinityTerm signature scope absurdCode with
            | some absurd => some (.emptyElim result absurd)
            | none => none
        | none => none
    | .termUnit => some .unitIntro
    | .termUnitElim resultCode caseCode scrutineeCode =>
        match decodeK1InfinityType signature scope resultCode with
        | some result =>
            match decodeK1InfinityTerm signature scope caseCode with
            | some case =>
                match decodeK1InfinityTerm signature scope scrutineeCode with
                | some scrutinee => some (.unitElim result case scrutinee)
                | none => none
            | none => none
        | none => none
    | .termAbstraction domainCode bodyCode =>
        match decodeK1InfinityType signature scope domainCode with
        | some domain =>
            match decodeK1InfinityTerm signature (scope + 1) bodyCode with
            | some body => some (.abstraction domain body)
            | none => none
        | none => none
    | .termApplication functionCode argumentCode =>
        match decodeK1InfinityTerm signature scope functionCode with
        | some function =>
            match decodeK1InfinityTerm signature scope argumentCode with
            | some argument => some (.application function argument)
            | none => none
        | none => none
    | .termPair firstCode secondCode =>
        match decodeK1InfinityTerm signature scope firstCode with
        | some first =>
            match decodeK1InfinityTerm signature scope secondCode with
            | some second => some (.pair first second)
            | none => none
        | none => none
    | .termFirst pairCode =>
        match decodeK1InfinityTerm signature scope pairCode with
        | some pair => some (.first pair)
        | none => none
    | .termSecond pairCode =>
        match decodeK1InfinityTerm signature scope pairCode with
        | some pair => some (.second pair)
        | none => none
    | .termLeft rightCode valueCode =>
        match decodeK1InfinityType signature scope rightCode with
        | some right =>
            match decodeK1InfinityTerm signature scope valueCode with
            | some value => some (.left right value)
            | none => none
        | none => none
    | .termRight leftCode valueCode =>
        match decodeK1InfinityType signature scope leftCode with
        | some left =>
            match decodeK1InfinityTerm signature scope valueCode with
            | some value => some (.right left value)
            | none => none
        | none => none
    | .termSumElim resultCode scrutineeCode leftCode rightCode =>
        match decodeK1InfinityType signature scope resultCode with
        | some result =>
            match decodeK1InfinityTerm signature scope scrutineeCode with
            | some scrutinee =>
                match decodeK1InfinityTerm signature (scope + 1) leftCode with
                | some leftCase =>
                    match decodeK1InfinityTerm signature (scope + 1) rightCode with
                    | some rightCase =>
                        some (.sumElim result scrutinee leftCase rightCase)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termRefl valueCode =>
        match decodeK1InfinityTerm signature scope valueCode with
        | some value => some (.refl value)
        | none => none
    | .termIdentityElim motiveCode reflexiveCode leftCode rightCode proofCode =>
        match decodeK1InfinityType signature (scope + 2) motiveCode with
        | some motive =>
            match decodeK1InfinityTerm signature scope reflexiveCode with
            | some reflexiveCase =>
                match decodeK1InfinityTerm signature scope leftCode with
                | some left =>
                    match decodeK1InfinityTerm signature scope rightCode with
                    | some right =>
                        match decodeK1InfinityTerm signature scope proofCode with
                        | some proof =>
                            some (.identityElim motive reflexiveCase
                              left right proof)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWSup code layerCode =>
        match decodeK1InfinityPolynomial signature scope code with
        | some polynomial =>
            match decodeK1InfinityTerm signature scope layerCode with
            | some layer => some (.wSup polynomial layer)
            | none => none
        | none => none
    | .termPolynomialMap code sourceCode targetCode functionCode layerCode =>
        match decodeK1InfinityPolynomial signature scope code with
        | some polynomial =>
            match decodeK1InfinityType signature scope sourceCode with
            | some source =>
                match decodeK1InfinityType signature scope targetCode with
                | some target =>
                    match decodeK1InfinityTerm signature scope functionCode with
                    | some function =>
                        match decodeK1InfinityTerm signature scope layerCode with
                        | some layer =>
                            some (.polynomialMap polynomial source target
                              function layer)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWRec code resultCode stepCode treeCode =>
        match decodeK1InfinityPolynomial signature scope code with
        | some polynomial =>
            match decodeK1InfinityType signature scope resultCode with
            | some result =>
                match decodeK1InfinityTerm signature scope stepCode with
                | some step =>
                    match decodeK1InfinityTerm signature scope treeCode with
                    | some tree => some (.wRec polynomial result step tree)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termOut symbolCode valueCode =>
        match k1InfinityFinOfNat? signature.coalgebraCount symbolCode with
        | some symbol =>
            match decodeK1InfinityTerm signature scope valueCode with
            | some value => some (.out symbol value)
            | none => none
        | none => none
    | .termCoiter symbolCode carrierCode stepCode seedCode =>
        match k1InfinityFinOfNat? signature.coalgebraCount symbolCode with
        | some symbol =>
            match decodeK1InfinityType signature scope carrierCode with
            | some carrier =>
                match decodeK1InfinityTerm signature scope stepCode with
                | some step =>
                    match decodeK1InfinityTerm signature scope seedCode with
                    | some seed => some (.coiter symbol carrier step seed)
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
    | .typeNu _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _ => none

  def decodeK1InfinityRelationArguments
      {base : ReconstructibleTheory} (signature : K1InfinitySignature base) (scope arity : Nat)
      (codes : K1InfinityArgumentCodeList) :
      Option (K1InfinityRelationArguments signature scope arity) :=
    match arity, codes with
    | 0, .nil => some .nil
    | arity + 1, .cons domainCode termCode tailCodes =>
        match decodeK1InfinityType signature scope domainCode with
        | some domain =>
            match decodeK1InfinityTerm signature scope termCode with
            | some term =>
                match decodeK1InfinityRelationArguments signature scope arity
                    tailCodes with
                | some tail => some (.cons domain term tail)
                | none => none
            | none => none
        | none => none
    | 0, .cons _ _ _ => none
    | _ + 1, .nil => none

  def decodeK1InfinityPolynomial {base : ReconstructibleTheory} (signature : K1InfinitySignature base) (scope : Nat)
      (code : K1InfinitySyntaxCode) : Option (K1InfinityPolynomialCode signature scope) :=
    match code with
    | .polynomialConstant typeCode =>
        match decodeK1InfinityType signature scope typeCode with
        | some type => some (.constant type)
        | none => none
    | .polynomialRecursive => some .recursive
    | .polynomialSum leftCode rightCode =>
        match decodeK1InfinityPolynomial signature scope leftCode with
        | some left =>
            match decodeK1InfinityPolynomial signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .polynomialProduct domainCode bodyCode =>
        match decodeK1InfinityType signature scope domainCode with
        | some domain =>
            match decodeK1InfinityPolynomial signature (scope + 1) bodyCode with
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
    | .typeNu _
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
    | .termOut _ _
    | .termCoiter _ _ _ _ => none
end

set_option linter.defProp false in
mutual
  def decode_encode_k1Infinity_type
      {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat}
      (type : K1InfinityRawType signature scope) :
      decodeK1InfinityType signature scope (encodeK1InfinityType type) = some type :=
    match type with
    | .empty => rfl
    | .unit => rfl
    | .pi domain codomain => by
        simp only [encodeK1InfinityType, decodeK1InfinityType]
        rw [decode_encode_k1Infinity_type domain, decode_encode_k1Infinity_type codomain]
    | .sigma domain codomain => by
        simp only [encodeK1InfinityType, decodeK1InfinityType]
        rw [decode_encode_k1Infinity_type domain, decode_encode_k1Infinity_type codomain]
    | .sum left right => by
        simp only [encodeK1InfinityType, decodeK1InfinityType]
        rw [decode_encode_k1Infinity_type left, decode_encode_k1Infinity_type right]
    | .identity type left right => by
        simp only [encodeK1InfinityType, decodeK1InfinityType]
        rw [decode_encode_k1Infinity_type type, decode_encode_k1Infinity_term left,
          decode_encode_k1Infinity_term right]
    | .relation symbol arguments => by
        simp only [encodeK1InfinityType, decodeK1InfinityType]
        rw [k1InfinityFinOfNat?_exact]
        simp only
        rw [decode_encode_k1Infinity_relation_arguments arguments]
    | .w code => by
        simp only [encodeK1InfinityType, decodeK1InfinityType]
        rw [decode_encode_k1Infinity_polynomial code]
    | .nu symbol => by
        simp only [encodeK1InfinityType, decodeK1InfinityType]
        rw [k1InfinityFinOfNat?_exact]

  def decode_encode_k1Infinity_term
      {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat}
      (term : K1InfinityRawTerm signature scope) :
      decodeK1InfinityTerm signature scope (encodeK1InfinityTerm term) = some term :=
    match term with
    | .variable index => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [k1InfinityFinOfNat?_exact]
    | .emptyElim result absurd => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_type result, decode_encode_k1Infinity_term absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_type result,
          decode_encode_k1Infinity_term case,
          decode_encode_k1Infinity_term scrutinee]
    | .abstraction domain body => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_type domain, decode_encode_k1Infinity_term body]
    | .application function argument => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_term function,
          decode_encode_k1Infinity_term argument]
    | .pair first second => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_term first, decode_encode_k1Infinity_term second]
    | .first pair => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_term pair]
    | .second pair => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_term pair]
    | .left right value => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_type right, decode_encode_k1Infinity_term value]
    | .right left value => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_type left, decode_encode_k1Infinity_term value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_type result, decode_encode_k1Infinity_term scrutinee,
          decode_encode_k1Infinity_term leftCase,
          decode_encode_k1Infinity_term rightCase]
    | .refl value => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_term value]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_type motive,
          decode_encode_k1Infinity_term reflexiveCase,
          decode_encode_k1Infinity_term left, decode_encode_k1Infinity_term right,
          decode_encode_k1Infinity_term proof]
    | .wSup code layer => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_polynomial code,
          decode_encode_k1Infinity_term layer]
    | .polynomialMap code source target function layer => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_polynomial code,
          decode_encode_k1Infinity_type source, decode_encode_k1Infinity_type target,
          decode_encode_k1Infinity_term function, decode_encode_k1Infinity_term layer]
    | .wRec code result step tree => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [decode_encode_k1Infinity_polynomial code,
          decode_encode_k1Infinity_type result, decode_encode_k1Infinity_term step,
          decode_encode_k1Infinity_term tree]
    | .out symbol value => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [k1InfinityFinOfNat?_exact]
        simp only
        rw [decode_encode_k1Infinity_term value]
    | .coiter symbol carrier step seed => by
        simp only [encodeK1InfinityTerm, decodeK1InfinityTerm]
        rw [k1InfinityFinOfNat?_exact]
        simp only
        rw [decode_encode_k1Infinity_type carrier,
          decode_encode_k1Infinity_term step,
          decode_encode_k1Infinity_term seed]

  def decode_encode_k1Infinity_relation_arguments
      {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope arity : Nat}
      (arguments : K1InfinityRelationArguments signature scope arity) :
      decodeK1InfinityRelationArguments signature scope arity
          (encodeK1InfinityRelationArguments arguments) = some arguments :=
    match arguments with
    | .nil => rfl
    | .cons domain term tail => by
        simp only [encodeK1InfinityRelationArguments, decodeK1InfinityRelationArguments]
        rw [decode_encode_k1Infinity_type domain, decode_encode_k1Infinity_term term,
          decode_encode_k1Infinity_relation_arguments tail]

  def decode_encode_k1Infinity_polynomial
      {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat}
      (code : K1InfinityPolynomialCode signature scope) :
      decodeK1InfinityPolynomial signature scope (encodeK1InfinityPolynomial code) =
        some code :=
    match code with
    | .constant type => by
        simp only [encodeK1InfinityPolynomial, decodeK1InfinityPolynomial]
        rw [decode_encode_k1Infinity_type type]
    | .recursive => rfl
    | .sum left right => by
        simp only [encodeK1InfinityPolynomial, decodeK1InfinityPolynomial]
        rw [decode_encode_k1Infinity_polynomial left,
          decode_encode_k1Infinity_polynomial right]
    | .product domain body => by
        simp only [encodeK1InfinityPolynomial, decodeK1InfinityPolynomial]
        rw [decode_encode_k1Infinity_type domain,
          decode_encode_k1Infinity_polynomial body]
end

structure K1InfinityContextCode : Type where
  scope : Nat
  entries : List K1InfinitySyntaxCode
  deriving DecidableEq

def encodeK1InfinityContext {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat} :
    K1InfinityContext signature scope → List K1InfinitySyntaxCode
  | .empty => []
  | .extend initial type => encodeK1InfinityType type :: encodeK1InfinityContext initial

def decodeK1InfinityContext {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    (scope : Nat) → List K1InfinitySyntaxCode → Option (K1InfinityContext signature scope)
  | 0, [] => some .empty
  | scope + 1, typeCode :: initialCodes =>
      match decodeK1InfinityType signature scope typeCode with
      | some type =>
          match decodeK1InfinityContext signature scope initialCodes with
          | some initial => some (.extend initial type)
          | none => none
      | none => none
  | 0, _ :: _ => none
  | _ + 1, [] => none

set_option linter.defProp false in
def decode_encode_k1Infinity_context
    {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope) :
    decodeK1InfinityContext signature scope (encodeK1InfinityContext context) =
      some context :=
  match context with
  | .empty => rfl
  | .extend initial type => by
      simp only [encodeK1InfinityContext, decodeK1InfinityContext]
      rw [decode_encode_k1Infinity_type type]
      rw [decode_encode_k1Infinity_context initial]

inductive K1InfinityJudgmentCode : Type
  | wellFormedContext : K1InfinityContextCode → K1InfinityJudgmentCode
  | wellFormedType : K1InfinityContextCode → K1InfinitySyntaxCode → K1InfinityJudgmentCode
  | wellFormedPolynomial : K1InfinityContextCode → K1InfinitySyntaxCode → K1InfinityJudgmentCode
  | hasType : K1InfinityContextCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinityJudgmentCode
  | equalType : K1InfinityContextCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinityJudgmentCode
  | equalTerm : K1InfinityContextCode → K1InfinitySyntaxCode → K1InfinitySyntaxCode →
      K1InfinitySyntaxCode → K1InfinityJudgmentCode
  deriving DecidableEq

private def contextCode {base : ReconstructibleTheory} {signature : K1InfinitySignature base} {scope : Nat}
    (context : K1InfinityContext signature scope) : K1InfinityContextCode :=
  ⟨scope, encodeK1InfinityContext context⟩

def encodeK1InfinityJudgment {base : ReconstructibleTheory} {signature : K1InfinitySignature base} :
    K1InfinityJudgment signature → K1InfinityJudgmentCode
  | .wellFormedContext context => .wellFormedContext (contextCode context)
  | .wellFormedType context type =>
      .wellFormedType (contextCode context) (encodeK1InfinityType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (contextCode context) (encodeK1InfinityPolynomial code)
  | .hasType context term type =>
      .hasType (contextCode context) (encodeK1InfinityTerm term) (encodeK1InfinityType type)
  | .equalType context left right =>
      .equalType (contextCode context) (encodeK1InfinityType left)
        (encodeK1InfinityType right)
  | .equalTerm context left right type =>
      .equalTerm (contextCode context) (encodeK1InfinityTerm left)
        (encodeK1InfinityTerm right) (encodeK1InfinityType type)

def decodeK1InfinityJudgment {base : ReconstructibleTheory} (signature : K1InfinitySignature base) :
    K1InfinityJudgmentCode → Option (K1InfinityJudgment signature)
  | .wellFormedContext ⟨scope, entries⟩ =>
      match decodeK1InfinityContext signature scope entries with
      | some context => some (.wellFormedContext context)
      | none => none
  | .wellFormedType ⟨scope, entries⟩ typeCode =>
      match decodeK1InfinityContext signature scope entries with
      | some context =>
          match decodeK1InfinityType signature scope typeCode with
          | some type => some (.wellFormedType context type)
          | none => none
      | none => none
  | .wellFormedPolynomial ⟨scope, entries⟩ polynomialCode =>
      match decodeK1InfinityContext signature scope entries with
      | some context =>
          match decodeK1InfinityPolynomial signature scope polynomialCode with
          | some code => some (.wellFormedPolynomial context code)
          | none => none
      | none => none
  | .hasType ⟨scope, entries⟩ termCode typeCode =>
      match decodeK1InfinityContext signature scope entries with
      | some context =>
          match decodeK1InfinityTerm signature scope termCode with
          | some term =>
              match decodeK1InfinityType signature scope typeCode with
              | some type => some (.hasType context term type)
              | none => none
          | none => none
      | none => none
  | .equalType ⟨scope, entries⟩ leftCode rightCode =>
      match decodeK1InfinityContext signature scope entries with
      | some context =>
          match decodeK1InfinityType signature scope leftCode with
          | some left =>
              match decodeK1InfinityType signature scope rightCode with
              | some right => some (.equalType context left right)
              | none => none
          | none => none
      | none => none
  | .equalTerm ⟨scope, entries⟩ leftCode rightCode typeCode =>
      match decodeK1InfinityContext signature scope entries with
      | some context =>
          match decodeK1InfinityTerm signature scope leftCode with
          | some left =>
              match decodeK1InfinityTerm signature scope rightCode with
              | some right =>
                  match decodeK1InfinityType signature scope typeCode with
                  | some type => some (.equalTerm context left right type)
                  | none => none
              | none => none
          | none => none
      | none => none

set_option linter.defProp false in
def decode_encode_k1Infinity_judgment {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    (judgment : K1InfinityJudgment signature) :
    decodeK1InfinityJudgment signature (encodeK1InfinityJudgment judgment) =
      some judgment :=
  match judgment with
  | .wellFormedContext context => by
      simp only [encodeK1InfinityJudgment, decodeK1InfinityJudgment, contextCode]
      rw [decode_encode_k1Infinity_context context]
  | .wellFormedType context type => by
      simp only [encodeK1InfinityJudgment, decodeK1InfinityJudgment, contextCode]
      rw [decode_encode_k1Infinity_context context, decode_encode_k1Infinity_type type]
  | .wellFormedPolynomial context code => by
      simp only [encodeK1InfinityJudgment, decodeK1InfinityJudgment, contextCode]
      rw [decode_encode_k1Infinity_context context,
        decode_encode_k1Infinity_polynomial code]
  | .hasType context term type => by
      simp only [encodeK1InfinityJudgment, decodeK1InfinityJudgment, contextCode]
      rw [decode_encode_k1Infinity_context context, decode_encode_k1Infinity_term term,
        decode_encode_k1Infinity_type type]
  | .equalType context left right => by
      simp only [encodeK1InfinityJudgment, decodeK1InfinityJudgment, contextCode]
      rw [decode_encode_k1Infinity_context context, decode_encode_k1Infinity_type left,
        decode_encode_k1Infinity_type right]
  | .equalTerm context left right type => by
      simp only [encodeK1InfinityJudgment, decodeK1InfinityJudgment, contextCode]
      rw [decode_encode_k1Infinity_context context, decode_encode_k1Infinity_term left,
        decode_encode_k1Infinity_term right, decode_encode_k1Infinity_type type]

theorem encodeK1InfinityJudgment_injective {base : ReconstructibleTheory} {signature : K1InfinitySignature base} :
    Function.Injective (encodeK1InfinityJudgment (signature := signature)) := by
  intro left right exact
  have decoded := congrArg (decodeK1InfinityJudgment signature) exact
  rw [decode_encode_k1Infinity_judgment left,
    decode_encode_k1Infinity_judgment right] at decoded
  exact Option.some.inj decoded

def k1InfinityJudgmentEquality {base : ReconstructibleTheory} {signature : K1InfinitySignature base}
    (left right : K1InfinityJudgment signature) : Decidable (left = right) :=
  match decEq (encodeK1InfinityJudgment left) (encodeK1InfinityJudgment right) with
  | isTrue exact => isTrue (encodeK1InfinityJudgment_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeK1InfinityJudgment exact))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinitySyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1InfinitySyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1InfinityArgumentCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1InfinityType
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1InfinityTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1InfinityRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1InfinityPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1Infinity_type
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1Infinity_term
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1Infinity_relation_arguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1Infinity_polynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1InfinityContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1InfinityContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1Infinity_context
#print axioms ConstitutiveSearch.TheoryReconstruction.K1InfinityJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1InfinityJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1InfinityJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1InfinityJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1Infinity_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1InfinityJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k1InfinityJudgmentEquality
/- AXIOM_AUDIT_END -/
