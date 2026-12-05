import ConstitutiveCircularity.Theory.Reconstruction.Universe.RuleCode

/-!
# Constructive codes for `K1u` syntax and judgments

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
  inductive K1uSyntaxCode : Type
  | typeEmpty
  | typeUnit
  | typePi : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | typeSigma : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | typeSum : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | typeIdentity : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode
  | typeRelation : Nat → K1uArgumentCodeList →
      K1uSyntaxCode
  | typeW : K1uSyntaxCode → K1uSyntaxCode
  | typeUniverse : TowerLevel → K1uSyntaxCode
  | typeEl : TowerLevel → K1uSyntaxCode → K1uSyntaxCode
  | termVariable : Nat → K1uSyntaxCode
  | termEmptyElim : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termUnit
  | termUnitElim : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode
  | termAbstraction : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termApplication : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termPair : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termFirst : K1uSyntaxCode → K1uSyntaxCode
  | termSecond : K1uSyntaxCode → K1uSyntaxCode
  | termLeft : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termRight : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termSumElim : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode → K1uSyntaxCode
  | termRefl : K1uSyntaxCode → K1uSyntaxCode
  | termIdentityElim : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termWSup : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termPolynomialMap : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | termWRec : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode → K1uSyntaxCode
  | termQuote : TowerLevel → K1uSyntaxCode → K1uSyntaxCode
  | polynomialConstant : K1uSyntaxCode → K1uSyntaxCode
  | polynomialRecursive
  | polynomialSum : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | polynomialProduct : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | codeEmpty
  | codeUnit
  | codeSum : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | codePi : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | codeSigma : K1uSyntaxCode → K1uSyntaxCode → K1uSyntaxCode
  | codeIdentity : K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode → K1uSyntaxCode
  | codeLift : K1uSyntaxCode → K1uSyntaxCode
  | codeLowerUniverse
  deriving DecidableEq

  inductive K1uArgumentCodeList : Type
    | nil
    | cons : K1uSyntaxCode → K1uSyntaxCode → K1uArgumentCodeList →
        K1uArgumentCodeList
    deriving DecidableEq
end

mutual
  def encodeK1uType {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat} :
      K1uRawType signature scope → K1uSyntaxCode
    | .empty => .typeEmpty
    | .unit => .typeUnit
    | .pi domain codomain =>
        .typePi (encodeK1uType domain) (encodeK1uType codomain)
    | .sigma domain codomain =>
        .typeSigma (encodeK1uType domain) (encodeK1uType codomain)
    | .sum left right => .typeSum (encodeK1uType left) (encodeK1uType right)
    | .identity type left right =>
        .typeIdentity (encodeK1uType type) (encodeK1uTerm left)
          (encodeK1uTerm right)
    | .relation symbol arguments =>
        .typeRelation symbol.val (encodeK1uRelationArguments arguments)
    | .w code => .typeW (encodeK1uPolynomial code)
    | .universe level => .typeUniverse level
    | .el (level := level) code =>
        .typeEl level (encodeK1uCanonicalCode code)

  def encodeK1uTerm {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat} :
      K1uRawTerm signature scope → K1uSyntaxCode
    | .variable index => .termVariable index.val
    | .emptyElim result absurd =>
        .termEmptyElim (encodeK1uType result) (encodeK1uTerm absurd)
    | .unitIntro => .termUnit
    | .unitElim result case scrutinee =>
        .termUnitElim (encodeK1uType result) (encodeK1uTerm case)
          (encodeK1uTerm scrutinee)
    | .abstraction domain body =>
        .termAbstraction (encodeK1uType domain) (encodeK1uTerm body)
    | .application function argument =>
        .termApplication (encodeK1uTerm function) (encodeK1uTerm argument)
    | .pair first second =>
        .termPair (encodeK1uTerm first) (encodeK1uTerm second)
    | .first pair => .termFirst (encodeK1uTerm pair)
    | .second pair => .termSecond (encodeK1uTerm pair)
    | .left right value =>
        .termLeft (encodeK1uType right) (encodeK1uTerm value)
    | .right left value =>
        .termRight (encodeK1uType left) (encodeK1uTerm value)
    | .sumElim result scrutinee leftCase rightCase =>
        .termSumElim (encodeK1uType result) (encodeK1uTerm scrutinee)
          (encodeK1uTerm leftCase) (encodeK1uTerm rightCase)
    | .refl value => .termRefl (encodeK1uTerm value)
    | .identityElim motive reflexiveCase left right proof =>
        .termIdentityElim (encodeK1uType motive)
          (encodeK1uTerm reflexiveCase) (encodeK1uTerm left)
          (encodeK1uTerm right) (encodeK1uTerm proof)
    | .wSup code layer =>
        .termWSup (encodeK1uPolynomial code) (encodeK1uTerm layer)
    | .polynomialMap code source target function layer =>
        .termPolynomialMap (encodeK1uPolynomial code) (encodeK1uType source)
          (encodeK1uType target) (encodeK1uTerm function) (encodeK1uTerm layer)
    | .wRec code result step tree =>
        .termWRec (encodeK1uPolynomial code) (encodeK1uType result)
          (encodeK1uTerm step) (encodeK1uTerm tree)
    | .quote (level := level) code =>
        .termQuote level (encodeK1uCanonicalCode code)

  def encodeK1uRelationArguments
      {base : ReconstructibleTheory} {signature : K1uSignature base} {scope arity : Nat} :
      K1uRelationArguments signature scope arity → K1uArgumentCodeList
    | .nil => .nil
    | .cons domain term tail =>
        .cons (encodeK1uType domain) (encodeK1uTerm term)
          (encodeK1uRelationArguments tail)

  def encodeK1uPolynomial
      {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat} :
      K1uPolynomialCode signature scope → K1uSyntaxCode
    | .constant type => .polynomialConstant (encodeK1uType type)
    | .recursive => .polynomialRecursive
    | .sum left right =>
        .polynomialSum (encodeK1uPolynomial left) (encodeK1uPolynomial right)
    | .product domain body =>
        .polynomialProduct (encodeK1uType domain) (encodeK1uPolynomial body)

  def encodeK1uCanonicalCode
      {base : ReconstructibleTheory} {signature : K1uSignature base}
      {scope : Nat} {level : TowerLevel} :
      K1uCanonicalCode signature scope level → K1uSyntaxCode
    | .empty => .codeEmpty
    | .unit => .codeUnit
    | .sum left right =>
        .codeSum (encodeK1uCanonicalCode left)
          (encodeK1uCanonicalCode right)
    | .pi domain codomain =>
        .codePi (encodeK1uCanonicalCode domain)
          (encodeK1uCanonicalCode codomain)
    | .sigma domain codomain =>
        .codeSigma (encodeK1uCanonicalCode domain)
          (encodeK1uCanonicalCode codomain)
    | .identity domain left right =>
        .codeIdentity (encodeK1uCanonicalCode domain)
          (encodeK1uTerm left) (encodeK1uTerm right)
    | .lift _ code => .codeLift (encodeK1uCanonicalCode code)
    | .lowerUniverse _ => .codeLowerUniverse
end

def k1uFinOfNat? (bound value : Nat) : Option (Fin bound) :=
  if inside : value < bound then some ⟨value, inside⟩ else none

theorem k1uFinOfNat?_exact {bound : Nat} (value : Fin bound) :
    k1uFinOfNat? bound value.val = some value := by
  unfold k1uFinOfNat?
  rw [dif_pos value.isLt]

mutual
  def decodeK1uType {base : ReconstructibleTheory}
      (signature : K1uSignature base) (scope : Nat)
      (code : K1uSyntaxCode) : Option (K1uRawType signature scope) :=
    match code with
    | .typeEmpty => some .empty
    | .typeUnit => some .unit
    | .typePi domainCode codomainCode =>
        match decodeK1uType signature scope domainCode with
        | some domain =>
            match decodeK1uType signature (scope + 1) codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .typeSigma domainCode codomainCode =>
        match decodeK1uType signature scope domainCode with
        | some domain =>
            match decodeK1uType signature (scope + 1) codomainCode with
            | some codomain => some (.sigma domain codomain)
            | none => none
        | none => none
    | .typeSum leftCode rightCode =>
        match decodeK1uType signature scope leftCode with
        | some left =>
            match decodeK1uType signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .typeIdentity typeCode leftCode rightCode =>
        match decodeK1uType signature scope typeCode with
        | some type =>
            match decodeK1uTerm signature scope leftCode with
            | some left =>
                match decodeK1uTerm signature scope rightCode with
                | some right => some (.identity type left right)
                | none => none
            | none => none
        | none => none
    | .typeRelation symbolCode argumentCodes =>
        match k1uFinOfNat? base.signature.relationCount symbolCode with
        | some symbol =>
            match decodeK1uRelationArguments signature scope
                (base.signature.relationArity symbol) argumentCodes with
            | some arguments => some (.relation symbol arguments)
            | none => none
        | none => none
    | .typeW polynomialCode =>
        match decodeK1uPolynomial signature scope polynomialCode with
        | some code => some (.w code)
        | none => none
    | .typeUniverse level => some (.universe level)
    | .typeEl level code =>
        match decodeK1uCanonicalCode signature scope level code with
        | some decoded => some (.el decoded)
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
    | .termQuote _ _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _
    | .codeEmpty | .codeUnit | .codeSum _ _
    | .codePi _ _ | .codeSigma _ _ | .codeIdentity _ _ _
    | .codeLift _ | .codeLowerUniverse => none

  def decodeK1uTerm {base : ReconstructibleTheory}
      (signature : K1uSignature base) (scope : Nat)
      (code : K1uSyntaxCode) : Option (K1uRawTerm signature scope) :=
    match code with
    | .termVariable indexCode =>
        match k1uFinOfNat? scope indexCode with
        | some index => some (.variable index)
        | none => none
    | .termEmptyElim resultCode absurdCode =>
        match decodeK1uType signature scope resultCode with
        | some result =>
            match decodeK1uTerm signature scope absurdCode with
            | some absurd => some (.emptyElim result absurd)
            | none => none
        | none => none
    | .termUnit => some .unitIntro
    | .termUnitElim resultCode caseCode scrutineeCode =>
        match decodeK1uType signature scope resultCode with
        | some result =>
            match decodeK1uTerm signature scope caseCode with
            | some case =>
                match decodeK1uTerm signature scope scrutineeCode with
                | some scrutinee => some (.unitElim result case scrutinee)
                | none => none
            | none => none
        | none => none
    | .termAbstraction domainCode bodyCode =>
        match decodeK1uType signature scope domainCode with
        | some domain =>
            match decodeK1uTerm signature (scope + 1) bodyCode with
            | some body => some (.abstraction domain body)
            | none => none
        | none => none
    | .termApplication functionCode argumentCode =>
        match decodeK1uTerm signature scope functionCode with
        | some function =>
            match decodeK1uTerm signature scope argumentCode with
            | some argument => some (.application function argument)
            | none => none
        | none => none
    | .termPair firstCode secondCode =>
        match decodeK1uTerm signature scope firstCode with
        | some first =>
            match decodeK1uTerm signature scope secondCode with
            | some second => some (.pair first second)
            | none => none
        | none => none
    | .termFirst pairCode =>
        match decodeK1uTerm signature scope pairCode with
        | some pair => some (.first pair)
        | none => none
    | .termSecond pairCode =>
        match decodeK1uTerm signature scope pairCode with
        | some pair => some (.second pair)
        | none => none
    | .termLeft rightCode valueCode =>
        match decodeK1uType signature scope rightCode with
        | some right =>
            match decodeK1uTerm signature scope valueCode with
            | some value => some (.left right value)
            | none => none
        | none => none
    | .termRight leftCode valueCode =>
        match decodeK1uType signature scope leftCode with
        | some left =>
            match decodeK1uTerm signature scope valueCode with
            | some value => some (.right left value)
            | none => none
        | none => none
    | .termSumElim resultCode scrutineeCode leftCode rightCode =>
        match decodeK1uType signature scope resultCode with
        | some result =>
            match decodeK1uTerm signature scope scrutineeCode with
            | some scrutinee =>
                match decodeK1uTerm signature (scope + 1) leftCode with
                | some leftCase =>
                    match decodeK1uTerm signature (scope + 1) rightCode with
                    | some rightCase =>
                        some (.sumElim result scrutinee leftCase rightCase)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termRefl valueCode =>
        match decodeK1uTerm signature scope valueCode with
        | some value => some (.refl value)
        | none => none
    | .termIdentityElim motiveCode reflexiveCode leftCode rightCode proofCode =>
        match decodeK1uType signature (scope + 2) motiveCode with
        | some motive =>
            match decodeK1uTerm signature scope reflexiveCode with
            | some reflexiveCase =>
                match decodeK1uTerm signature scope leftCode with
                | some left =>
                    match decodeK1uTerm signature scope rightCode with
                    | some right =>
                        match decodeK1uTerm signature scope proofCode with
                        | some proof =>
                            some (.identityElim motive reflexiveCase
                              left right proof)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWSup code layerCode =>
        match decodeK1uPolynomial signature scope code with
        | some polynomial =>
            match decodeK1uTerm signature scope layerCode with
            | some layer => some (.wSup polynomial layer)
            | none => none
        | none => none
    | .termPolynomialMap code sourceCode targetCode functionCode layerCode =>
        match decodeK1uPolynomial signature scope code with
        | some polynomial =>
            match decodeK1uType signature scope sourceCode with
            | some source =>
                match decodeK1uType signature scope targetCode with
                | some target =>
                    match decodeK1uTerm signature scope functionCode with
                    | some function =>
                        match decodeK1uTerm signature scope layerCode with
                        | some layer =>
                            some (.polynomialMap polynomial source target
                              function layer)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWRec code resultCode stepCode treeCode =>
        match decodeK1uPolynomial signature scope code with
        | some polynomial =>
            match decodeK1uType signature scope resultCode with
            | some result =>
                match decodeK1uTerm signature scope stepCode with
                | some step =>
                    match decodeK1uTerm signature scope treeCode with
                    | some tree => some (.wRec polynomial result step tree)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termQuote level code =>
        match decodeK1uCanonicalCode signature scope level code with
        | some decoded => some (.quote decoded)
        | none => none
    | .typeEmpty
    | .typeUnit
    | .typePi _ _
    | .typeSigma _ _
    | .typeSum _ _
    | .typeIdentity _ _ _
    | .typeRelation _ _
    | .typeW _
    | .typeUniverse _ | .typeEl _ _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _
    | .codeEmpty | .codeUnit | .codeSum _ _
    | .codePi _ _ | .codeSigma _ _ | .codeIdentity _ _ _
    | .codeLift _ | .codeLowerUniverse => none

  def decodeK1uRelationArguments
      {base : ReconstructibleTheory}
      (signature : K1uSignature base) (scope arity : Nat)
      (codes : K1uArgumentCodeList) :
      Option (K1uRelationArguments signature scope arity) :=
    match arity, codes with
    | 0, .nil => some .nil
    | arity + 1, .cons domainCode termCode tailCodes =>
        match decodeK1uType signature scope domainCode with
        | some domain =>
            match decodeK1uTerm signature scope termCode with
            | some term =>
                match decodeK1uRelationArguments signature scope arity
                    tailCodes with
                | some tail => some (.cons domain term tail)
                | none => none
            | none => none
        | none => none
    | 0, .cons _ _ _ => none
    | _ + 1, .nil => none

  def decodeK1uPolynomial {base : ReconstructibleTheory}
      (signature : K1uSignature base) (scope : Nat)
      (code : K1uSyntaxCode) : Option (K1uPolynomialCode signature scope) :=
    match code with
    | .polynomialConstant typeCode =>
        match decodeK1uType signature scope typeCode with
        | some type => some (.constant type)
        | none => none
    | .polynomialRecursive => some .recursive
    | .polynomialSum leftCode rightCode =>
        match decodeK1uPolynomial signature scope leftCode with
        | some left =>
            match decodeK1uPolynomial signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .polynomialProduct domainCode bodyCode =>
        match decodeK1uType signature scope domainCode with
        | some domain =>
            match decodeK1uPolynomial signature (scope + 1) bodyCode with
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
    | .typeUniverse _ | .typeEl _ _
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
    | .termWRec _ _ _ _ | .termQuote _ _
    | .codeEmpty | .codeUnit | .codeSum _ _
    | .codePi _ _ | .codeSigma _ _ | .codeIdentity _ _ _
    | .codeLift _ | .codeLowerUniverse => none

  def decodeK1uCanonicalCode {base : ReconstructibleTheory}
      (signature : K1uSignature base) (scope : Nat) (level : TowerLevel)
      (code : K1uSyntaxCode) :
      Option (K1uCanonicalCode signature scope level) :=
    match code with
    | .codeEmpty => some .empty
    | .codeUnit => some .unit
    | .codeSum leftCode rightCode =>
        match decodeK1uCanonicalCode signature scope level leftCode with
        | some left =>
            match decodeK1uCanonicalCode signature scope level rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .codePi domainCode codomainCode =>
        match decodeK1uCanonicalCode signature scope level domainCode with
        | some domain =>
            match decodeK1uCanonicalCode signature (scope + 1) level codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .codeSigma domainCode codomainCode =>
        match decodeK1uCanonicalCode signature scope level domainCode with
        | some domain =>
            match decodeK1uCanonicalCode signature (scope + 1) level codomainCode with
            | some codomain => some (.sigma domain codomain)
            | none => none
        | none => none
    | .codeIdentity domainCode leftCode rightCode =>
        match decodeK1uCanonicalCode signature scope level domainCode with
        | some domain =>
            match decodeK1uTerm signature scope leftCode with
            | some left =>
                match decodeK1uTerm signature scope rightCode with
                | some right => some (.identity domain left right)
                | none => none
            | none => none
        | none => none
    | .codeLift priorCode =>
        match level with
        | .base => none
        | .next lower =>
            match decodeK1uCanonicalCode signature scope lower priorCode with
            | some prior => some (.lift lower prior)
            | none => none
    | .codeLowerUniverse =>
        match level with
        | .base => none
        | .next lower => some (.lowerUniverse lower)
    | .typeEmpty | .typeUnit | .typePi _ _ | .typeSigma _ _
    | .typeSum _ _ | .typeIdentity _ _ _ | .typeRelation _ _ | .typeW _
    | .typeUniverse _ | .typeEl _ _ | .termVariable _
    | .termEmptyElim _ _ | .termUnit | .termUnitElim _ _ _
    | .termAbstraction _ _
    | .termApplication _ _ | .termPair _ _ | .termFirst _ | .termSecond _
    | .termLeft _ _ | .termRight _ _ | .termSumElim _ _ _ _ | .termRefl _
    | .termIdentityElim _ _ _ _ _ | .termWSup _ _
    | .termPolynomialMap _ _ _ _ _ | .termWRec _ _ _ _ | .termQuote _ _
    | .polynomialConstant _ | .polynomialRecursive | .polynomialSum _ _
    | .polynomialProduct _ _ => none
end

set_option linter.defProp false in
mutual
  def decode_encode_k1u_type
      {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
      (type : K1uRawType signature scope) :
      decodeK1uType signature scope (encodeK1uType type) = some type :=
    match type with
    | .empty => rfl
    | .unit => rfl
    | .pi domain codomain => by
        simp only [encodeK1uType, decodeK1uType]
        rw [decode_encode_k1u_type domain, decode_encode_k1u_type codomain]
    | .sigma domain codomain => by
        simp only [encodeK1uType, decodeK1uType]
        rw [decode_encode_k1u_type domain, decode_encode_k1u_type codomain]
    | .sum left right => by
        simp only [encodeK1uType, decodeK1uType]
        rw [decode_encode_k1u_type left, decode_encode_k1u_type right]
    | .identity type left right => by
        simp only [encodeK1uType, decodeK1uType]
        rw [decode_encode_k1u_type type, decode_encode_k1u_term left,
          decode_encode_k1u_term right]
    | .relation symbol arguments => by
        simp only [encodeK1uType, decodeK1uType]
        rw [k1uFinOfNat?_exact]
        simp only
        rw [decode_encode_k1u_relation_arguments arguments]
    | .w code => by
        simp only [encodeK1uType, decodeK1uType]
        rw [decode_encode_k1u_polynomial code]
    | .universe _ => rfl
    | .el code => by
        simp only [encodeK1uType, decodeK1uType]
        rw [decode_encode_k1u_canonical_code code]

  def decode_encode_k1u_term
      {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
      (term : K1uRawTerm signature scope) :
      decodeK1uTerm signature scope (encodeK1uTerm term) = some term :=
    match term with
    | .variable index => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [k1uFinOfNat?_exact]
    | .emptyElim result absurd => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_type result, decode_encode_k1u_term absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_type result, decode_encode_k1u_term case,
          decode_encode_k1u_term scrutinee]
    | .abstraction domain body => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_type domain, decode_encode_k1u_term body]
    | .application function argument => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_term function,
          decode_encode_k1u_term argument]
    | .pair first second => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_term first, decode_encode_k1u_term second]
    | .first pair => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_term pair]
    | .second pair => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_term pair]
    | .left right value => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_type right, decode_encode_k1u_term value]
    | .right left value => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_type left, decode_encode_k1u_term value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_type result, decode_encode_k1u_term scrutinee,
          decode_encode_k1u_term leftCase,
          decode_encode_k1u_term rightCase]
    | .refl value => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_term value]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_type motive,
          decode_encode_k1u_term reflexiveCase,
          decode_encode_k1u_term left, decode_encode_k1u_term right,
          decode_encode_k1u_term proof]
    | .wSup code layer => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_polynomial code,
          decode_encode_k1u_term layer]
    | .polynomialMap code source target function layer => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_polynomial code,
          decode_encode_k1u_type source, decode_encode_k1u_type target,
          decode_encode_k1u_term function, decode_encode_k1u_term layer]
    | .wRec code result step tree => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_polynomial code,
          decode_encode_k1u_type result, decode_encode_k1u_term step,
          decode_encode_k1u_term tree]
    | .quote code => by
        simp only [encodeK1uTerm, decodeK1uTerm]
        rw [decode_encode_k1u_canonical_code code]

  def decode_encode_k1u_relation_arguments
      {base : ReconstructibleTheory} {signature : K1uSignature base} {scope arity : Nat}
      (arguments : K1uRelationArguments signature scope arity) :
      decodeK1uRelationArguments signature scope arity
          (encodeK1uRelationArguments arguments) = some arguments :=
    match arguments with
    | .nil => rfl
    | .cons domain term tail => by
        simp only [encodeK1uRelationArguments, decodeK1uRelationArguments]
        rw [decode_encode_k1u_type domain, decode_encode_k1u_term term,
          decode_encode_k1u_relation_arguments tail]

  def decode_encode_k1u_polynomial
      {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
      (code : K1uPolynomialCode signature scope) :
      decodeK1uPolynomial signature scope (encodeK1uPolynomial code) =
        some code :=
    match code with
    | .constant type => by
        simp only [encodeK1uPolynomial, decodeK1uPolynomial]
        rw [decode_encode_k1u_type type]
    | .recursive => rfl
    | .sum left right => by
        simp only [encodeK1uPolynomial, decodeK1uPolynomial]
        rw [decode_encode_k1u_polynomial left,
          decode_encode_k1u_polynomial right]
    | .product domain body => by
        simp only [encodeK1uPolynomial, decodeK1uPolynomial]
        rw [decode_encode_k1u_type domain,
          decode_encode_k1u_polynomial body]

  def decode_encode_k1u_canonical_code
      {base : ReconstructibleTheory} {signature : K1uSignature base}
      {scope : Nat} {level : TowerLevel}
      (code : K1uCanonicalCode signature scope level) :
      decodeK1uCanonicalCode signature scope level
          (encodeK1uCanonicalCode code) = some code :=
    match code with
    | .empty | .unit | .lowerUniverse _ => rfl
    | .sum left right => by
        simp only [encodeK1uCanonicalCode, decodeK1uCanonicalCode]
        rw [decode_encode_k1u_canonical_code left,
          decode_encode_k1u_canonical_code right]
    | .pi domain codomain => by
        simp only [encodeK1uCanonicalCode, decodeK1uCanonicalCode]
        rw [decode_encode_k1u_canonical_code domain,
          decode_encode_k1u_canonical_code codomain]
    | .sigma domain codomain => by
        simp only [encodeK1uCanonicalCode, decodeK1uCanonicalCode]
        rw [decode_encode_k1u_canonical_code domain,
          decode_encode_k1u_canonical_code codomain]
    | .identity domain left right => by
        simp only [encodeK1uCanonicalCode, decodeK1uCanonicalCode]
        rw [decode_encode_k1u_canonical_code domain,
          decode_encode_k1u_term left, decode_encode_k1u_term right]
    | .lift lower prior => by
        simp only [encodeK1uCanonicalCode, decodeK1uCanonicalCode]
        rw [decode_encode_k1u_canonical_code prior]
end

structure K1uContextCode : Type where
  scope : Nat
  entries : List K1uSyntaxCode
  deriving DecidableEq

def encodeK1uContext {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat} :
    K1uContext signature scope → List K1uSyntaxCode
  | .empty => []
  | .extend initial type => encodeK1uType type :: encodeK1uContext initial

def decodeK1uContext {base : ReconstructibleTheory}
    (signature : K1uSignature base) :
    (scope : Nat) → List K1uSyntaxCode → Option (K1uContext signature scope)
  | 0, [] => some .empty
  | scope + 1, typeCode :: initialCodes =>
      match decodeK1uType signature scope typeCode with
      | some type =>
          match decodeK1uContext signature scope initialCodes with
          | some initial => some (.extend initial type)
          | none => none
      | none => none
  | 0, _ :: _ => none
  | _ + 1, [] => none

set_option linter.defProp false in
def decode_encode_k1u_context
    {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (context : K1uContext signature scope) :
    decodeK1uContext signature scope (encodeK1uContext context) =
      some context :=
  match context with
  | .empty => rfl
  | .extend initial type => by
      simp only [encodeK1uContext, decodeK1uContext]
      rw [decode_encode_k1u_type type]
      rw [decode_encode_k1u_context initial]

inductive K1uJudgmentCode : Type
  | wellFormedContext : K1uContextCode → K1uJudgmentCode
  | wellFormedType : K1uContextCode → K1uSyntaxCode → K1uJudgmentCode
  | wellFormedPolynomial : K1uContextCode → K1uSyntaxCode → K1uJudgmentCode
  | wellFormedCode : K1uContextCode → TowerLevel → K1uSyntaxCode →
      K1uJudgmentCode
  | hasType : K1uContextCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uJudgmentCode
  | equalType : K1uContextCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uJudgmentCode
  | equalTerm : K1uContextCode → K1uSyntaxCode → K1uSyntaxCode →
      K1uSyntaxCode → K1uJudgmentCode
  deriving DecidableEq

private def contextCode {base : ReconstructibleTheory} {signature : K1uSignature base} {scope : Nat}
    (context : K1uContext signature scope) : K1uContextCode :=
  ⟨scope, encodeK1uContext context⟩

def encodeK1uJudgment {base : ReconstructibleTheory} {signature : K1uSignature base} :
    K1uJudgment signature → K1uJudgmentCode
  | .wellFormedContext context => .wellFormedContext (contextCode context)
  | .wellFormedType context type =>
      .wellFormedType (contextCode context) (encodeK1uType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (contextCode context) (encodeK1uPolynomial code)
  | .wellFormedCode context (level := level) code =>
      .wellFormedCode (contextCode context) level
        (encodeK1uCanonicalCode code)
  | .hasType context term type =>
      .hasType (contextCode context) (encodeK1uTerm term) (encodeK1uType type)
  | .equalType context left right =>
      .equalType (contextCode context) (encodeK1uType left)
        (encodeK1uType right)
  | .equalTerm context left right type =>
      .equalTerm (contextCode context) (encodeK1uTerm left)
        (encodeK1uTerm right) (encodeK1uType type)

def decodeK1uJudgment {base : ReconstructibleTheory}
    (signature : K1uSignature base) :
    K1uJudgmentCode → Option (K1uJudgment signature)
  | .wellFormedContext ⟨scope, entries⟩ =>
      match decodeK1uContext signature scope entries with
      | some context => some (.wellFormedContext context)
      | none => none
  | .wellFormedType ⟨scope, entries⟩ typeCode =>
      match decodeK1uContext signature scope entries with
      | some context =>
          match decodeK1uType signature scope typeCode with
          | some type => some (.wellFormedType context type)
          | none => none
      | none => none
  | .wellFormedPolynomial ⟨scope, entries⟩ polynomialCode =>
      match decodeK1uContext signature scope entries with
      | some context =>
          match decodeK1uPolynomial signature scope polynomialCode with
          | some code => some (.wellFormedPolynomial context code)
          | none => none
      | none => none
  | .wellFormedCode ⟨scope, entries⟩ level codeCode =>
      match decodeK1uContext signature scope entries with
      | some context =>
          match decodeK1uCanonicalCode signature scope level codeCode with
          | some code => some (.wellFormedCode context code)
          | none => none
      | none => none
  | .hasType ⟨scope, entries⟩ termCode typeCode =>
      match decodeK1uContext signature scope entries with
      | some context =>
          match decodeK1uTerm signature scope termCode with
          | some term =>
              match decodeK1uType signature scope typeCode with
              | some type => some (.hasType context term type)
              | none => none
          | none => none
      | none => none
  | .equalType ⟨scope, entries⟩ leftCode rightCode =>
      match decodeK1uContext signature scope entries with
      | some context =>
          match decodeK1uType signature scope leftCode with
          | some left =>
              match decodeK1uType signature scope rightCode with
              | some right => some (.equalType context left right)
              | none => none
          | none => none
      | none => none
  | .equalTerm ⟨scope, entries⟩ leftCode rightCode typeCode =>
      match decodeK1uContext signature scope entries with
      | some context =>
          match decodeK1uTerm signature scope leftCode with
          | some left =>
              match decodeK1uTerm signature scope rightCode with
              | some right =>
                  match decodeK1uType signature scope typeCode with
                  | some type => some (.equalTerm context left right type)
                  | none => none
              | none => none
          | none => none
      | none => none

set_option linter.defProp false in
def decode_encode_k1u_judgment {base : ReconstructibleTheory} {signature : K1uSignature base}
    (judgment : K1uJudgment signature) :
    decodeK1uJudgment signature (encodeK1uJudgment judgment) =
      some judgment :=
  match judgment with
  | .wellFormedContext context => by
      simp only [encodeK1uJudgment, decodeK1uJudgment, contextCode]
      rw [decode_encode_k1u_context context]
  | .wellFormedType context type => by
      simp only [encodeK1uJudgment, decodeK1uJudgment, contextCode]
      rw [decode_encode_k1u_context context, decode_encode_k1u_type type]
  | .wellFormedPolynomial context code => by
      simp only [encodeK1uJudgment, decodeK1uJudgment, contextCode]
      rw [decode_encode_k1u_context context,
        decode_encode_k1u_polynomial code]
  | .wellFormedCode context code => by
      simp only [encodeK1uJudgment, decodeK1uJudgment, contextCode]
      rw [decode_encode_k1u_context context,
        decode_encode_k1u_canonical_code code]
  | .hasType context term type => by
      simp only [encodeK1uJudgment, decodeK1uJudgment, contextCode]
      rw [decode_encode_k1u_context context, decode_encode_k1u_term term,
        decode_encode_k1u_type type]
  | .equalType context left right => by
      simp only [encodeK1uJudgment, decodeK1uJudgment, contextCode]
      rw [decode_encode_k1u_context context, decode_encode_k1u_type left,
        decode_encode_k1u_type right]
  | .equalTerm context left right type => by
      simp only [encodeK1uJudgment, decodeK1uJudgment, contextCode]
      rw [decode_encode_k1u_context context, decode_encode_k1u_term left,
        decode_encode_k1u_term right, decode_encode_k1u_type type]

theorem encodeK1uJudgment_injective {base : ReconstructibleTheory} {signature : K1uSignature base} :
    Function.Injective (@encodeK1uJudgment base signature) := by
  intro left right exact
  have decoded := congrArg (decodeK1uJudgment signature) exact
  rw [decode_encode_k1u_judgment left,
    decode_encode_k1u_judgment right] at decoded
  exact Option.some.inj decoded

def k1uJudgmentEquality {base : ReconstructibleTheory} {signature : K1uSignature base}
    (left right : K1uJudgment signature) : Decidable (left = right) :=
  match decEq (encodeK1uJudgment left) (encodeK1uJudgment right) with
  | isTrue exact => isTrue (encodeK1uJudgment_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeK1uJudgment exact))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uSyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1uSyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1uArgumentCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1u_type
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1u_term
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1u_relation_arguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1u_polynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1u_canonical_code
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1uContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1u_context
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1uJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1u_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1uJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uJudgmentEquality
/- AXIOM_AUDIT_END -/
