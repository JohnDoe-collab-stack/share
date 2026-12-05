import ConstitutiveCircularity.Reference.ReconstructiveCoinductive.RawJudgment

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

namespace ConstitutiveCircularity
namespace Reference
namespace ReconstructiveCoinductive

mutual
  inductive ReferenceCoinductiveSyntaxCode : Type
  | typeEmpty
  | typeUnit
  | typePi : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | typeSigma : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | typeSum : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | typeIdentity : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode
  | typeRelation : Nat → ReferenceCoinductiveArgumentCodeList →
      ReferenceCoinductiveSyntaxCode
  | typeW : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | typeNu : Nat → ReferenceCoinductiveSyntaxCode
  | termVariable : Nat → ReferenceCoinductiveSyntaxCode
  | termEmptyElim : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termUnit
  | termUnitElim : ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode
  | termAbstraction : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termApplication : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termPair : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termFirst : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termSecond : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termLeft : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termRight : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termSumElim : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termRefl : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termIdentityElim : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termWSup : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termPolynomialMap : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termWRec : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termOut : Nat → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | termCoiter : Nat → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | polynomialConstant : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | polynomialRecursive
  | polynomialSum : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  | polynomialProduct : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode
  deriving DecidableEq

  inductive ReferenceCoinductiveArgumentCodeList : Type
    | nil
    | cons : ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveArgumentCodeList →
        ReferenceCoinductiveArgumentCodeList
    deriving DecidableEq
end

mutual
  def encodeReferenceCoinductiveType  {signature : ReferenceCoinductiveSignature} {scope : Nat} :
      ReferenceCoinductiveType signature scope → ReferenceCoinductiveSyntaxCode
    | .empty => .typeEmpty
    | .unit => .typeUnit
    | .pi domain codomain =>
        .typePi (encodeReferenceCoinductiveType domain) (encodeReferenceCoinductiveType codomain)
    | .sigma domain codomain =>
        .typeSigma (encodeReferenceCoinductiveType domain) (encodeReferenceCoinductiveType codomain)
    | .sum left right => .typeSum (encodeReferenceCoinductiveType left) (encodeReferenceCoinductiveType right)
    | .identity type left right =>
        .typeIdentity (encodeReferenceCoinductiveType type) (encodeReferenceCoinductiveTerm left)
          (encodeReferenceCoinductiveTerm right)
    | .relation symbol arguments =>
        .typeRelation symbol.val (encodeReferenceCoinductiveRelationArguments arguments)
    | .w code => .typeW (encodeReferenceCoinductivePolynomial code)
    | .nu symbol => .typeNu symbol.val

  def encodeReferenceCoinductiveTerm  {signature : ReferenceCoinductiveSignature} {scope : Nat} :
      ReferenceCoinductiveTerm signature scope → ReferenceCoinductiveSyntaxCode
    | .variable index => .termVariable index.val
    | .emptyElim result absurd =>
        .termEmptyElim (encodeReferenceCoinductiveType result) (encodeReferenceCoinductiveTerm absurd)
    | .unitIntro => .termUnit
    | .unitElim result case scrutinee =>
        .termUnitElim (encodeReferenceCoinductiveType result)
          (encodeReferenceCoinductiveTerm case)
          (encodeReferenceCoinductiveTerm scrutinee)
    | .abstraction domain body =>
        .termAbstraction (encodeReferenceCoinductiveType domain) (encodeReferenceCoinductiveTerm body)
    | .application function argument =>
        .termApplication (encodeReferenceCoinductiveTerm function) (encodeReferenceCoinductiveTerm argument)
    | .pair first second =>
        .termPair (encodeReferenceCoinductiveTerm first) (encodeReferenceCoinductiveTerm second)
    | .first pair => .termFirst (encodeReferenceCoinductiveTerm pair)
    | .second pair => .termSecond (encodeReferenceCoinductiveTerm pair)
    | .left right value =>
        .termLeft (encodeReferenceCoinductiveType right) (encodeReferenceCoinductiveTerm value)
    | .right left value =>
        .termRight (encodeReferenceCoinductiveType left) (encodeReferenceCoinductiveTerm value)
    | .sumElim result scrutinee leftCase rightCase =>
        .termSumElim (encodeReferenceCoinductiveType result) (encodeReferenceCoinductiveTerm scrutinee)
          (encodeReferenceCoinductiveTerm leftCase) (encodeReferenceCoinductiveTerm rightCase)
    | .refl value => .termRefl (encodeReferenceCoinductiveTerm value)
    | .identityElim motive reflexiveCase left right proof =>
        .termIdentityElim (encodeReferenceCoinductiveType motive)
          (encodeReferenceCoinductiveTerm reflexiveCase) (encodeReferenceCoinductiveTerm left)
          (encodeReferenceCoinductiveTerm right) (encodeReferenceCoinductiveTerm proof)
    | .wSup code layer =>
        .termWSup (encodeReferenceCoinductivePolynomial code) (encodeReferenceCoinductiveTerm layer)
    | .polynomialMap code source target function layer =>
        .termPolynomialMap (encodeReferenceCoinductivePolynomial code) (encodeReferenceCoinductiveType source)
          (encodeReferenceCoinductiveType target) (encodeReferenceCoinductiveTerm function) (encodeReferenceCoinductiveTerm layer)
    | .wRec code result step tree =>
        .termWRec (encodeReferenceCoinductivePolynomial code) (encodeReferenceCoinductiveType result)
          (encodeReferenceCoinductiveTerm step) (encodeReferenceCoinductiveTerm tree)
    | .out symbol value =>
        .termOut symbol.val (encodeReferenceCoinductiveTerm value)
    | .coiter symbol carrier step seed =>
        .termCoiter symbol.val (encodeReferenceCoinductiveType carrier)
          (encodeReferenceCoinductiveTerm step) (encodeReferenceCoinductiveTerm seed)

  def encodeReferenceCoinductiveRelationArguments
       {signature : ReferenceCoinductiveSignature} {scope arity : Nat} :
      ReferenceCoinductiveRelationArguments signature scope arity → ReferenceCoinductiveArgumentCodeList
    | .nil => .nil
    | .cons domain term tail =>
        .cons (encodeReferenceCoinductiveType domain) (encodeReferenceCoinductiveTerm term)
          (encodeReferenceCoinductiveRelationArguments tail)

  def encodeReferenceCoinductivePolynomial
       {signature : ReferenceCoinductiveSignature} {scope : Nat} :
      ReferenceCoinductivePolynomial signature scope → ReferenceCoinductiveSyntaxCode
    | .constant type => .polynomialConstant (encodeReferenceCoinductiveType type)
    | .recursive => .polynomialRecursive
    | .sum left right =>
        .polynomialSum (encodeReferenceCoinductivePolynomial left) (encodeReferenceCoinductivePolynomial right)
    | .product domain body =>
        .polynomialProduct (encodeReferenceCoinductiveType domain) (encodeReferenceCoinductivePolynomial body)
end

def referenceCoinductiveFinOfNat? (bound value : Nat) : Option (Fin bound) :=
  if inside : value < bound then some ⟨value, inside⟩ else none

theorem referenceCoinductiveFinOfNat?_exact {bound : Nat} (value : Fin bound) :
    referenceCoinductiveFinOfNat? bound value.val = some value := by
  unfold referenceCoinductiveFinOfNat?
  rw [dif_pos value.isLt]

mutual
  def decodeReferenceCoinductiveType  (signature : ReferenceCoinductiveSignature) (scope : Nat)
      (code : ReferenceCoinductiveSyntaxCode) : Option (ReferenceCoinductiveType signature scope) :=
    match code with
    | .typeEmpty => some .empty
    | .typeUnit => some .unit
    | .typePi domainCode codomainCode =>
        match decodeReferenceCoinductiveType signature scope domainCode with
        | some domain =>
            match decodeReferenceCoinductiveType signature (scope + 1) codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .typeSigma domainCode codomainCode =>
        match decodeReferenceCoinductiveType signature scope domainCode with
        | some domain =>
            match decodeReferenceCoinductiveType signature (scope + 1) codomainCode with
            | some codomain => some (.sigma domain codomain)
            | none => none
        | none => none
    | .typeSum leftCode rightCode =>
        match decodeReferenceCoinductiveType signature scope leftCode with
        | some left =>
            match decodeReferenceCoinductiveType signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .typeIdentity typeCode leftCode rightCode =>
        match decodeReferenceCoinductiveType signature scope typeCode with
        | some type =>
            match decodeReferenceCoinductiveTerm signature scope leftCode with
            | some left =>
                match decodeReferenceCoinductiveTerm signature scope rightCode with
                | some right => some (.identity type left right)
                | none => none
            | none => none
        | none => none
    | .typeRelation symbolCode argumentCodes =>
        match referenceCoinductiveFinOfNat? signature.base.relationCount symbolCode with
        | some symbol =>
            match decodeReferenceCoinductiveRelationArguments signature scope
                (signature.base.relationArity symbol) argumentCodes with
            | some arguments => some (.relation symbol arguments)
            | none => none
        | none => none
    | .typeW polynomialCode =>
        match decodeReferenceCoinductivePolynomial signature scope polynomialCode with
        | some code => some (.w code)
        | none => none
    | .typeNu symbolCode =>
        match referenceCoinductiveFinOfNat? signature.coalgebraCount symbolCode with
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

  def decodeReferenceCoinductiveTerm  (signature : ReferenceCoinductiveSignature) (scope : Nat)
      (code : ReferenceCoinductiveSyntaxCode) : Option (ReferenceCoinductiveTerm signature scope) :=
    match code with
    | .termVariable indexCode =>
        match referenceCoinductiveFinOfNat? scope indexCode with
        | some index => some (.variable index)
        | none => none
    | .termEmptyElim resultCode absurdCode =>
        match decodeReferenceCoinductiveType signature scope resultCode with
        | some result =>
            match decodeReferenceCoinductiveTerm signature scope absurdCode with
            | some absurd => some (.emptyElim result absurd)
            | none => none
        | none => none
    | .termUnit => some .unitIntro
    | .termUnitElim resultCode caseCode scrutineeCode =>
        match decodeReferenceCoinductiveType signature scope resultCode with
        | some result =>
            match decodeReferenceCoinductiveTerm signature scope caseCode with
            | some case =>
                match decodeReferenceCoinductiveTerm signature scope scrutineeCode with
                | some scrutinee => some (.unitElim result case scrutinee)
                | none => none
            | none => none
        | none => none
    | .termAbstraction domainCode bodyCode =>
        match decodeReferenceCoinductiveType signature scope domainCode with
        | some domain =>
            match decodeReferenceCoinductiveTerm signature (scope + 1) bodyCode with
            | some body => some (.abstraction domain body)
            | none => none
        | none => none
    | .termApplication functionCode argumentCode =>
        match decodeReferenceCoinductiveTerm signature scope functionCode with
        | some function =>
            match decodeReferenceCoinductiveTerm signature scope argumentCode with
            | some argument => some (.application function argument)
            | none => none
        | none => none
    | .termPair firstCode secondCode =>
        match decodeReferenceCoinductiveTerm signature scope firstCode with
        | some first =>
            match decodeReferenceCoinductiveTerm signature scope secondCode with
            | some second => some (.pair first second)
            | none => none
        | none => none
    | .termFirst pairCode =>
        match decodeReferenceCoinductiveTerm signature scope pairCode with
        | some pair => some (.first pair)
        | none => none
    | .termSecond pairCode =>
        match decodeReferenceCoinductiveTerm signature scope pairCode with
        | some pair => some (.second pair)
        | none => none
    | .termLeft rightCode valueCode =>
        match decodeReferenceCoinductiveType signature scope rightCode with
        | some right =>
            match decodeReferenceCoinductiveTerm signature scope valueCode with
            | some value => some (.left right value)
            | none => none
        | none => none
    | .termRight leftCode valueCode =>
        match decodeReferenceCoinductiveType signature scope leftCode with
        | some left =>
            match decodeReferenceCoinductiveTerm signature scope valueCode with
            | some value => some (.right left value)
            | none => none
        | none => none
    | .termSumElim resultCode scrutineeCode leftCode rightCode =>
        match decodeReferenceCoinductiveType signature scope resultCode with
        | some result =>
            match decodeReferenceCoinductiveTerm signature scope scrutineeCode with
            | some scrutinee =>
                match decodeReferenceCoinductiveTerm signature (scope + 1) leftCode with
                | some leftCase =>
                    match decodeReferenceCoinductiveTerm signature (scope + 1) rightCode with
                    | some rightCase =>
                        some (.sumElim result scrutinee leftCase rightCase)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termRefl valueCode =>
        match decodeReferenceCoinductiveTerm signature scope valueCode with
        | some value => some (.refl value)
        | none => none
    | .termIdentityElim motiveCode reflexiveCode leftCode rightCode proofCode =>
        match decodeReferenceCoinductiveType signature (scope + 2) motiveCode with
        | some motive =>
            match decodeReferenceCoinductiveTerm signature scope reflexiveCode with
            | some reflexiveCase =>
                match decodeReferenceCoinductiveTerm signature scope leftCode with
                | some left =>
                    match decodeReferenceCoinductiveTerm signature scope rightCode with
                    | some right =>
                        match decodeReferenceCoinductiveTerm signature scope proofCode with
                        | some proof =>
                            some (.identityElim motive reflexiveCase
                              left right proof)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWSup code layerCode =>
        match decodeReferenceCoinductivePolynomial signature scope code with
        | some polynomial =>
            match decodeReferenceCoinductiveTerm signature scope layerCode with
            | some layer => some (.wSup polynomial layer)
            | none => none
        | none => none
    | .termPolynomialMap code sourceCode targetCode functionCode layerCode =>
        match decodeReferenceCoinductivePolynomial signature scope code with
        | some polynomial =>
            match decodeReferenceCoinductiveType signature scope sourceCode with
            | some source =>
                match decodeReferenceCoinductiveType signature scope targetCode with
                | some target =>
                    match decodeReferenceCoinductiveTerm signature scope functionCode with
                    | some function =>
                        match decodeReferenceCoinductiveTerm signature scope layerCode with
                        | some layer =>
                            some (.polynomialMap polynomial source target
                              function layer)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWRec code resultCode stepCode treeCode =>
        match decodeReferenceCoinductivePolynomial signature scope code with
        | some polynomial =>
            match decodeReferenceCoinductiveType signature scope resultCode with
            | some result =>
                match decodeReferenceCoinductiveTerm signature scope stepCode with
                | some step =>
                    match decodeReferenceCoinductiveTerm signature scope treeCode with
                    | some tree => some (.wRec polynomial result step tree)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termOut symbolCode valueCode =>
        match referenceCoinductiveFinOfNat? signature.coalgebraCount symbolCode with
        | some symbol =>
            match decodeReferenceCoinductiveTerm signature scope valueCode with
            | some value => some (.out symbol value)
            | none => none
        | none => none
    | .termCoiter symbolCode carrierCode stepCode seedCode =>
        match referenceCoinductiveFinOfNat? signature.coalgebraCount symbolCode with
        | some symbol =>
            match decodeReferenceCoinductiveType signature scope carrierCode with
            | some carrier =>
                match decodeReferenceCoinductiveTerm signature scope stepCode with
                | some step =>
                    match decodeReferenceCoinductiveTerm signature scope seedCode with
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

  def decodeReferenceCoinductiveRelationArguments
       (signature : ReferenceCoinductiveSignature) (scope arity : Nat)
      (codes : ReferenceCoinductiveArgumentCodeList) :
      Option (ReferenceCoinductiveRelationArguments signature scope arity) :=
    match arity, codes with
    | 0, .nil => some .nil
    | arity + 1, .cons domainCode termCode tailCodes =>
        match decodeReferenceCoinductiveType signature scope domainCode with
        | some domain =>
            match decodeReferenceCoinductiveTerm signature scope termCode with
            | some term =>
                match decodeReferenceCoinductiveRelationArguments signature scope arity
                    tailCodes with
                | some tail => some (.cons domain term tail)
                | none => none
            | none => none
        | none => none
    | 0, .cons _ _ _ => none
    | _ + 1, .nil => none

  def decodeReferenceCoinductivePolynomial  (signature : ReferenceCoinductiveSignature) (scope : Nat)
      (code : ReferenceCoinductiveSyntaxCode) : Option (ReferenceCoinductivePolynomial signature scope) :=
    match code with
    | .polynomialConstant typeCode =>
        match decodeReferenceCoinductiveType signature scope typeCode with
        | some type => some (.constant type)
        | none => none
    | .polynomialRecursive => some .recursive
    | .polynomialSum leftCode rightCode =>
        match decodeReferenceCoinductivePolynomial signature scope leftCode with
        | some left =>
            match decodeReferenceCoinductivePolynomial signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .polynomialProduct domainCode bodyCode =>
        match decodeReferenceCoinductiveType signature scope domainCode with
        | some domain =>
            match decodeReferenceCoinductivePolynomial signature (scope + 1) bodyCode with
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
  def decode_encode_referenceCoinductive_type
       {signature : ReferenceCoinductiveSignature} {scope : Nat}
      (type : ReferenceCoinductiveType signature scope) :
      decodeReferenceCoinductiveType signature scope (encodeReferenceCoinductiveType type) = some type :=
    match type with
    | .empty => rfl
    | .unit => rfl
    | .pi domain codomain => by
        simp only [encodeReferenceCoinductiveType, decodeReferenceCoinductiveType]
        rw [decode_encode_referenceCoinductive_type domain, decode_encode_referenceCoinductive_type codomain]
    | .sigma domain codomain => by
        simp only [encodeReferenceCoinductiveType, decodeReferenceCoinductiveType]
        rw [decode_encode_referenceCoinductive_type domain, decode_encode_referenceCoinductive_type codomain]
    | .sum left right => by
        simp only [encodeReferenceCoinductiveType, decodeReferenceCoinductiveType]
        rw [decode_encode_referenceCoinductive_type left, decode_encode_referenceCoinductive_type right]
    | .identity type left right => by
        simp only [encodeReferenceCoinductiveType, decodeReferenceCoinductiveType]
        rw [decode_encode_referenceCoinductive_type type, decode_encode_referenceCoinductive_term left,
          decode_encode_referenceCoinductive_term right]
    | .relation symbol arguments => by
        simp only [encodeReferenceCoinductiveType, decodeReferenceCoinductiveType]
        rw [referenceCoinductiveFinOfNat?_exact]
        simp only
        rw [decode_encode_referenceCoinductive_relation_arguments arguments]
    | .w code => by
        simp only [encodeReferenceCoinductiveType, decodeReferenceCoinductiveType]
        rw [decode_encode_referenceCoinductive_polynomial code]
    | .nu symbol => by
        simp only [encodeReferenceCoinductiveType, decodeReferenceCoinductiveType]
        rw [referenceCoinductiveFinOfNat?_exact]

  def decode_encode_referenceCoinductive_term
       {signature : ReferenceCoinductiveSignature} {scope : Nat}
      (term : ReferenceCoinductiveTerm signature scope) :
      decodeReferenceCoinductiveTerm signature scope (encodeReferenceCoinductiveTerm term) = some term :=
    match term with
    | .variable index => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [referenceCoinductiveFinOfNat?_exact]
    | .emptyElim result absurd => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_type result, decode_encode_referenceCoinductive_term absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_type result,
          decode_encode_referenceCoinductive_term case,
          decode_encode_referenceCoinductive_term scrutinee]
    | .abstraction domain body => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_type domain, decode_encode_referenceCoinductive_term body]
    | .application function argument => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_term function,
          decode_encode_referenceCoinductive_term argument]
    | .pair first second => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_term first, decode_encode_referenceCoinductive_term second]
    | .first pair => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_term pair]
    | .second pair => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_term pair]
    | .left right value => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_type right, decode_encode_referenceCoinductive_term value]
    | .right left value => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_type left, decode_encode_referenceCoinductive_term value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_type result, decode_encode_referenceCoinductive_term scrutinee,
          decode_encode_referenceCoinductive_term leftCase,
          decode_encode_referenceCoinductive_term rightCase]
    | .refl value => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_term value]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_type motive,
          decode_encode_referenceCoinductive_term reflexiveCase,
          decode_encode_referenceCoinductive_term left, decode_encode_referenceCoinductive_term right,
          decode_encode_referenceCoinductive_term proof]
    | .wSup code layer => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_polynomial code,
          decode_encode_referenceCoinductive_term layer]
    | .polynomialMap code source target function layer => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_polynomial code,
          decode_encode_referenceCoinductive_type source, decode_encode_referenceCoinductive_type target,
          decode_encode_referenceCoinductive_term function, decode_encode_referenceCoinductive_term layer]
    | .wRec code result step tree => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [decode_encode_referenceCoinductive_polynomial code,
          decode_encode_referenceCoinductive_type result, decode_encode_referenceCoinductive_term step,
          decode_encode_referenceCoinductive_term tree]
    | .out symbol value => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [referenceCoinductiveFinOfNat?_exact]
        simp only
        rw [decode_encode_referenceCoinductive_term value]
    | .coiter symbol carrier step seed => by
        simp only [encodeReferenceCoinductiveTerm, decodeReferenceCoinductiveTerm]
        rw [referenceCoinductiveFinOfNat?_exact]
        simp only
        rw [decode_encode_referenceCoinductive_type carrier,
          decode_encode_referenceCoinductive_term step,
          decode_encode_referenceCoinductive_term seed]

  def decode_encode_referenceCoinductive_relation_arguments
       {signature : ReferenceCoinductiveSignature} {scope arity : Nat}
      (arguments : ReferenceCoinductiveRelationArguments signature scope arity) :
      decodeReferenceCoinductiveRelationArguments signature scope arity
          (encodeReferenceCoinductiveRelationArguments arguments) = some arguments :=
    match arguments with
    | .nil => rfl
    | .cons domain term tail => by
        simp only [encodeReferenceCoinductiveRelationArguments, decodeReferenceCoinductiveRelationArguments]
        rw [decode_encode_referenceCoinductive_type domain, decode_encode_referenceCoinductive_term term,
          decode_encode_referenceCoinductive_relation_arguments tail]

  def decode_encode_referenceCoinductive_polynomial
       {signature : ReferenceCoinductiveSignature} {scope : Nat}
      (code : ReferenceCoinductivePolynomial signature scope) :
      decodeReferenceCoinductivePolynomial signature scope (encodeReferenceCoinductivePolynomial code) =
        some code :=
    match code with
    | .constant type => by
        simp only [encodeReferenceCoinductivePolynomial, decodeReferenceCoinductivePolynomial]
        rw [decode_encode_referenceCoinductive_type type]
    | .recursive => rfl
    | .sum left right => by
        simp only [encodeReferenceCoinductivePolynomial, decodeReferenceCoinductivePolynomial]
        rw [decode_encode_referenceCoinductive_polynomial left,
          decode_encode_referenceCoinductive_polynomial right]
    | .product domain body => by
        simp only [encodeReferenceCoinductivePolynomial, decodeReferenceCoinductivePolynomial]
        rw [decode_encode_referenceCoinductive_type domain,
          decode_encode_referenceCoinductive_polynomial body]
end

structure ReferenceCoinductiveContextCode : Type where
  scope : Nat
  entries : List ReferenceCoinductiveSyntaxCode
  deriving DecidableEq

def encodeReferenceCoinductiveContext  {signature : ReferenceCoinductiveSignature} {scope : Nat} :
    ReferenceCoinductiveContext signature scope → List ReferenceCoinductiveSyntaxCode
  | .empty => []
  | .extend initial type => encodeReferenceCoinductiveType type :: encodeReferenceCoinductiveContext initial

def decodeReferenceCoinductiveContext  (signature : ReferenceCoinductiveSignature) :
    (scope : Nat) → List ReferenceCoinductiveSyntaxCode → Option (ReferenceCoinductiveContext signature scope)
  | 0, [] => some .empty
  | scope + 1, typeCode :: initialCodes =>
      match decodeReferenceCoinductiveType signature scope typeCode with
      | some type =>
          match decodeReferenceCoinductiveContext signature scope initialCodes with
          | some initial => some (.extend initial type)
          | none => none
      | none => none
  | 0, _ :: _ => none
  | _ + 1, [] => none

set_option linter.defProp false in
def decode_encode_referenceCoinductive_context
     {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope) :
    decodeReferenceCoinductiveContext signature scope (encodeReferenceCoinductiveContext context) =
      some context :=
  match context with
  | .empty => rfl
  | .extend initial type => by
      simp only [encodeReferenceCoinductiveContext, decodeReferenceCoinductiveContext]
      rw [decode_encode_referenceCoinductive_type type]
      rw [decode_encode_referenceCoinductive_context initial]

inductive ReferenceCoinductiveJudgmentCode : Type
  | wellFormedContext : ReferenceCoinductiveContextCode → ReferenceCoinductiveJudgmentCode
  | wellFormedType : ReferenceCoinductiveContextCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveJudgmentCode
  | wellFormedPolynomial : ReferenceCoinductiveContextCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveJudgmentCode
  | hasType : ReferenceCoinductiveContextCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveJudgmentCode
  | equalType : ReferenceCoinductiveContextCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveJudgmentCode
  | equalTerm : ReferenceCoinductiveContextCode → ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveSyntaxCode →
      ReferenceCoinductiveSyntaxCode → ReferenceCoinductiveJudgmentCode
  deriving DecidableEq

private def contextCode  {signature : ReferenceCoinductiveSignature} {scope : Nat}
    (context : ReferenceCoinductiveContext signature scope) : ReferenceCoinductiveContextCode :=
  ⟨scope, encodeReferenceCoinductiveContext context⟩

def encodeReferenceCoinductiveJudgment  {signature : ReferenceCoinductiveSignature} :
    ReferenceCoinductiveJudgment signature → ReferenceCoinductiveJudgmentCode
  | .wellFormedContext context => .wellFormedContext (contextCode context)
  | .wellFormedType context type =>
      .wellFormedType (contextCode context) (encodeReferenceCoinductiveType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (contextCode context) (encodeReferenceCoinductivePolynomial code)
  | .hasType context term type =>
      .hasType (contextCode context) (encodeReferenceCoinductiveTerm term) (encodeReferenceCoinductiveType type)
  | .equalType context left right =>
      .equalType (contextCode context) (encodeReferenceCoinductiveType left)
        (encodeReferenceCoinductiveType right)
  | .equalTerm context left right type =>
      .equalTerm (contextCode context) (encodeReferenceCoinductiveTerm left)
        (encodeReferenceCoinductiveTerm right) (encodeReferenceCoinductiveType type)

def decodeReferenceCoinductiveJudgment  (signature : ReferenceCoinductiveSignature) :
    ReferenceCoinductiveJudgmentCode → Option (ReferenceCoinductiveJudgment signature)
  | .wellFormedContext ⟨scope, entries⟩ =>
      match decodeReferenceCoinductiveContext signature scope entries with
      | some context => some (.wellFormedContext context)
      | none => none
  | .wellFormedType ⟨scope, entries⟩ typeCode =>
      match decodeReferenceCoinductiveContext signature scope entries with
      | some context =>
          match decodeReferenceCoinductiveType signature scope typeCode with
          | some type => some (.wellFormedType context type)
          | none => none
      | none => none
  | .wellFormedPolynomial ⟨scope, entries⟩ polynomialCode =>
      match decodeReferenceCoinductiveContext signature scope entries with
      | some context =>
          match decodeReferenceCoinductivePolynomial signature scope polynomialCode with
          | some code => some (.wellFormedPolynomial context code)
          | none => none
      | none => none
  | .hasType ⟨scope, entries⟩ termCode typeCode =>
      match decodeReferenceCoinductiveContext signature scope entries with
      | some context =>
          match decodeReferenceCoinductiveTerm signature scope termCode with
          | some term =>
              match decodeReferenceCoinductiveType signature scope typeCode with
              | some type => some (.hasType context term type)
              | none => none
          | none => none
      | none => none
  | .equalType ⟨scope, entries⟩ leftCode rightCode =>
      match decodeReferenceCoinductiveContext signature scope entries with
      | some context =>
          match decodeReferenceCoinductiveType signature scope leftCode with
          | some left =>
              match decodeReferenceCoinductiveType signature scope rightCode with
              | some right => some (.equalType context left right)
              | none => none
          | none => none
      | none => none
  | .equalTerm ⟨scope, entries⟩ leftCode rightCode typeCode =>
      match decodeReferenceCoinductiveContext signature scope entries with
      | some context =>
          match decodeReferenceCoinductiveTerm signature scope leftCode with
          | some left =>
              match decodeReferenceCoinductiveTerm signature scope rightCode with
              | some right =>
                  match decodeReferenceCoinductiveType signature scope typeCode with
                  | some type => some (.equalTerm context left right type)
                  | none => none
              | none => none
          | none => none
      | none => none

set_option linter.defProp false in
def decode_encode_referenceCoinductive_judgment  {signature : ReferenceCoinductiveSignature}
    (judgment : ReferenceCoinductiveJudgment signature) :
    decodeReferenceCoinductiveJudgment signature (encodeReferenceCoinductiveJudgment judgment) =
      some judgment :=
  match judgment with
  | .wellFormedContext context => by
      simp only [encodeReferenceCoinductiveJudgment, decodeReferenceCoinductiveJudgment, contextCode]
      rw [decode_encode_referenceCoinductive_context context]
  | .wellFormedType context type => by
      simp only [encodeReferenceCoinductiveJudgment, decodeReferenceCoinductiveJudgment, contextCode]
      rw [decode_encode_referenceCoinductive_context context, decode_encode_referenceCoinductive_type type]
  | .wellFormedPolynomial context code => by
      simp only [encodeReferenceCoinductiveJudgment, decodeReferenceCoinductiveJudgment, contextCode]
      rw [decode_encode_referenceCoinductive_context context,
        decode_encode_referenceCoinductive_polynomial code]
  | .hasType context term type => by
      simp only [encodeReferenceCoinductiveJudgment, decodeReferenceCoinductiveJudgment, contextCode]
      rw [decode_encode_referenceCoinductive_context context, decode_encode_referenceCoinductive_term term,
        decode_encode_referenceCoinductive_type type]
  | .equalType context left right => by
      simp only [encodeReferenceCoinductiveJudgment, decodeReferenceCoinductiveJudgment, contextCode]
      rw [decode_encode_referenceCoinductive_context context, decode_encode_referenceCoinductive_type left,
        decode_encode_referenceCoinductive_type right]
  | .equalTerm context left right type => by
      simp only [encodeReferenceCoinductiveJudgment, decodeReferenceCoinductiveJudgment, contextCode]
      rw [decode_encode_referenceCoinductive_context context, decode_encode_referenceCoinductive_term left,
        decode_encode_referenceCoinductive_term right, decode_encode_referenceCoinductive_type type]

theorem encodeReferenceCoinductiveJudgment_injective  {signature : ReferenceCoinductiveSignature} :
    Function.Injective (encodeReferenceCoinductiveJudgment (signature := signature)) := by
  intro left right exact
  have decoded := congrArg (decodeReferenceCoinductiveJudgment signature) exact
  rw [decode_encode_referenceCoinductive_judgment left,
    decode_encode_referenceCoinductive_judgment right] at decoded
  exact Option.some.inj decoded

def referenceCoinductiveJudgmentEquality  {signature : ReferenceCoinductiveSignature}
    (left right : ReferenceCoinductiveJudgment signature) : Decidable (left = right) :=
  match decEq (encodeReferenceCoinductiveJudgment left) (encodeReferenceCoinductiveJudgment right) with
  | isTrue exact => isTrue (encodeReferenceCoinductiveJudgment_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeReferenceCoinductiveJudgment exact))

end ReconstructiveCoinductive
end Reference
end ConstitutiveCircularity

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveSyntaxCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.instDecidableEqReferenceCoinductiveSyntaxCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.instDecidableEqReferenceCoinductiveArgumentCodeList
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeReferenceCoinductiveType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeReferenceCoinductiveTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeReferenceCoinductiveRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeReferenceCoinductivePolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decodeReferenceCoinductiveType
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decodeReferenceCoinductiveTerm
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decodeReferenceCoinductiveRelationArguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decodeReferenceCoinductivePolynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decode_encode_referenceCoinductive_type
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decode_encode_referenceCoinductive_term
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decode_encode_referenceCoinductive_relation_arguments
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decode_encode_referenceCoinductive_polynomial
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveContextCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.instDecidableEqReferenceCoinductiveContextCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeReferenceCoinductiveContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decodeReferenceCoinductiveContext
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decode_encode_referenceCoinductive_context
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.ReferenceCoinductiveJudgmentCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.instDecidableEqReferenceCoinductiveJudgmentCode
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeReferenceCoinductiveJudgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decodeReferenceCoinductiveJudgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.decode_encode_referenceCoinductive_judgment
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.encodeReferenceCoinductiveJudgment_injective
#print axioms ConstitutiveCircularity.Reference.ReconstructiveCoinductive.referenceCoinductiveJudgmentEquality
/- AXIOM_AUDIT_END -/
