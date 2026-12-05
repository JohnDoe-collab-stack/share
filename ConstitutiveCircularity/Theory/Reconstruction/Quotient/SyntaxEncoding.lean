import ConstitutiveCircularity.Theory.Reconstruction.Quotient.RuleCode

/-!
# Constructive codes for `K1q` syntax and judgments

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
  inductive K1qSyntaxCode : Type
  | typeEmpty
  | typeUnit
  | typePi : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | typeSigma : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | typeSum : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | typeIdentity : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode
  | typeRelation : Nat → K1qArgumentCodeList →
      K1qSyntaxCode
  | typeW : K1qSyntaxCode → K1qSyntaxCode
  | typeQuotient : Nat → K1qSyntaxCode
  | termVariable : Nat → K1qSyntaxCode
  | termEmptyElim : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termUnit
  | termUnitElim : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode
  | termAbstraction : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termApplication : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termPair : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termFirst : K1qSyntaxCode → K1qSyntaxCode
  | termSecond : K1qSyntaxCode → K1qSyntaxCode
  | termLeft : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termRight : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termSumElim : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode → K1qSyntaxCode
  | termRefl : K1qSyntaxCode → K1qSyntaxCode
  | termIdentityElim : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termWSup : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termPolynomialMap : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termWRec : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode → K1qSyntaxCode
  | termQuotientClass : Nat → K1qSyntaxCode → K1qSyntaxCode
  | termQuotientLift : Nat → K1qSyntaxCode → K1qSyntaxCode
  | termQuotientRead : Nat → K1qSyntaxCode → K1qSyntaxCode
  | termQuotientElim : Nat → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | termQuotientRelated : Nat → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode → K1qSyntaxCode
  | polynomialConstant : K1qSyntaxCode → K1qSyntaxCode
  | polynomialRecursive
  | polynomialSum : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  | polynomialProduct : K1qSyntaxCode → K1qSyntaxCode → K1qSyntaxCode
  deriving DecidableEq

  inductive K1qArgumentCodeList : Type
    | nil
    | cons : K1qSyntaxCode → K1qSyntaxCode → K1qArgumentCodeList →
        K1qArgumentCodeList
    deriving DecidableEq
end

mutual
  def encodeK1qType {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat} :
      K1qRawType signature scope → K1qSyntaxCode
    | .empty => .typeEmpty
    | .unit => .typeUnit
    | .pi domain codomain =>
        .typePi (encodeK1qType domain) (encodeK1qType codomain)
    | .sigma domain codomain =>
        .typeSigma (encodeK1qType domain) (encodeK1qType codomain)
    | .sum left right => .typeSum (encodeK1qType left) (encodeK1qType right)
    | .identity type left right =>
        .typeIdentity (encodeK1qType type) (encodeK1qTerm left)
          (encodeK1qTerm right)
    | .relation symbol arguments =>
        .typeRelation symbol.val (encodeK1qRelationArguments arguments)
    | .w code => .typeW (encodeK1qPolynomial code)
    | .quotient symbol => .typeQuotient symbol.val

  def encodeK1qTerm {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat} :
      K1qRawTerm signature scope → K1qSyntaxCode
    | .variable index => .termVariable index.val
    | .emptyElim result absurd =>
        .termEmptyElim (encodeK1qType result) (encodeK1qTerm absurd)
    | .unitIntro => .termUnit
    | .unitElim result case scrutinee =>
        .termUnitElim (encodeK1qType result) (encodeK1qTerm case)
          (encodeK1qTerm scrutinee)
    | .abstraction domain body =>
        .termAbstraction (encodeK1qType domain) (encodeK1qTerm body)
    | .application function argument =>
        .termApplication (encodeK1qTerm function) (encodeK1qTerm argument)
    | .pair first second =>
        .termPair (encodeK1qTerm first) (encodeK1qTerm second)
    | .first pair => .termFirst (encodeK1qTerm pair)
    | .second pair => .termSecond (encodeK1qTerm pair)
    | .left right value =>
        .termLeft (encodeK1qType right) (encodeK1qTerm value)
    | .right left value =>
        .termRight (encodeK1qType left) (encodeK1qTerm value)
    | .sumElim result scrutinee leftCase rightCase =>
        .termSumElim (encodeK1qType result) (encodeK1qTerm scrutinee)
          (encodeK1qTerm leftCase) (encodeK1qTerm rightCase)
    | .refl value => .termRefl (encodeK1qTerm value)
    | .identityElim motive reflexiveCase left right proof =>
        .termIdentityElim (encodeK1qType motive)
          (encodeK1qTerm reflexiveCase) (encodeK1qTerm left)
          (encodeK1qTerm right) (encodeK1qTerm proof)
    | .wSup code layer =>
        .termWSup (encodeK1qPolynomial code) (encodeK1qTerm layer)
    | .polynomialMap code source target function layer =>
        .termPolynomialMap (encodeK1qPolynomial code) (encodeK1qType source)
          (encodeK1qType target) (encodeK1qTerm function) (encodeK1qTerm layer)
    | .wRec code result step tree =>
        .termWRec (encodeK1qPolynomial code) (encodeK1qType result)
          (encodeK1qTerm step) (encodeK1qTerm tree)
    | .quotientClass symbol source =>
        .termQuotientClass symbol.val (encodeK1qTerm source)
    | .quotientLift symbol normal =>
        .termQuotientLift symbol.val (encodeK1qTerm normal)
    | .quotientRead symbol quotient =>
        .termQuotientRead symbol.val (encodeK1qTerm quotient)
    | .quotientElim symbol result map respects quotient =>
        .termQuotientElim symbol.val (encodeK1qType result)
          (encodeK1qTerm map) (encodeK1qTerm respects)
          (encodeK1qTerm quotient)
    | .quotientRelated symbol left right witness =>
        .termQuotientRelated symbol.val (encodeK1qTerm left)
          (encodeK1qTerm right) (encodeK1qTerm witness)

  def encodeK1qRelationArguments
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope arity : Nat} :
      K1qRelationArguments signature scope arity → K1qArgumentCodeList
    | .nil => .nil
    | .cons domain term tail =>
        .cons (encodeK1qType domain) (encodeK1qTerm term)
          (encodeK1qRelationArguments tail)

  def encodeK1qPolynomial
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat} :
      K1qPolynomialCode signature scope → K1qSyntaxCode
    | .constant type => .polynomialConstant (encodeK1qType type)
    | .recursive => .polynomialRecursive
    | .sum left right =>
        .polynomialSum (encodeK1qPolynomial left) (encodeK1qPolynomial right)
    | .product domain body =>
        .polynomialProduct (encodeK1qType domain) (encodeK1qPolynomial body)
end

def k1qFinOfNat? (bound value : Nat) : Option (Fin bound) :=
  if inside : value < bound then some ⟨value, inside⟩ else none

theorem k1qFinOfNat?_exact {bound : Nat} (value : Fin bound) :
    k1qFinOfNat? bound value.val = some value := by
  unfold k1qFinOfNat?
  rw [dif_pos value.isLt]

mutual
  def decodeK1qType {base : ReconstructibleTheory}
      (signature : K1qSignature base) (scope : Nat)
      (code : K1qSyntaxCode) : Option (K1qRawType signature scope) :=
    match code with
    | .typeEmpty => some .empty
    | .typeUnit => some .unit
    | .typePi domainCode codomainCode =>
        match decodeK1qType signature scope domainCode with
        | some domain =>
            match decodeK1qType signature (scope + 1) codomainCode with
            | some codomain => some (.pi domain codomain)
            | none => none
        | none => none
    | .typeSigma domainCode codomainCode =>
        match decodeK1qType signature scope domainCode with
        | some domain =>
            match decodeK1qType signature (scope + 1) codomainCode with
            | some codomain => some (.sigma domain codomain)
            | none => none
        | none => none
    | .typeSum leftCode rightCode =>
        match decodeK1qType signature scope leftCode with
        | some left =>
            match decodeK1qType signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .typeIdentity typeCode leftCode rightCode =>
        match decodeK1qType signature scope typeCode with
        | some type =>
            match decodeK1qTerm signature scope leftCode with
            | some left =>
                match decodeK1qTerm signature scope rightCode with
                | some right => some (.identity type left right)
                | none => none
            | none => none
        | none => none
    | .typeRelation symbolCode argumentCodes =>
        match k1qFinOfNat? base.signature.relationCount symbolCode with
        | some symbol =>
            match decodeK1qRelationArguments signature scope
                (base.signature.relationArity symbol) argumentCodes with
            | some arguments => some (.relation symbol arguments)
            | none => none
        | none => none
    | .typeW polynomialCode =>
        match decodeK1qPolynomial signature scope polynomialCode with
        | some code => some (.w code)
        | none => none
    | .typeQuotient symbolCode =>
        match k1qFinOfNat? signature.presentationCount symbolCode with
        | some symbol => some (.quotient symbol)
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
    | .termQuotientClass _ _
    | .termQuotientLift _ _
    | .termQuotientRead _ _
    | .termQuotientElim _ _ _ _ _
    | .termQuotientRelated _ _ _ _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _ => none

  def decodeK1qTerm {base : ReconstructibleTheory}
      (signature : K1qSignature base) (scope : Nat)
      (code : K1qSyntaxCode) : Option (K1qRawTerm signature scope) :=
    match code with
    | .termVariable indexCode =>
        match k1qFinOfNat? scope indexCode with
        | some index => some (.variable index)
        | none => none
    | .termEmptyElim resultCode absurdCode =>
        match decodeK1qType signature scope resultCode with
        | some result =>
            match decodeK1qTerm signature scope absurdCode with
            | some absurd => some (.emptyElim result absurd)
            | none => none
        | none => none
    | .termUnit => some .unitIntro
    | .termUnitElim resultCode caseCode scrutineeCode =>
        match decodeK1qType signature scope resultCode with
        | some result =>
            match decodeK1qTerm signature scope caseCode with
            | some case =>
                match decodeK1qTerm signature scope scrutineeCode with
                | some scrutinee => some (.unitElim result case scrutinee)
                | none => none
            | none => none
        | none => none
    | .termAbstraction domainCode bodyCode =>
        match decodeK1qType signature scope domainCode with
        | some domain =>
            match decodeK1qTerm signature (scope + 1) bodyCode with
            | some body => some (.abstraction domain body)
            | none => none
        | none => none
    | .termApplication functionCode argumentCode =>
        match decodeK1qTerm signature scope functionCode with
        | some function =>
            match decodeK1qTerm signature scope argumentCode with
            | some argument => some (.application function argument)
            | none => none
        | none => none
    | .termPair firstCode secondCode =>
        match decodeK1qTerm signature scope firstCode with
        | some first =>
            match decodeK1qTerm signature scope secondCode with
            | some second => some (.pair first second)
            | none => none
        | none => none
    | .termFirst pairCode =>
        match decodeK1qTerm signature scope pairCode with
        | some pair => some (.first pair)
        | none => none
    | .termSecond pairCode =>
        match decodeK1qTerm signature scope pairCode with
        | some pair => some (.second pair)
        | none => none
    | .termLeft rightCode valueCode =>
        match decodeK1qType signature scope rightCode with
        | some right =>
            match decodeK1qTerm signature scope valueCode with
            | some value => some (.left right value)
            | none => none
        | none => none
    | .termRight leftCode valueCode =>
        match decodeK1qType signature scope leftCode with
        | some left =>
            match decodeK1qTerm signature scope valueCode with
            | some value => some (.right left value)
            | none => none
        | none => none
    | .termSumElim resultCode scrutineeCode leftCode rightCode =>
        match decodeK1qType signature scope resultCode with
        | some result =>
            match decodeK1qTerm signature scope scrutineeCode with
            | some scrutinee =>
                match decodeK1qTerm signature (scope + 1) leftCode with
                | some leftCase =>
                    match decodeK1qTerm signature (scope + 1) rightCode with
                    | some rightCase =>
                        some (.sumElim result scrutinee leftCase rightCase)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termRefl valueCode =>
        match decodeK1qTerm signature scope valueCode with
        | some value => some (.refl value)
        | none => none
    | .termIdentityElim motiveCode reflexiveCode leftCode rightCode proofCode =>
        match decodeK1qType signature (scope + 2) motiveCode with
        | some motive =>
            match decodeK1qTerm signature scope reflexiveCode with
            | some reflexiveCase =>
                match decodeK1qTerm signature scope leftCode with
                | some left =>
                    match decodeK1qTerm signature scope rightCode with
                    | some right =>
                        match decodeK1qTerm signature scope proofCode with
                        | some proof =>
                            some (.identityElim motive reflexiveCase
                              left right proof)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWSup code layerCode =>
        match decodeK1qPolynomial signature scope code with
        | some polynomial =>
            match decodeK1qTerm signature scope layerCode with
            | some layer => some (.wSup polynomial layer)
            | none => none
        | none => none
    | .termPolynomialMap code sourceCode targetCode functionCode layerCode =>
        match decodeK1qPolynomial signature scope code with
        | some polynomial =>
            match decodeK1qType signature scope sourceCode with
            | some source =>
                match decodeK1qType signature scope targetCode with
                | some target =>
                    match decodeK1qTerm signature scope functionCode with
                    | some function =>
                        match decodeK1qTerm signature scope layerCode with
                        | some layer =>
                            some (.polynomialMap polynomial source target
                              function layer)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termWRec code resultCode stepCode treeCode =>
        match decodeK1qPolynomial signature scope code with
        | some polynomial =>
            match decodeK1qType signature scope resultCode with
            | some result =>
                match decodeK1qTerm signature scope stepCode with
                | some step =>
                    match decodeK1qTerm signature scope treeCode with
                    | some tree => some (.wRec polynomial result step tree)
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termQuotientClass symbolCode sourceCode =>
        match k1qFinOfNat? signature.presentationCount symbolCode with
        | some symbol =>
            match decodeK1qTerm signature scope sourceCode with
            | some source => some (.quotientClass symbol source)
            | none => none
        | none => none
    | .termQuotientLift symbolCode normalCode =>
        match k1qFinOfNat? signature.presentationCount symbolCode with
        | some symbol =>
            match decodeK1qTerm signature scope normalCode with
            | some normal => some (.quotientLift symbol normal)
            | none => none
        | none => none
    | .termQuotientRead symbolCode quotientCode =>
        match k1qFinOfNat? signature.presentationCount symbolCode with
        | some symbol =>
            match decodeK1qTerm signature scope quotientCode with
            | some quotient => some (.quotientRead symbol quotient)
            | none => none
        | none => none
    | .termQuotientElim symbolCode resultCode mapCode respectsCode
        quotientCode =>
        match k1qFinOfNat? signature.presentationCount symbolCode with
        | some symbol =>
            match decodeK1qType signature scope resultCode with
            | some result =>
                match decodeK1qTerm signature scope mapCode with
                | some map =>
                    match decodeK1qTerm signature scope respectsCode with
                    | some respects =>
                        match decodeK1qTerm signature scope quotientCode with
                        | some quotient =>
                            some (.quotientElim symbol result map respects
                              quotient)
                        | none => none
                    | none => none
                | none => none
            | none => none
        | none => none
    | .termQuotientRelated symbolCode leftCode rightCode witnessCode =>
        match k1qFinOfNat? signature.presentationCount symbolCode with
        | some symbol =>
            match decodeK1qTerm signature scope leftCode with
            | some left =>
                match decodeK1qTerm signature scope rightCode with
                | some right =>
                    match decodeK1qTerm signature scope witnessCode with
                    | some witness =>
                        some (.quotientRelated symbol left right witness)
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
    | .typeQuotient _
    | .polynomialConstant _
    | .polynomialRecursive
    | .polynomialSum _ _
    | .polynomialProduct _ _ => none

  def decodeK1qRelationArguments
      {base : ReconstructibleTheory}
      (signature : K1qSignature base) (scope arity : Nat)
      (codes : K1qArgumentCodeList) :
      Option (K1qRelationArguments signature scope arity) :=
    match arity, codes with
    | 0, .nil => some .nil
    | arity + 1, .cons domainCode termCode tailCodes =>
        match decodeK1qType signature scope domainCode with
        | some domain =>
            match decodeK1qTerm signature scope termCode with
            | some term =>
                match decodeK1qRelationArguments signature scope arity
                    tailCodes with
                | some tail => some (.cons domain term tail)
                | none => none
            | none => none
        | none => none
    | 0, .cons _ _ _ => none
    | _ + 1, .nil => none

  def decodeK1qPolynomial {base : ReconstructibleTheory}
      (signature : K1qSignature base) (scope : Nat)
      (code : K1qSyntaxCode) : Option (K1qPolynomialCode signature scope) :=
    match code with
    | .polynomialConstant typeCode =>
        match decodeK1qType signature scope typeCode with
        | some type => some (.constant type)
        | none => none
    | .polynomialRecursive => some .recursive
    | .polynomialSum leftCode rightCode =>
        match decodeK1qPolynomial signature scope leftCode with
        | some left =>
            match decodeK1qPolynomial signature scope rightCode with
            | some right => some (.sum left right)
            | none => none
        | none => none
    | .polynomialProduct domainCode bodyCode =>
        match decodeK1qType signature scope domainCode with
        | some domain =>
            match decodeK1qPolynomial signature (scope + 1) bodyCode with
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
    | .typeQuotient _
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
    | .termQuotientClass _ _
    | .termQuotientLift _ _
    | .termQuotientRead _ _
    | .termQuotientElim _ _ _ _ _
    | .termQuotientRelated _ _ _ _ => none
end

set_option linter.defProp false in
mutual
  def decode_encode_k1q_type
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
      (type : K1qRawType signature scope) :
      decodeK1qType signature scope (encodeK1qType type) = some type :=
    match type with
    | .empty => rfl
    | .unit => rfl
    | .pi domain codomain => by
        simp only [encodeK1qType, decodeK1qType]
        rw [decode_encode_k1q_type domain, decode_encode_k1q_type codomain]
    | .sigma domain codomain => by
        simp only [encodeK1qType, decodeK1qType]
        rw [decode_encode_k1q_type domain, decode_encode_k1q_type codomain]
    | .sum left right => by
        simp only [encodeK1qType, decodeK1qType]
        rw [decode_encode_k1q_type left, decode_encode_k1q_type right]
    | .identity type left right => by
        simp only [encodeK1qType, decodeK1qType]
        rw [decode_encode_k1q_type type, decode_encode_k1q_term left,
          decode_encode_k1q_term right]
    | .relation symbol arguments => by
        simp only [encodeK1qType, decodeK1qType]
        rw [k1qFinOfNat?_exact]
        simp only
        rw [decode_encode_k1q_relation_arguments arguments]
    | .w code => by
        simp only [encodeK1qType, decodeK1qType]
        rw [decode_encode_k1q_polynomial code]
    | .quotient symbol => by
        simp only [encodeK1qType, decodeK1qType]
        rw [k1qFinOfNat?_exact]

  def decode_encode_k1q_term
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
      (term : K1qRawTerm signature scope) :
      decodeK1qTerm signature scope (encodeK1qTerm term) = some term :=
    match term with
    | .variable index => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [k1qFinOfNat?_exact]
    | .emptyElim result absurd => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_type result, decode_encode_k1q_term absurd]
    | .unitIntro => rfl
    | .unitElim result case scrutinee => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_type result, decode_encode_k1q_term case,
          decode_encode_k1q_term scrutinee]
    | .abstraction domain body => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_type domain, decode_encode_k1q_term body]
    | .application function argument => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_term function,
          decode_encode_k1q_term argument]
    | .pair first second => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_term first, decode_encode_k1q_term second]
    | .first pair => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_term pair]
    | .second pair => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_term pair]
    | .left right value => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_type right, decode_encode_k1q_term value]
    | .right left value => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_type left, decode_encode_k1q_term value]
    | .sumElim result scrutinee leftCase rightCase => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_type result, decode_encode_k1q_term scrutinee,
          decode_encode_k1q_term leftCase,
          decode_encode_k1q_term rightCase]
    | .refl value => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_term value]
    | .identityElim motive reflexiveCase left right proof => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_type motive,
          decode_encode_k1q_term reflexiveCase,
          decode_encode_k1q_term left, decode_encode_k1q_term right,
          decode_encode_k1q_term proof]
    | .wSup code layer => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_polynomial code,
          decode_encode_k1q_term layer]
    | .polynomialMap code source target function layer => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_polynomial code,
          decode_encode_k1q_type source, decode_encode_k1q_type target,
          decode_encode_k1q_term function, decode_encode_k1q_term layer]
    | .wRec code result step tree => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [decode_encode_k1q_polynomial code,
          decode_encode_k1q_type result, decode_encode_k1q_term step,
          decode_encode_k1q_term tree]
    | .quotientClass symbol source => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [k1qFinOfNat?_exact, decode_encode_k1q_term source]
    | .quotientLift symbol normal => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [k1qFinOfNat?_exact, decode_encode_k1q_term normal]
    | .quotientRead symbol quotient => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [k1qFinOfNat?_exact, decode_encode_k1q_term quotient]
    | .quotientElim symbol result map respects quotient => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [k1qFinOfNat?_exact, decode_encode_k1q_type result,
          decode_encode_k1q_term map, decode_encode_k1q_term respects,
          decode_encode_k1q_term quotient]
    | .quotientRelated symbol left right witness => by
        simp only [encodeK1qTerm, decodeK1qTerm]
        rw [k1qFinOfNat?_exact, decode_encode_k1q_term left,
          decode_encode_k1q_term right, decode_encode_k1q_term witness]

  def decode_encode_k1q_relation_arguments
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope arity : Nat}
      (arguments : K1qRelationArguments signature scope arity) :
      decodeK1qRelationArguments signature scope arity
          (encodeK1qRelationArguments arguments) = some arguments :=
    match arguments with
    | .nil => rfl
    | .cons domain term tail => by
        simp only [encodeK1qRelationArguments, decodeK1qRelationArguments]
        rw [decode_encode_k1q_type domain, decode_encode_k1q_term term,
          decode_encode_k1q_relation_arguments tail]

  def decode_encode_k1q_polynomial
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
      (code : K1qPolynomialCode signature scope) :
      decodeK1qPolynomial signature scope (encodeK1qPolynomial code) =
        some code :=
    match code with
    | .constant type => by
        simp only [encodeK1qPolynomial, decodeK1qPolynomial]
        rw [decode_encode_k1q_type type]
    | .recursive => rfl
    | .sum left right => by
        simp only [encodeK1qPolynomial, decodeK1qPolynomial]
        rw [decode_encode_k1q_polynomial left,
          decode_encode_k1q_polynomial right]
    | .product domain body => by
        simp only [encodeK1qPolynomial, decodeK1qPolynomial]
        rw [decode_encode_k1q_type domain,
          decode_encode_k1q_polynomial body]
end

structure K1qContextCode : Type where
  scope : Nat
  entries : List K1qSyntaxCode
  deriving DecidableEq

def encodeK1qContext {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat} :
    K1qContext signature scope → List K1qSyntaxCode
  | .empty => []
  | .extend initial type => encodeK1qType type :: encodeK1qContext initial

def decodeK1qContext {base : ReconstructibleTheory}
    (signature : K1qSignature base) :
    (scope : Nat) → List K1qSyntaxCode → Option (K1qContext signature scope)
  | 0, [] => some .empty
  | scope + 1, typeCode :: initialCodes =>
      match decodeK1qType signature scope typeCode with
      | some type =>
          match decodeK1qContext signature scope initialCodes with
          | some initial => some (.extend initial type)
          | none => none
      | none => none
  | 0, _ :: _ => none
  | _ + 1, [] => none

set_option linter.defProp false in
def decode_encode_k1q_context
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (context : K1qContext signature scope) :
    decodeK1qContext signature scope (encodeK1qContext context) =
      some context :=
  match context with
  | .empty => rfl
  | .extend initial type => by
      simp only [encodeK1qContext, decodeK1qContext]
      rw [decode_encode_k1q_type type]
      rw [decode_encode_k1q_context initial]

inductive K1qJudgmentCode : Type
  | wellFormedContext : K1qContextCode → K1qJudgmentCode
  | wellFormedType : K1qContextCode → K1qSyntaxCode → K1qJudgmentCode
  | wellFormedPolynomial : K1qContextCode → K1qSyntaxCode → K1qJudgmentCode
  | hasType : K1qContextCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qJudgmentCode
  | equalType : K1qContextCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qJudgmentCode
  | equalTerm : K1qContextCode → K1qSyntaxCode → K1qSyntaxCode →
      K1qSyntaxCode → K1qJudgmentCode
  deriving DecidableEq

private def contextCode {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (context : K1qContext signature scope) : K1qContextCode :=
  ⟨scope, encodeK1qContext context⟩

def encodeK1qJudgment {base : ReconstructibleTheory} {signature : K1qSignature base} :
    K1qJudgment signature → K1qJudgmentCode
  | .wellFormedContext context => .wellFormedContext (contextCode context)
  | .wellFormedType context type =>
      .wellFormedType (contextCode context) (encodeK1qType type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (contextCode context) (encodeK1qPolynomial code)
  | .hasType context term type =>
      .hasType (contextCode context) (encodeK1qTerm term) (encodeK1qType type)
  | .equalType context left right =>
      .equalType (contextCode context) (encodeK1qType left)
        (encodeK1qType right)
  | .equalTerm context left right type =>
      .equalTerm (contextCode context) (encodeK1qTerm left)
        (encodeK1qTerm right) (encodeK1qType type)

def decodeK1qJudgment {base : ReconstructibleTheory}
    (signature : K1qSignature base) :
    K1qJudgmentCode → Option (K1qJudgment signature)
  | .wellFormedContext ⟨scope, entries⟩ =>
      match decodeK1qContext signature scope entries with
      | some context => some (.wellFormedContext context)
      | none => none
  | .wellFormedType ⟨scope, entries⟩ typeCode =>
      match decodeK1qContext signature scope entries with
      | some context =>
          match decodeK1qType signature scope typeCode with
          | some type => some (.wellFormedType context type)
          | none => none
      | none => none
  | .wellFormedPolynomial ⟨scope, entries⟩ polynomialCode =>
      match decodeK1qContext signature scope entries with
      | some context =>
          match decodeK1qPolynomial signature scope polynomialCode with
          | some code => some (.wellFormedPolynomial context code)
          | none => none
      | none => none
  | .hasType ⟨scope, entries⟩ termCode typeCode =>
      match decodeK1qContext signature scope entries with
      | some context =>
          match decodeK1qTerm signature scope termCode with
          | some term =>
              match decodeK1qType signature scope typeCode with
              | some type => some (.hasType context term type)
              | none => none
          | none => none
      | none => none
  | .equalType ⟨scope, entries⟩ leftCode rightCode =>
      match decodeK1qContext signature scope entries with
      | some context =>
          match decodeK1qType signature scope leftCode with
          | some left =>
              match decodeK1qType signature scope rightCode with
              | some right => some (.equalType context left right)
              | none => none
          | none => none
      | none => none
  | .equalTerm ⟨scope, entries⟩ leftCode rightCode typeCode =>
      match decodeK1qContext signature scope entries with
      | some context =>
          match decodeK1qTerm signature scope leftCode with
          | some left =>
              match decodeK1qTerm signature scope rightCode with
              | some right =>
                  match decodeK1qType signature scope typeCode with
                  | some type => some (.equalTerm context left right type)
                  | none => none
              | none => none
          | none => none
      | none => none

set_option linter.defProp false in
def decode_encode_k1q_judgment {base : ReconstructibleTheory} {signature : K1qSignature base}
    (judgment : K1qJudgment signature) :
    decodeK1qJudgment signature (encodeK1qJudgment judgment) =
      some judgment :=
  match judgment with
  | .wellFormedContext context => by
      simp only [encodeK1qJudgment, decodeK1qJudgment, contextCode]
      rw [decode_encode_k1q_context context]
  | .wellFormedType context type => by
      simp only [encodeK1qJudgment, decodeK1qJudgment, contextCode]
      rw [decode_encode_k1q_context context, decode_encode_k1q_type type]
  | .wellFormedPolynomial context code => by
      simp only [encodeK1qJudgment, decodeK1qJudgment, contextCode]
      rw [decode_encode_k1q_context context,
        decode_encode_k1q_polynomial code]
  | .hasType context term type => by
      simp only [encodeK1qJudgment, decodeK1qJudgment, contextCode]
      rw [decode_encode_k1q_context context, decode_encode_k1q_term term,
        decode_encode_k1q_type type]
  | .equalType context left right => by
      simp only [encodeK1qJudgment, decodeK1qJudgment, contextCode]
      rw [decode_encode_k1q_context context, decode_encode_k1q_type left,
        decode_encode_k1q_type right]
  | .equalTerm context left right type => by
      simp only [encodeK1qJudgment, decodeK1qJudgment, contextCode]
      rw [decode_encode_k1q_context context, decode_encode_k1q_term left,
        decode_encode_k1q_term right, decode_encode_k1q_type type]

theorem encodeK1qJudgment_injective {base : ReconstructibleTheory} {signature : K1qSignature base} :
    Function.Injective (@encodeK1qJudgment base signature) := by
  intro left right exact
  have decoded := congrArg (decodeK1qJudgment signature) exact
  rw [decode_encode_k1q_judgment left,
    decode_encode_k1q_judgment right] at decoded
  exact Option.some.inj decoded

def k1qJudgmentEquality {base : ReconstructibleTheory} {signature : K1qSignature base}
    (left right : K1qJudgment signature) : Decidable (left = right) :=
  match decEq (encodeK1qJudgment left) (encodeK1qJudgment right) with
  | isTrue exact => isTrue (encodeK1qJudgment_injective exact)
  | isFalse different => isFalse (fun exact =>
      different (congrArg encodeK1qJudgment exact))

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1qSyntaxCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1qArgumentCodeList
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1q_type
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1q_term
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1q_relation_arguments
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1q_polynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1qContextCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1q_context
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.instDecidableEqK1qJudgmentCode
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decodeK1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.decode_encode_k1q_judgment
#print axioms ConstitutiveSearch.TheoryReconstruction.encodeK1qJudgment_injective
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qJudgmentEquality
/- AXIOM_AUDIT_END -/
