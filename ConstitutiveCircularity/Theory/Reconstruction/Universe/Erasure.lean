import ConstitutiveCircularity.Theory.Reconstruction.StructuralLaws
import ConstitutiveCircularity.Theory.Reconstruction.StructuralNaturality
import ConstitutiveCircularity.Theory.Reconstruction.Universe.BaseRuleEmbedding

/-!
# Total erasure of the canonical Tarski fragment

Every canonical code is decoded structurally into the reconstructible base
grammar.  Universes and codes for lower universes erase to `Unit`; quotation
erases to its canonical inhabitant.  The construction is total precisely
because `El` accepts canonical codes rather than arbitrary terms.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

universe u

private theorem twoArgumentExact
    {First Second Result : Type}
    (function : First → Second → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond) :
    function leftFirst leftSecond = function rightFirst rightSecond := by
  cases firstExact
  cases secondExact
  rfl

private theorem threeArgumentExact
    {First Second Third Result : Type}
    (function : First → Second → Third → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    {leftThird rightThird : Third}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond)
    (thirdExact : leftThird = rightThird) :
    function leftFirst leftSecond leftThird =
      function rightFirst rightSecond rightThird := by
  cases firstExact
  cases secondExact
  cases thirdExact
  rfl

private theorem fourArgumentExact
    {First Second Third Fourth Result : Type}
    (function : First → Second → Third → Fourth → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    {leftThird rightThird : Third} {leftFourth rightFourth : Fourth}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond)
    (thirdExact : leftThird = rightThird)
    (fourthExact : leftFourth = rightFourth) :
    function leftFirst leftSecond leftThird leftFourth =
      function rightFirst rightSecond rightThird rightFourth := by
  cases firstExact
  cases secondExact
  cases thirdExact
  cases fourthExact
  rfl

private theorem fiveArgumentExact
    {First Second Third Fourth Fifth Result : Type}
    (function : First → Second → Third → Fourth → Fifth → Result)
    {leftFirst rightFirst : First} {leftSecond rightSecond : Second}
    {leftThird rightThird : Third} {leftFourth rightFourth : Fourth}
    {leftFifth rightFifth : Fifth}
    (firstExact : leftFirst = rightFirst)
    (secondExact : leftSecond = rightSecond)
    (thirdExact : leftThird = rightThird)
    (fourthExact : leftFourth = rightFourth)
    (fifthExact : leftFifth = rightFifth) :
    function leftFirst leftSecond leftThird leftFourth leftFifth =
      function rightFirst rightSecond rightThird rightFourth rightFifth := by
  cases firstExact
  cases secondExact
  cases thirdExact
  cases fourthExact
  cases fifthExact
  rfl

mutual
  /-- Decode an extended type into the base grammar. -/
  def eraseK1uType
      {base : ReconstructibleTheory} (signature : K1uSignature base) :
      {scope : Nat} → K1uRawType signature scope →
        K1pRawType base.signature scope
    | _, .empty => .empty
    | _, .unit => .unit
    | _, .pi domain codomain =>
        .pi (eraseK1uType signature domain) (eraseK1uType signature codomain)
    | _, .sigma domain codomain =>
        .sigma (eraseK1uType signature domain) (eraseK1uType signature codomain)
    | _, .sum left right =>
        .sum (eraseK1uType signature left) (eraseK1uType signature right)
    | _, .identity type left right =>
        .identity (eraseK1uType signature type)
          (eraseK1uTerm signature left) (eraseK1uTerm signature right)
    | _, .relation symbol arguments =>
        .relation symbol (eraseK1uRelationArguments signature arguments)
    | _, .w code => .w (eraseK1uPolynomial signature code)
    | _, .universe _ => .unit
    | _, .el code => eraseK1uCanonicalCode signature code

  /-- Decode an extended term into the base grammar. -/
  def eraseK1uTerm
      {base : ReconstructibleTheory} (signature : K1uSignature base) :
      {scope : Nat} → K1uRawTerm signature scope →
        K1pRawTerm base.signature scope
    | _, .variable index => .variable index
    | _, .emptyElim motive absurd =>
        .emptyElim (eraseK1uType signature motive)
          (eraseK1uTerm signature absurd)
    | _, .unitIntro => .unitIntro
    | _, .unitElim result case scrutinee =>
        .unitElim (eraseK1uType signature result)
          (eraseK1uTerm signature case) (eraseK1uTerm signature scrutinee)
    | _, .abstraction domain body =>
        .abstraction (eraseK1uType signature domain)
          (eraseK1uTerm signature body)
    | _, .application function argument =>
        .application (eraseK1uTerm signature function)
          (eraseK1uTerm signature argument)
    | _, .pair first second =>
        .pair (eraseK1uTerm signature first) (eraseK1uTerm signature second)
    | _, .first pair => .first (eraseK1uTerm signature pair)
    | _, .second pair => .second (eraseK1uTerm signature pair)
    | _, .left rightType value =>
        .left (eraseK1uType signature rightType) (eraseK1uTerm signature value)
    | _, .right leftType value =>
        .right (eraseK1uType signature leftType) (eraseK1uTerm signature value)
    | _, .sumElim result scrutinee leftCase rightCase =>
        .sumElim (eraseK1uType signature result)
          (eraseK1uTerm signature scrutinee)
          (eraseK1uTerm signature leftCase)
          (eraseK1uTerm signature rightCase)
    | _, .refl value => .refl (eraseK1uTerm signature value)
    | _, .identityElim motive reflexiveCase left right proof =>
        .identityElim (eraseK1uType signature motive)
          (eraseK1uTerm signature reflexiveCase)
          (eraseK1uTerm signature left) (eraseK1uTerm signature right)
          (eraseK1uTerm signature proof)
    | _, .wSup code layer =>
        .wSup (eraseK1uPolynomial signature code) (eraseK1uTerm signature layer)
    | _, .polynomialMap code source target function layer =>
        .polynomialMap (eraseK1uPolynomial signature code)
          (eraseK1uType signature source) (eraseK1uType signature target)
          (eraseK1uTerm signature function) (eraseK1uTerm signature layer)
    | _, .wRec code result step tree =>
        .wRec (eraseK1uPolynomial signature code)
          (eraseK1uType signature result) (eraseK1uTerm signature step)
          (eraseK1uTerm signature tree)
    | _, .quote _ => .unitIntro

  /-- Preserve exact relation arity and order during erasure. -/
  def eraseK1uRelationArguments
      {base : ReconstructibleTheory} (signature : K1uSignature base) :
      {scope arity : Nat} → K1uRelationArguments signature scope arity →
        K1pRelationArguments base.signature scope arity
    | _, _, .nil => .nil
    | _, _, .cons type term tail =>
        .cons (eraseK1uType signature type) (eraseK1uTerm signature term)
          (eraseK1uRelationArguments signature tail)

  /-- Decode a strictly positive polynomial. -/
  def eraseK1uPolynomial
      {base : ReconstructibleTheory} (signature : K1uSignature base) :
      {scope : Nat} → K1uPolynomialCode signature scope →
        K1pPolynomialCode base.signature scope
    | _, .constant type => .constant (eraseK1uType signature type)
    | _, .recursive => .recursive
    | _, .sum left right =>
        .sum (eraseK1uPolynomial signature left)
          (eraseK1uPolynomial signature right)
    | _, .product domain body =>
        .product (eraseK1uType signature domain)
          (eraseK1uPolynomial signature body)

  /-- Decode a canonical Tarski code structurally. -/
  def eraseK1uCanonicalCode
      {base : ReconstructibleTheory} (signature : K1uSignature base) :
      {scope : Nat} → {level : TowerLevel} →
        K1uCanonicalCode signature scope level →
          K1pRawType base.signature scope
    | _, _, .empty => .empty
    | _, _, .unit => .unit
    | _, _, .sum left right =>
        .sum (eraseK1uCanonicalCode signature left)
          (eraseK1uCanonicalCode signature right)
    | _, _, .pi domain codomain =>
        .pi (eraseK1uCanonicalCode signature domain)
          (eraseK1uCanonicalCode signature codomain)
    | _, _, .sigma domain codomain =>
        .sigma (eraseK1uCanonicalCode signature domain)
          (eraseK1uCanonicalCode signature codomain)
    | _, _, .identity domain left right =>
        .identity (eraseK1uCanonicalCode signature domain)
          (eraseK1uTerm signature left) (eraseK1uTerm signature right)
    | _, _, .lift _ code => eraseK1uCanonicalCode signature code
    | _, _, .lowerUniverse _ => .unit
end

set_option linter.defProp false in
mutual
  def eraseK1uType_rename
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat} (rho : K1uRenaming source target)
      (type : K1uRawType signature source) :
      eraseK1uType signature (type.rename rho) =
        (eraseK1uType signature type).rename rho :=
    match type with
    | .empty | .unit | .universe _ => rfl
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1uType_rename signature rho domain)
          (eraseK1uType_rename signature rho.lift codomain)
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1uType_rename signature rho domain)
          (eraseK1uType_rename signature rho.lift codomain)
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1uType_rename signature rho left)
          (eraseK1uType_rename signature rho right)
    | .identity type left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1uType_rename signature rho type)
          (eraseK1uTerm_rename signature rho left)
          (eraseK1uTerm_rename signature rho right)
    | .relation symbol arguments =>
        congrArg (K1pRawType.relation symbol)
          (eraseK1uRelationArguments_rename signature rho arguments)
    | .w code => congrArg K1pRawType.w
        (eraseK1uPolynomial_rename signature rho code)
    | .el code => eraseK1uCanonicalCode_rename signature rho code

  def eraseK1uTerm_rename
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat} (rho : K1uRenaming source target)
      (term : K1uRawTerm signature source) :
      eraseK1uTerm signature (term.rename rho) =
        (eraseK1uTerm signature term).rename rho :=
    match term with
    | .variable _ | .unitIntro | .quote _ => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1pRawTerm.emptyElim
          (eraseK1uType_rename signature rho motive)
          (eraseK1uTerm_rename signature rho absurd)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1pRawTerm.unitElim
          (eraseK1uType_rename signature rho result)
          (eraseK1uTerm_rename signature rho case)
          (eraseK1uTerm_rename signature rho scrutinee)
    | .abstraction domain body =>
        twoArgumentExact K1pRawTerm.abstraction
          (eraseK1uType_rename signature rho domain)
          (eraseK1uTerm_rename signature rho.lift body)
    | .application function argument =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1uTerm_rename signature rho function)
          (eraseK1uTerm_rename signature rho argument)
    | .pair first second =>
        twoArgumentExact K1pRawTerm.pair
          (eraseK1uTerm_rename signature rho first)
          (eraseK1uTerm_rename signature rho second)
    | .first pair => congrArg K1pRawTerm.first
        (eraseK1uTerm_rename signature rho pair)
    | .second pair => congrArg K1pRawTerm.second
        (eraseK1uTerm_rename signature rho pair)
    | .left rightType value =>
        twoArgumentExact K1pRawTerm.left
          (eraseK1uType_rename signature rho rightType)
          (eraseK1uTerm_rename signature rho value)
    | .right leftType value =>
        twoArgumentExact K1pRawTerm.right
          (eraseK1uType_rename signature rho leftType)
          (eraseK1uTerm_rename signature rho value)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1pRawTerm.sumElim
          (eraseK1uType_rename signature rho result)
          (eraseK1uTerm_rename signature rho scrutinee)
          (eraseK1uTerm_rename signature rho.lift leftCase)
          (eraseK1uTerm_rename signature rho.lift rightCase)
    | .refl value => congrArg K1pRawTerm.refl
        (eraseK1uTerm_rename signature rho value)
    | .identityElim motive reflexiveCase left right proof =>
        fiveArgumentExact K1pRawTerm.identityElim
          (eraseK1uType_rename signature rho.lift.lift motive)
          (eraseK1uTerm_rename signature rho reflexiveCase)
          (eraseK1uTerm_rename signature rho left)
          (eraseK1uTerm_rename signature rho right)
          (eraseK1uTerm_rename signature rho proof)
    | .wSup code layer =>
        twoArgumentExact K1pRawTerm.wSup
          (eraseK1uPolynomial_rename signature rho code)
          (eraseK1uTerm_rename signature rho layer)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1pRawTerm.polynomialMap
          (eraseK1uPolynomial_rename signature rho code)
          (eraseK1uType_rename signature rho sourceType)
          (eraseK1uType_rename signature rho targetType)
          (eraseK1uTerm_rename signature rho function)
          (eraseK1uTerm_rename signature rho layer)
    | .wRec code result step tree =>
        fourArgumentExact K1pRawTerm.wRec
          (eraseK1uPolynomial_rename signature rho code)
          (eraseK1uType_rename signature rho result)
          (eraseK1uTerm_rename signature rho step)
          (eraseK1uTerm_rename signature rho tree)

  def eraseK1uRelationArguments_rename
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target arity : Nat} (rho : K1uRenaming source target)
      (arguments : K1uRelationArguments signature source arity) :
      eraseK1uRelationArguments signature (arguments.rename rho) =
        (eraseK1uRelationArguments signature arguments).rename rho :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1pRelationArguments.cons
          (eraseK1uType_rename signature rho type)
          (eraseK1uTerm_rename signature rho term)
          (eraseK1uRelationArguments_rename signature rho tail)

  def eraseK1uPolynomial_rename
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat} (rho : K1uRenaming source target)
      (code : K1uPolynomialCode signature source) :
      eraseK1uPolynomial signature (code.rename rho) =
        (eraseK1uPolynomial signature code).rename rho :=
    match code with
    | .constant type => congrArg K1pPolynomialCode.constant
        (eraseK1uType_rename signature rho type)
    | .recursive => rfl
    | .sum left right =>
        twoArgumentExact K1pPolynomialCode.sum
          (eraseK1uPolynomial_rename signature rho left)
          (eraseK1uPolynomial_rename signature rho right)
    | .product domain body =>
        twoArgumentExact K1pPolynomialCode.product
          (eraseK1uType_rename signature rho domain)
          (eraseK1uPolynomial_rename signature rho.lift body)

  def eraseK1uCanonicalCode_rename
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat} {level : TowerLevel}
      (rho : K1uRenaming source target)
      (code : K1uCanonicalCode signature source level) :
      eraseK1uCanonicalCode signature (code.rename rho) =
        (eraseK1uCanonicalCode signature code).rename rho :=
    match code with
    | .empty | .unit | .lowerUniverse _ => rfl
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1uCanonicalCode_rename signature rho left)
          (eraseK1uCanonicalCode_rename signature rho right)
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1uCanonicalCode_rename signature rho domain)
          (eraseK1uCanonicalCode_rename signature rho.lift codomain)
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1uCanonicalCode_rename signature rho domain)
          (eraseK1uCanonicalCode_rename signature rho.lift codomain)
    | .identity domain left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1uCanonicalCode_rename signature rho domain)
          (eraseK1uTerm_rename signature rho left)
          (eraseK1uTerm_rename signature rho right)
    | .lift _ inner => eraseK1uCanonicalCode_rename signature rho inner
end

/-- Pointwise erasure of a simultaneous substitution. -/
def eraseK1uSubstitution
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {source target : Nat}
    (substitution : K1uSubstitution signature source target) :
    K1pSubstitution base.signature source target :=
  fun index => eraseK1uTerm signature (substitution index)

theorem eraseK1uSubstitution_lift
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {source target : Nat}
    (substitution : K1uSubstitution signature source target)
    (index : Fin (source + 1)) :
    eraseK1uSubstitution signature substitution.lift index =
      (eraseK1uSubstitution signature substitution).lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact eraseK1uTerm_rename signature (K1uRenaming.weaken target)
        (substitution ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

set_option linter.defProp false in
mutual
  def eraseK1uType_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat}
      (substitution : K1uSubstitution signature source target)
      (type : K1uRawType signature source) :
      eraseK1uType signature (type.substitute substitution) =
        (eraseK1uType signature type).substitute
          (eraseK1uSubstitution signature substitution) :=
    match type with
    | .empty | .unit | .universe _ => rfl
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1uType_substitute signature substitution domain)
          ((eraseK1uType_substitute signature substitution.lift codomain).trans
            ((eraseK1uType signature codomain).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1uType_substitute signature substitution domain)
          ((eraseK1uType_substitute signature substitution.lift codomain).trans
            ((eraseK1uType signature codomain).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1uType_substitute signature substitution left)
          (eraseK1uType_substitute signature substitution right)
    | .identity type left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1uType_substitute signature substitution type)
          (eraseK1uTerm_substitute signature substitution left)
          (eraseK1uTerm_substitute signature substitution right)
    | .relation symbol arguments =>
        congrArg (K1pRawType.relation symbol)
          (eraseK1uRelationArguments_substitute signature substitution arguments)
    | .w code => congrArg K1pRawType.w
        (eraseK1uPolynomial_substitute signature substitution code)
    | .el code =>
        eraseK1uCanonicalCode_substitute signature substitution code

  def eraseK1uTerm_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat}
      (substitution : K1uSubstitution signature source target)
      (term : K1uRawTerm signature source) :
      eraseK1uTerm signature (term.substitute substitution) =
        (eraseK1uTerm signature term).substitute
          (eraseK1uSubstitution signature substitution) :=
    match term with
    | .variable _ | .unitIntro | .quote _ => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1pRawTerm.emptyElim
          (eraseK1uType_substitute signature substitution motive)
          (eraseK1uTerm_substitute signature substitution absurd)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1pRawTerm.unitElim
          (eraseK1uType_substitute signature substitution result)
          (eraseK1uTerm_substitute signature substitution case)
          (eraseK1uTerm_substitute signature substitution scrutinee)
    | .abstraction domain body =>
        twoArgumentExact K1pRawTerm.abstraction
          (eraseK1uType_substitute signature substitution domain)
          ((eraseK1uTerm_substitute signature substitution.lift body).trans
            ((eraseK1uTerm signature body).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))
    | .application function argument =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1uTerm_substitute signature substitution function)
          (eraseK1uTerm_substitute signature substitution argument)
    | .pair first second =>
        twoArgumentExact K1pRawTerm.pair
          (eraseK1uTerm_substitute signature substitution first)
          (eraseK1uTerm_substitute signature substitution second)
    | .first pair => congrArg K1pRawTerm.first
        (eraseK1uTerm_substitute signature substitution pair)
    | .second pair => congrArg K1pRawTerm.second
        (eraseK1uTerm_substitute signature substitution pair)
    | .left rightType value =>
        twoArgumentExact K1pRawTerm.left
          (eraseK1uType_substitute signature substitution rightType)
          (eraseK1uTerm_substitute signature substitution value)
    | .right leftType value =>
        twoArgumentExact K1pRawTerm.right
          (eraseK1uType_substitute signature substitution leftType)
          (eraseK1uTerm_substitute signature substitution value)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1pRawTerm.sumElim
          (eraseK1uType_substitute signature substitution result)
          (eraseK1uTerm_substitute signature substitution scrutinee)
          ((eraseK1uTerm_substitute signature substitution.lift leftCase).trans
            ((eraseK1uTerm signature leftCase).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))
          ((eraseK1uTerm_substitute signature substitution.lift rightCase).trans
            ((eraseK1uTerm signature rightCase).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))
    | .refl value => congrArg K1pRawTerm.refl
        (eraseK1uTerm_substitute signature substitution value)
    | .identityElim motive reflexiveCase left right proof =>
        fiveArgumentExact K1pRawTerm.identityElim
          ((eraseK1uType_substitute
            signature substitution.lift.lift motive).trans
            ((eraseK1uType signature motive).substitute_congr
              (eraseK1uSubstitution signature substitution.lift.lift)
              (eraseK1uSubstitution signature substitution).lift.lift
              (fun index =>
                (eraseK1uSubstitution_lift
                  signature substitution.lift index).trans
                (K1pSubstitution.lift_pointwise
                  (eraseK1uSubstitution signature substitution.lift)
                  (eraseK1uSubstitution signature substitution).lift
                  (eraseK1uSubstitution_lift signature substitution)
                  index))))
          (eraseK1uTerm_substitute signature substitution reflexiveCase)
          (eraseK1uTerm_substitute signature substitution left)
          (eraseK1uTerm_substitute signature substitution right)
          (eraseK1uTerm_substitute signature substitution proof)
    | .wSup code layer =>
        twoArgumentExact K1pRawTerm.wSup
          (eraseK1uPolynomial_substitute signature substitution code)
          (eraseK1uTerm_substitute signature substitution layer)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1pRawTerm.polynomialMap
          (eraseK1uPolynomial_substitute signature substitution code)
          (eraseK1uType_substitute signature substitution sourceType)
          (eraseK1uType_substitute signature substitution targetType)
          (eraseK1uTerm_substitute signature substitution function)
          (eraseK1uTerm_substitute signature substitution layer)
    | .wRec code result step tree =>
        fourArgumentExact K1pRawTerm.wRec
          (eraseK1uPolynomial_substitute signature substitution code)
          (eraseK1uType_substitute signature substitution result)
          (eraseK1uTerm_substitute signature substitution step)
          (eraseK1uTerm_substitute signature substitution tree)

  def eraseK1uRelationArguments_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target arity : Nat}
      (substitution : K1uSubstitution signature source target)
      (arguments : K1uRelationArguments signature source arity) :
      eraseK1uRelationArguments signature (arguments.substitute substitution) =
        (eraseK1uRelationArguments signature arguments).substitute
          (eraseK1uSubstitution signature substitution) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1pRelationArguments.cons
          (eraseK1uType_substitute signature substitution type)
          (eraseK1uTerm_substitute signature substitution term)
          (eraseK1uRelationArguments_substitute signature substitution tail)

  def eraseK1uPolynomial_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat}
      (substitution : K1uSubstitution signature source target)
      (code : K1uPolynomialCode signature source) :
      eraseK1uPolynomial signature (code.substitute substitution) =
        (eraseK1uPolynomial signature code).substitute
          (eraseK1uSubstitution signature substitution) :=
    match code with
    | .constant type => congrArg K1pPolynomialCode.constant
        (eraseK1uType_substitute signature substitution type)
    | .recursive => rfl
    | .sum left right =>
        twoArgumentExact K1pPolynomialCode.sum
          (eraseK1uPolynomial_substitute signature substitution left)
          (eraseK1uPolynomial_substitute signature substitution right)
    | .product domain body =>
        twoArgumentExact K1pPolynomialCode.product
          (eraseK1uType_substitute signature substitution domain)
          ((eraseK1uPolynomial_substitute
            signature substitution.lift body).trans
            ((eraseK1uPolynomial signature body).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))

  def eraseK1uCanonicalCode_substitute
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {source target : Nat} {level : TowerLevel}
      (substitution : K1uSubstitution signature source target)
      (code : K1uCanonicalCode signature source level) :
      eraseK1uCanonicalCode signature (code.substitute substitution) =
        (eraseK1uCanonicalCode signature code).substitute
          (eraseK1uSubstitution signature substitution) :=
    match code with
    | .empty | .unit | .lowerUniverse _ => rfl
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1uCanonicalCode_substitute signature substitution left)
          (eraseK1uCanonicalCode_substitute signature substitution right)
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1uCanonicalCode_substitute signature substitution domain)
          ((eraseK1uCanonicalCode_substitute
            signature substitution.lift codomain).trans
            ((eraseK1uCanonicalCode signature codomain).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1uCanonicalCode_substitute signature substitution domain)
          ((eraseK1uCanonicalCode_substitute
            signature substitution.lift codomain).trans
            ((eraseK1uCanonicalCode signature codomain).substitute_congr
              (eraseK1uSubstitution signature substitution.lift)
              (eraseK1uSubstitution signature substitution).lift
              (eraseK1uSubstitution_lift signature substitution)))
    | .identity domain left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1uCanonicalCode_substitute signature substitution domain)
          (eraseK1uTerm_substitute signature substitution left)
          (eraseK1uTerm_substitute signature substitution right)
    | .lift _ inner =>
        eraseK1uCanonicalCode_substitute signature substitution inner
end

theorem eraseK1uInstantiate_pointwise
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (value : K1uRawTerm signature scope)
    (index : Fin (scope + 1)) :
    eraseK1uSubstitution signature
        (K1uSubstitution.instantiate value) index =
      K1pSubstitution.instantiate (eraseK1uTerm signature value) index := by
  rcases index with ⟨position, bound⟩
  cases position <;> rfl

theorem eraseK1uInstantiateTwo_pointwise
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (previous newest : K1uRawTerm signature scope)
    (index : Fin (scope + 2)) :
    eraseK1uSubstitution signature
        (K1uSubstitution.instantiateTwo previous newest) index =
      K1pSubstitution.instantiateTwo
        (eraseK1uTerm signature previous) (eraseK1uTerm signature newest)
        index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position => cases position <;> rfl

theorem eraseK1uType_instantiate
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (body : K1uRawType signature (scope + 1))
    (value : K1uRawTerm signature scope) :
    eraseK1uType signature (body.instantiate value) =
      (eraseK1uType signature body).instantiate
        (eraseK1uTerm signature value) := by
  unfold K1uRawType.instantiate K1pRawType.instantiate
  exact
    (eraseK1uType_substitute signature
      (K1uSubstitution.instantiate value) body).trans
    ((eraseK1uType signature body).substitute_congr
      (eraseK1uSubstitution signature (K1uSubstitution.instantiate value))
      (K1pSubstitution.instantiate (eraseK1uTerm signature value))
      (eraseK1uInstantiate_pointwise signature value))

theorem eraseK1uTerm_instantiate
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (body : K1uRawTerm signature (scope + 1))
    (value : K1uRawTerm signature scope) :
    eraseK1uTerm signature (body.instantiate value) =
      (eraseK1uTerm signature body).instantiate
        (eraseK1uTerm signature value) := by
  unfold K1uRawTerm.instantiate K1pRawTerm.instantiate
  exact
    (eraseK1uTerm_substitute signature
      (K1uSubstitution.instantiate value) body).trans
    ((eraseK1uTerm signature body).substitute_congr
      (eraseK1uSubstitution signature (K1uSubstitution.instantiate value))
      (K1pSubstitution.instantiate (eraseK1uTerm signature value))
      (eraseK1uInstantiate_pointwise signature value))

theorem eraseK1uType_instantiateTwo
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (body : K1uRawType signature (scope + 2))
    (previous newest : K1uRawTerm signature scope) :
    eraseK1uType signature (body.instantiateTwo previous newest) =
      (eraseK1uType signature body).instantiateTwo
        (eraseK1uTerm signature previous) (eraseK1uTerm signature newest) := by
  unfold K1uRawType.instantiateTwo K1pRawType.instantiateTwo
  exact
    (eraseK1uType_substitute signature
      (K1uSubstitution.instantiateTwo previous newest) body).trans
    ((eraseK1uType signature body).substitute_congr
      (eraseK1uSubstitution signature
        (K1uSubstitution.instantiateTwo previous newest))
      (K1pSubstitution.instantiateTwo
        (eraseK1uTerm signature previous) (eraseK1uTerm signature newest))
      (eraseK1uInstantiateTwo_pointwise signature previous newest))

set_option linter.defProp false in
def eraseK1uPolynomial_action
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (code : K1uPolynomialCode signature scope)
    (recursiveCarrier : K1uRawType signature scope) :
    eraseK1uType signature (code.action recursiveCarrier) =
      (eraseK1uPolynomial signature code).action
        (eraseK1uType signature recursiveCarrier) :=
  match code with
  | .constant _ | .recursive => rfl
  | .sum left right =>
      twoArgumentExact K1pRawType.sum
        (eraseK1uPolynomial_action signature left recursiveCarrier)
        (eraseK1uPolynomial_action signature right recursiveCarrier)
  | .product _domain body =>
      twoArgumentExact K1pRawType.pi rfl
        ((eraseK1uPolynomial_action signature body
          (recursiveCarrier.rename (K1uRenaming.weaken scope))).trans
        (congrArg (K1pPolynomialCode.action
          (eraseK1uPolynomial signature body))
          (eraseK1uType_rename signature
            (K1uRenaming.weaken scope) recursiveCarrier)))

def eraseK1uContext
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    {scope : Nat} → K1uContext signature scope → K1pContext base.signature scope
  | _, .empty => .empty
  | _, .extend context type =>
      .extend (eraseK1uContext signature context) (eraseK1uType signature type)

theorem eraseK1uContext_append
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1uContext signature scope)
    (type : K1uRawType signature scope) :
    eraseK1uContext signature (context.append type) =
      (eraseK1uContext signature context).append (eraseK1uType signature type) :=
  rfl

def k1uFinCasesExact
    {size : Nat} {motive : Fin (size + 1) → Sort u}
    (newest : motive ⟨0, Nat.zero_lt_succ size⟩)
    (old : (index : Fin size) → motive index.succ)
    (index : Fin (size + 1)) : motive index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => exact newest
  | succ previous => exact old ⟨previous, Nat.lt_of_succ_lt_succ bound⟩

structure K1uLookupErasureReceipt
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1uContext signature scope)
    (index : Fin scope) : Type where
  lookupExact :
    eraseK1uType signature (context.lookup index) =
      (eraseK1uContext signature context).lookup index

private theorem k1uLookupErasureExact
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1uContext signature scope)
    (index : Fin scope) :
    eraseK1uType signature (context.lookup index) =
      (eraseK1uContext signature context).lookup index := by
  induction context with
  | empty => exact Fin.elim0 index
  | @extend scope previous latest inductionHypothesis =>
      exact k1uFinCasesExact
        (motive := fun selected =>
          eraseK1uType signature
              ((K1uContext.extend previous latest).lookup selected) =
            (eraseK1uContext signature
              (K1uContext.extend previous latest)).lookup selected)
        (eraseK1uType_rename signature (K1uRenaming.weaken scope) latest)
        (fun oldIndex =>
          (eraseK1uType_rename signature (K1uRenaming.weaken scope)
              (previous.lookup oldIndex)).trans
            (congrArg
              (fun type => type.rename (K1pRenaming.weaken scope))
              (inductionHypothesis oldIndex)))
        index

def k1uLookupErasureReceipt
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1uContext signature scope)
    (index : Fin scope) : K1uLookupErasureReceipt signature context index :=
  ⟨k1uLookupErasureExact signature context index⟩

def eraseK1uJudgment
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    K1uJudgment signature → K1pJudgment base.signature
  | .wellFormedContext context =>
      .wellFormedContext (eraseK1uContext signature context)
  | .wellFormedType context type =>
      .wellFormedType (eraseK1uContext signature context)
        (eraseK1uType signature type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (eraseK1uContext signature context)
        (eraseK1uPolynomial signature code)
  | .wellFormedCode context code =>
      .wellFormedType (eraseK1uContext signature context)
        (eraseK1uCanonicalCode signature code)
  | .hasType context term type =>
      .hasType (eraseK1uContext signature context)
        (eraseK1uTerm signature term) (eraseK1uType signature type)
  | .equalType context left right =>
      .equalType (eraseK1uContext signature context)
        (eraseK1uType signature left) (eraseK1uType signature right)
  | .equalTerm context left right type =>
      .equalTerm (eraseK1uContext signature context)
        (eraseK1uTerm signature left) (eraseK1uTerm signature right)
        (eraseK1uType signature type)

set_option linter.defProp false in
def eraseK1uRelationArguments_formationPremises
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope arity : Nat} (context : K1uContext signature scope)
    (arguments : K1uRelationArguments signature scope arity) :
    List.map (eraseK1uJudgment signature)
        (arguments.formationPremises context) =
      (eraseK1uRelationArguments signature arguments).formationPremises
        (eraseK1uContext signature context) :=
  match arguments with
  | .nil => rfl
  | .cons _domain _term tail =>
      congrArg (List.cons _ ∘ List.cons _)
        (eraseK1uRelationArguments_formationPremises signature context tail)

theorem eraseK1uCodeBodyContext
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1uContext signature scope)
    {level : TowerLevel} (domain : K1uCanonicalCode signature scope level) :
    eraseK1uContext signature (k1uCodeBodyContext context domain) =
      (eraseK1uContext signature context).append
        (eraseK1uCanonicalCode signature domain) :=
  rfl

theorem eraseK1uIdentityMotiveContext
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (context : K1uContext signature scope)
    (domain : K1uRawType signature scope)
    (left : K1uRawTerm signature scope) :
    eraseK1uContext signature
        (K1uRuleSupport.identityMotiveContext context domain left) =
      K1pRuleSupport.identityMotiveContext
        (eraseK1uContext signature context) (eraseK1uType signature domain)
        (eraseK1uTerm signature left) := by
  unfold K1uRuleSupport.identityMotiveContext
    K1pRuleSupport.identityMotiveContext
  dsimp only
  rw [eraseK1uContext_append, eraseK1uContext_append]
  rw [eraseK1uType]
  rw [eraseK1uType_rename, eraseK1uTerm_rename]
  rfl

theorem eraseK1uIdentityReflexiveType
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (motive : K1uRawType signature (scope + 2))
    (left : K1uRawTerm signature scope) :
    eraseK1uType signature
        (K1uRuleSupport.identityReflexiveType motive left) =
      K1pRuleSupport.identityReflexiveType
        (eraseK1uType signature motive) (eraseK1uTerm signature left) := by
  unfold K1uRuleSupport.identityReflexiveType
    K1pRuleSupport.identityReflexiveType
  exact eraseK1uType_instantiateTwo signature motive left (.refl left)

theorem eraseK1uIdentityResultType
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (motive : K1uRawType signature (scope + 2))
    (right proof : K1uRawTerm signature scope) :
    eraseK1uType signature
        (K1uRuleSupport.identityResultType motive right proof) =
      K1pRuleSupport.identityResultType (eraseK1uType signature motive)
        (eraseK1uTerm signature right) (eraseK1uTerm signature proof) := by
  unfold K1uRuleSupport.identityResultType
    K1pRuleSupport.identityResultType
  exact eraseK1uType_instantiateTwo signature motive right proof

theorem eraseK1uWRecursiveFunction
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (code : K1uPolynomialCode signature scope)
    (result : K1uRawType signature scope)
    (step : K1uRawTerm signature scope) :
    eraseK1uTerm signature
        (K1uRuleSupport.wRecursiveFunction code result step) =
      K1pRuleSupport.wRecursiveFunction
        (eraseK1uPolynomial signature code) (eraseK1uType signature result)
        (eraseK1uTerm signature step) := by
  unfold K1uRuleSupport.wRecursiveFunction
    K1pRuleSupport.wRecursiveFunction
  dsimp only [eraseK1uTerm, eraseK1uPolynomial, eraseK1uType]
  rw [eraseK1uPolynomial_rename, eraseK1uType_rename,
    eraseK1uTerm_rename]
  rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]

theorem eraseK1uPolynomialProductMapResult
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    {scope : Nat} (domain : K1uRawType signature scope)
    (body : K1uPolynomialCode signature (scope + 1))
    (source target : K1uRawType signature scope)
    (function layer : K1uRawTerm signature scope) :
    eraseK1uTerm signature
        (K1uRuleSupport.polynomialProductMapResult
          domain body source target function layer) =
      K1pRuleSupport.polynomialProductMapResult
        (eraseK1uType signature domain) (eraseK1uPolynomial signature body)
        (eraseK1uType signature source) (eraseK1uType signature target)
        (eraseK1uTerm signature function) (eraseK1uTerm signature layer) := by
  unfold K1uRuleSupport.polynomialProductMapResult
    K1pRuleSupport.polynomialProductMapResult
  dsimp only [eraseK1uTerm, eraseK1uType]
  rw [eraseK1uType_rename, eraseK1uType_rename,
    eraseK1uTerm_rename, eraseK1uTerm_rename]
  rw [k1pRenaming_weaken_eq_k1uRenaming_weaken]

set_option linter.defProp false in
mutual
  def eraseK1uType_embedK1p
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {scope : Nat} (type : K1pRawType base.signature scope) :
      eraseK1uType signature (embedK1pInK1uType signature type) = type :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1uType_embedK1p signature domain)
          (eraseK1uType_embedK1p signature codomain)
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1uType_embedK1p signature domain)
          (eraseK1uType_embedK1p signature codomain)
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1uType_embedK1p signature left)
          (eraseK1uType_embedK1p signature right)
    | .identity type left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1uType_embedK1p signature type)
          (eraseK1uTerm_embedK1p signature left)
          (eraseK1uTerm_embedK1p signature right)
    | .relation symbol arguments =>
        congrArg (K1pRawType.relation symbol)
          (eraseK1uRelationArguments_embedK1p signature arguments)
    | .w code => congrArg K1pRawType.w
        (eraseK1uPolynomial_embedK1p signature code)

  def eraseK1uTerm_embedK1p
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {scope : Nat} (term : K1pRawTerm base.signature scope) :
      eraseK1uTerm signature (embedK1pInK1uTerm signature term) = term :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1pRawTerm.emptyElim
          (eraseK1uType_embedK1p signature motive)
          (eraseK1uTerm_embedK1p signature absurd)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1pRawTerm.unitElim
          (eraseK1uType_embedK1p signature result)
          (eraseK1uTerm_embedK1p signature case)
          (eraseK1uTerm_embedK1p signature scrutinee)
    | .abstraction domain body =>
        twoArgumentExact K1pRawTerm.abstraction
          (eraseK1uType_embedK1p signature domain)
          (eraseK1uTerm_embedK1p signature body)
    | .application function argument =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1uTerm_embedK1p signature function)
          (eraseK1uTerm_embedK1p signature argument)
    | .pair first second =>
        twoArgumentExact K1pRawTerm.pair
          (eraseK1uTerm_embedK1p signature first)
          (eraseK1uTerm_embedK1p signature second)
    | .first pair => congrArg K1pRawTerm.first
        (eraseK1uTerm_embedK1p signature pair)
    | .second pair => congrArg K1pRawTerm.second
        (eraseK1uTerm_embedK1p signature pair)
    | .left rightType value =>
        twoArgumentExact K1pRawTerm.left
          (eraseK1uType_embedK1p signature rightType)
          (eraseK1uTerm_embedK1p signature value)
    | .right leftType value =>
        twoArgumentExact K1pRawTerm.right
          (eraseK1uType_embedK1p signature leftType)
          (eraseK1uTerm_embedK1p signature value)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1pRawTerm.sumElim
          (eraseK1uType_embedK1p signature result)
          (eraseK1uTerm_embedK1p signature scrutinee)
          (eraseK1uTerm_embedK1p signature leftCase)
          (eraseK1uTerm_embedK1p signature rightCase)
    | .refl value => congrArg K1pRawTerm.refl
        (eraseK1uTerm_embedK1p signature value)
    | .identityElim motive reflexiveCase left right proof =>
        fiveArgumentExact K1pRawTerm.identityElim
          (eraseK1uType_embedK1p signature motive)
          (eraseK1uTerm_embedK1p signature reflexiveCase)
          (eraseK1uTerm_embedK1p signature left)
          (eraseK1uTerm_embedK1p signature right)
          (eraseK1uTerm_embedK1p signature proof)
    | .wSup code layer =>
        twoArgumentExact K1pRawTerm.wSup
          (eraseK1uPolynomial_embedK1p signature code)
          (eraseK1uTerm_embedK1p signature layer)
    | .polynomialMap code source target function layer =>
        fiveArgumentExact K1pRawTerm.polynomialMap
          (eraseK1uPolynomial_embedK1p signature code)
          (eraseK1uType_embedK1p signature source)
          (eraseK1uType_embedK1p signature target)
          (eraseK1uTerm_embedK1p signature function)
          (eraseK1uTerm_embedK1p signature layer)
    | .wRec code result step tree =>
        fourArgumentExact K1pRawTerm.wRec
          (eraseK1uPolynomial_embedK1p signature code)
          (eraseK1uType_embedK1p signature result)
          (eraseK1uTerm_embedK1p signature step)
          (eraseK1uTerm_embedK1p signature tree)

  def eraseK1uRelationArguments_embedK1p
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {scope arity : Nat}
      (arguments : K1pRelationArguments base.signature scope arity) :
      eraseK1uRelationArguments signature
          (embedK1pInK1uRelationArguments signature arguments) = arguments :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1pRelationArguments.cons
          (eraseK1uType_embedK1p signature type)
          (eraseK1uTerm_embedK1p signature term)
          (eraseK1uRelationArguments_embedK1p signature tail)

  def eraseK1uPolynomial_embedK1p
      {base : ReconstructibleTheory} (signature : K1uSignature base)
      {scope : Nat} (code : K1pPolynomialCode base.signature scope) :
      eraseK1uPolynomial signature (embedK1pInK1uPolynomial signature code) = code :=
    match code with
    | .constant type => congrArg K1pPolynomialCode.constant
        (eraseK1uType_embedK1p signature type)
    | .recursive => rfl
    | .sum left right =>
        twoArgumentExact K1pPolynomialCode.sum
          (eraseK1uPolynomial_embedK1p signature left)
          (eraseK1uPolynomial_embedK1p signature right)
    | .product domain body =>
        twoArgumentExact K1pPolynomialCode.product
          (eraseK1uType_embedK1p signature domain)
          (eraseK1uPolynomial_embedK1p signature body)
end

theorem eraseK1uContext_embedK1p
    {base : ReconstructibleTheory} (signature : K1uSignature base) :
    {scope : Nat} → (context : K1pContext base.signature scope) →
      eraseK1uContext signature (embedK1pInK1uContext signature context) = context
  | _, .empty => rfl
  | _, .extend context type =>
      twoArgumentExact K1pContext.extend
        (eraseK1uContext_embedK1p signature context)
        (eraseK1uType_embedK1p signature type)

theorem eraseK1uJudgment_embedK1p
    {base : ReconstructibleTheory} (signature : K1uSignature base)
    (judgment : K1pJudgment base.signature) :
    eraseK1uJudgment signature (embedK1pInK1uJudgment signature judgment) = judgment := by
  cases judgment with
  | wellFormedContext context =>
      exact congrArg K1pJudgment.wellFormedContext
        (eraseK1uContext_embedK1p signature context)
  | wellFormedType context type =>
      exact twoArgumentExact K1pJudgment.wellFormedType
        (eraseK1uContext_embedK1p signature context)
        (eraseK1uType_embedK1p signature type)
  | wellFormedPolynomial context code =>
      exact twoArgumentExact K1pJudgment.wellFormedPolynomial
        (eraseK1uContext_embedK1p signature context)
        (eraseK1uPolynomial_embedK1p signature code)
  | hasType context term type =>
      exact threeArgumentExact K1pJudgment.hasType
        (eraseK1uContext_embedK1p signature context)
        (eraseK1uTerm_embedK1p signature term)
        (eraseK1uType_embedK1p signature type)
  | equalType context left right =>
      exact threeArgumentExact K1pJudgment.equalType
        (eraseK1uContext_embedK1p signature context)
        (eraseK1uType_embedK1p signature left)
        (eraseK1uType_embedK1p signature right)
  | equalTerm context left right type =>
      exact fourArgumentExact K1pJudgment.equalTerm
        (eraseK1uContext_embedK1p signature context)
        (eraseK1uTerm_embedK1p signature left)
        (eraseK1uTerm_embedK1p signature right)
        (eraseK1uType_embedK1p signature type)

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uCanonicalCode
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uTerm_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uCanonicalCode_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uTerm_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uCanonicalCode_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uContext
#print axioms ConstitutiveSearch.TheoryReconstruction.K1uLookupErasureReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1uLookupErasureReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uPolynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uType_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uTerm_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uContext_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1uJudgment_embedK1p
/- AXIOM_AUDIT_END -/
