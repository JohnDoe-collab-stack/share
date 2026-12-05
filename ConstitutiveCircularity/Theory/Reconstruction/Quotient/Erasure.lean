import ConstitutiveCircularity.Theory.Reconstruction.StructuralLaws
import ConstitutiveCircularity.Theory.Reconstruction.StructuralNaturality
import ConstitutiveCircularity.Theory.Reconstruction.Quotient.DerivedFactorization

/-!
# Total erasure of quotient syntax into its reconstructible base

Every quotient symbol is interpreted by the normal-form type retained in its
closed presentation.  Class formation executes `normalize`; lift and read are
the identity on normal syntax; elimination executes the received map on the
retained representative; a relation witness is corrected by the retained
`relatedNormalizes` term.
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

/-- The unique renaming from the empty scope into a received scope. -/
def k1qClosedRenaming (scope : Nat) : K1pRenaming 0 scope :=
  fun index => Fin.elim0 index

theorem k1qWeakenClosedType_eq_rename
    {signature : K1pBindingSignature}
    (type : K1pRawType signature 0) (scope : Nat) :
    k1qWeakenClosedType type scope =
      type.rename (k1qClosedRenaming scope) := by
  induction scope with
  | zero =>
      exact
        ((type.rename_congr
          (K1pRenaming.identity 0) (k1qClosedRenaming 0)
          (fun index => Fin.elim0 index)).symm.trans type.rename_identity).symm
  | succ scope inductionHypothesis =>
      exact
        (congrArg
          (fun weakened =>
            weakened.rename (K1pRenaming.weaken scope))
          inductionHypothesis).trans
        ((type.rename_composition
          (k1qClosedRenaming scope) (K1pRenaming.weaken scope)).trans
        (type.rename_congr
          ((k1qClosedRenaming scope).compose (K1pRenaming.weaken scope))
          (k1qClosedRenaming (scope + 1))
          (fun index => Fin.elim0 index)))

theorem k1qWeakenClosedTerm_eq_rename
    {signature : K1pBindingSignature}
    (term : K1pRawTerm signature 0) (scope : Nat) :
    k1qWeakenClosedTerm term scope =
      term.rename (k1qClosedRenaming scope) := by
  induction scope with
  | zero =>
      exact
        ((term.rename_congr
          (K1pRenaming.identity 0) (k1qClosedRenaming 0)
          (fun index => Fin.elim0 index)).symm.trans term.rename_identity).symm
  | succ scope inductionHypothesis =>
      exact
        (congrArg
          (fun weakened =>
            weakened.rename (K1pRenaming.weaken scope))
          inductionHypothesis).trans
        ((term.rename_composition
          (k1qClosedRenaming scope) (K1pRenaming.weaken scope)).trans
        (term.rename_congr
          ((k1qClosedRenaming scope).compose (K1pRenaming.weaken scope))
          (k1qClosedRenaming (scope + 1))
          (fun index => Fin.elim0 index)))

theorem k1qWeakenClosedType_rename
    {signature : K1pBindingSignature} {source target : Nat}
    (type : K1pRawType signature 0) (rho : K1pRenaming source target) :
    (k1qWeakenClosedType type source).rename rho =
      k1qWeakenClosedType type target := by
  rw [k1qWeakenClosedType_eq_rename, k1qWeakenClosedType_eq_rename]
  exact
    (type.rename_composition (k1qClosedRenaming source) rho).trans
      (type.rename_congr
        ((k1qClosedRenaming source).compose rho)
        (k1qClosedRenaming target)
        (fun index => Fin.elim0 index))

theorem k1qWeakenClosedTerm_rename
    {signature : K1pBindingSignature} {source target : Nat}
    (term : K1pRawTerm signature 0) (rho : K1pRenaming source target) :
    (k1qWeakenClosedTerm term source).rename rho =
      k1qWeakenClosedTerm term target := by
  rw [k1qWeakenClosedTerm_eq_rename, k1qWeakenClosedTerm_eq_rename]
  exact
    (term.rename_composition (k1qClosedRenaming source) rho).trans
      (term.rename_congr
        ((k1qClosedRenaming source).compose rho)
        (k1qClosedRenaming target)
        (fun index => Fin.elim0 index))

mutual
  def eraseK1qType
      {base : ReconstructibleTheory} (signature : K1qSignature base) :
      {scope : Nat} → K1qRawType signature scope →
        K1pRawType base.signature scope
    | _, .empty => .empty
    | _, .unit => .unit
    | _, .pi domain codomain =>
        .pi (eraseK1qType signature domain) (eraseK1qType signature codomain)
    | _, .sigma domain codomain =>
        .sigma (eraseK1qType signature domain) (eraseK1qType signature codomain)
    | _, .sum left right =>
        .sum (eraseK1qType signature left) (eraseK1qType signature right)
    | _, .identity type left right =>
        .identity (eraseK1qType signature type)
          (eraseK1qTerm signature left) (eraseK1qTerm signature right)
    | _, .relation symbol arguments =>
        .relation symbol (eraseK1qRelationArguments signature arguments)
    | _, .w code => .w (eraseK1qPolynomial signature code)
    | scope, .quotient symbol =>
        k1qWeakenClosedType (signature.presentation symbol).normal scope

  def eraseK1qTerm
      {base : ReconstructibleTheory} (signature : K1qSignature base) :
      {scope : Nat} → K1qRawTerm signature scope →
        K1pRawTerm base.signature scope
    | _, .variable index => .variable index
    | _, .emptyElim motive absurd =>
        .emptyElim (eraseK1qType signature motive)
          (eraseK1qTerm signature absurd)
    | _, .unitIntro => .unitIntro
    | _, .unitElim result case scrutinee =>
        .unitElim (eraseK1qType signature result)
          (eraseK1qTerm signature case) (eraseK1qTerm signature scrutinee)
    | _, .abstraction domain body =>
        .abstraction (eraseK1qType signature domain)
          (eraseK1qTerm signature body)
    | _, .application function argument =>
        .application (eraseK1qTerm signature function)
          (eraseK1qTerm signature argument)
    | _, .pair first second =>
        .pair (eraseK1qTerm signature first) (eraseK1qTerm signature second)
    | _, .first pair => .first (eraseK1qTerm signature pair)
    | _, .second pair => .second (eraseK1qTerm signature pair)
    | _, .left rightType value =>
        .left (eraseK1qType signature rightType) (eraseK1qTerm signature value)
    | _, .right leftType value =>
        .right (eraseK1qType signature leftType) (eraseK1qTerm signature value)
    | _, .sumElim result scrutinee leftCase rightCase =>
        .sumElim (eraseK1qType signature result)
          (eraseK1qTerm signature scrutinee)
          (eraseK1qTerm signature leftCase)
          (eraseK1qTerm signature rightCase)
    | _, .refl value => .refl (eraseK1qTerm signature value)
    | _, .identityElim motive reflexiveCase left right proof =>
        .identityElim (eraseK1qType signature motive)
          (eraseK1qTerm signature reflexiveCase)
          (eraseK1qTerm signature left) (eraseK1qTerm signature right)
          (eraseK1qTerm signature proof)
    | _, .wSup code layer =>
        .wSup (eraseK1qPolynomial signature code) (eraseK1qTerm signature layer)
    | _, .polynomialMap code source target function layer =>
        .polynomialMap (eraseK1qPolynomial signature code)
          (eraseK1qType signature source) (eraseK1qType signature target)
          (eraseK1qTerm signature function) (eraseK1qTerm signature layer)
    | _, .wRec code result step tree =>
        .wRec (eraseK1qPolynomial signature code)
          (eraseK1qType signature result) (eraseK1qTerm signature step)
          (eraseK1qTerm signature tree)
    | scope, .quotientClass symbol source =>
        .application
          (k1qWeakenClosedTerm (signature.presentation symbol).normalize scope)
          (eraseK1qTerm signature source)
    | _, .quotientLift _ normal => eraseK1qTerm signature normal
    | _, .quotientRead _ quotient => eraseK1qTerm signature quotient
    | scope, .quotientElim symbol _result map _respects quotient =>
        .application (eraseK1qTerm signature map)
          (.application
            (k1qWeakenClosedTerm
              (signature.presentation symbol).representative scope)
            (eraseK1qTerm signature quotient))
    | scope, .quotientRelated symbol left right witness =>
        .application
          (.application
            (.application
              (k1qWeakenClosedTerm
                (signature.presentation symbol).relatedNormalizes scope)
              (eraseK1qTerm signature left))
            (eraseK1qTerm signature right))
          (eraseK1qTerm signature witness)

  def eraseK1qRelationArguments
      {base : ReconstructibleTheory} (signature : K1qSignature base) :
      {scope arity : Nat} → K1qRelationArguments signature scope arity →
        K1pRelationArguments base.signature scope arity
    | _, _, .nil => .nil
    | _, _, .cons type term tail =>
        .cons (eraseK1qType signature type) (eraseK1qTerm signature term)
          (eraseK1qRelationArguments signature tail)

  def eraseK1qPolynomial
      {base : ReconstructibleTheory} (signature : K1qSignature base) :
      {scope : Nat} → K1qPolynomialCode signature scope →
        K1pPolynomialCode base.signature scope
    | _, .constant type => .constant (eraseK1qType signature type)
    | _, .recursive => .recursive
    | _, .sum left right =>
        .sum (eraseK1qPolynomial signature left)
          (eraseK1qPolynomial signature right)
    | _, .product domain body =>
        .product (eraseK1qType signature domain)
          (eraseK1qPolynomial signature body)
end

set_option linter.defProp false in
mutual
  def eraseK1qType_rename
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat} (rho : K1qRenaming source target)
      (type : K1qRawType signature source) :
      eraseK1qType signature (type.rename rho) =
        (eraseK1qType signature type).rename rho :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1qType_rename signature rho domain)
          (eraseK1qType_rename signature rho.lift codomain)
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1qType_rename signature rho domain)
          (eraseK1qType_rename signature rho.lift codomain)
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1qType_rename signature rho left)
          (eraseK1qType_rename signature rho right)
    | .identity type left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1qType_rename signature rho type)
          (eraseK1qTerm_rename signature rho left)
          (eraseK1qTerm_rename signature rho right)
    | .relation symbol arguments =>
        congrArg (K1pRawType.relation symbol)
          (eraseK1qRelationArguments_rename signature rho arguments)
    | .w code => congrArg K1pRawType.w
        (eraseK1qPolynomial_rename signature rho code)
    | .quotient symbol =>
        (k1qWeakenClosedType_rename
          (signature.presentation symbol).normal rho).symm

  def eraseK1qTerm_rename
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat} (rho : K1qRenaming source target)
      (term : K1qRawTerm signature source) :
      eraseK1qTerm signature (term.rename rho) =
        (eraseK1qTerm signature term).rename rho :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1pRawTerm.emptyElim
          (eraseK1qType_rename signature rho motive)
          (eraseK1qTerm_rename signature rho absurd)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1pRawTerm.unitElim
          (eraseK1qType_rename signature rho result)
          (eraseK1qTerm_rename signature rho case)
          (eraseK1qTerm_rename signature rho scrutinee)
    | .abstraction domain body =>
        twoArgumentExact K1pRawTerm.abstraction
          (eraseK1qType_rename signature rho domain)
          (eraseK1qTerm_rename signature rho.lift body)
    | .application function argument =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1qTerm_rename signature rho function)
          (eraseK1qTerm_rename signature rho argument)
    | .pair first second =>
        twoArgumentExact K1pRawTerm.pair
          (eraseK1qTerm_rename signature rho first)
          (eraseK1qTerm_rename signature rho second)
    | .first pair => congrArg K1pRawTerm.first
        (eraseK1qTerm_rename signature rho pair)
    | .second pair => congrArg K1pRawTerm.second
        (eraseK1qTerm_rename signature rho pair)
    | .left rightType value =>
        twoArgumentExact K1pRawTerm.left
          (eraseK1qType_rename signature rho rightType)
          (eraseK1qTerm_rename signature rho value)
    | .right leftType value =>
        twoArgumentExact K1pRawTerm.right
          (eraseK1qType_rename signature rho leftType)
          (eraseK1qTerm_rename signature rho value)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1pRawTerm.sumElim
          (eraseK1qType_rename signature rho result)
          (eraseK1qTerm_rename signature rho scrutinee)
          (eraseK1qTerm_rename signature rho.lift leftCase)
          (eraseK1qTerm_rename signature rho.lift rightCase)
    | .refl value => congrArg K1pRawTerm.refl
        (eraseK1qTerm_rename signature rho value)
    | .identityElim motive reflexiveCase left right proof =>
        fiveArgumentExact K1pRawTerm.identityElim
          (eraseK1qType_rename signature rho.lift.lift motive)
          (eraseK1qTerm_rename signature rho reflexiveCase)
          (eraseK1qTerm_rename signature rho left)
          (eraseK1qTerm_rename signature rho right)
          (eraseK1qTerm_rename signature rho proof)
    | .wSup code layer =>
        twoArgumentExact K1pRawTerm.wSup
          (eraseK1qPolynomial_rename signature rho code)
          (eraseK1qTerm_rename signature rho layer)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1pRawTerm.polynomialMap
          (eraseK1qPolynomial_rename signature rho code)
          (eraseK1qType_rename signature rho sourceType)
          (eraseK1qType_rename signature rho targetType)
          (eraseK1qTerm_rename signature rho function)
          (eraseK1qTerm_rename signature rho layer)
    | .wRec code result step tree =>
        fourArgumentExact K1pRawTerm.wRec
          (eraseK1qPolynomial_rename signature rho code)
          (eraseK1qType_rename signature rho result)
          (eraseK1qTerm_rename signature rho step)
          (eraseK1qTerm_rename signature rho tree)
    | .quotientClass symbol value =>
        twoArgumentExact K1pRawTerm.application
          (k1qWeakenClosedTerm_rename
            (signature.presentation symbol).normalize rho).symm
          (eraseK1qTerm_rename signature rho value)
    | .quotientLift _ normal => eraseK1qTerm_rename signature rho normal
    | .quotientRead _ quotient => eraseK1qTerm_rename signature rho quotient
    | .quotientElim symbol _result map _respects quotient =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1qTerm_rename signature rho map)
          (twoArgumentExact K1pRawTerm.application
            (k1qWeakenClosedTerm_rename
              (signature.presentation symbol).representative rho).symm
            (eraseK1qTerm_rename signature rho quotient))
    | .quotientRelated symbol left right witness =>
        twoArgumentExact K1pRawTerm.application
          (twoArgumentExact K1pRawTerm.application
            (twoArgumentExact K1pRawTerm.application
              (k1qWeakenClosedTerm_rename
                (signature.presentation symbol).relatedNormalizes rho).symm
              (eraseK1qTerm_rename signature rho left))
            (eraseK1qTerm_rename signature rho right))
          (eraseK1qTerm_rename signature rho witness)

  def eraseK1qRelationArguments_rename
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target arity : Nat} (rho : K1qRenaming source target)
      (arguments : K1qRelationArguments signature source arity) :
      eraseK1qRelationArguments signature (arguments.rename rho) =
        (eraseK1qRelationArguments signature arguments).rename rho :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1pRelationArguments.cons
          (eraseK1qType_rename signature rho type)
          (eraseK1qTerm_rename signature rho term)
          (eraseK1qRelationArguments_rename signature rho tail)

  def eraseK1qPolynomial_rename
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat} (rho : K1qRenaming source target)
      (code : K1qPolynomialCode signature source) :
      eraseK1qPolynomial signature (code.rename rho) =
        (eraseK1qPolynomial signature code).rename rho :=
    match code with
    | .constant type => congrArg K1pPolynomialCode.constant
        (eraseK1qType_rename signature rho type)
    | .recursive => rfl
    | .sum left right =>
        twoArgumentExact K1pPolynomialCode.sum
          (eraseK1qPolynomial_rename signature rho left)
          (eraseK1qPolynomial_rename signature rho right)
    | .product domain body =>
        twoArgumentExact K1pPolynomialCode.product
          (eraseK1qType_rename signature rho domain)
          (eraseK1qPolynomial_rename signature rho.lift body)
end

/-- Pointwise erasure of a simultaneous quotient substitution. -/
def eraseK1qSubstitution
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {source target : Nat}
    (substitution : K1qSubstitution signature source target) :
    K1pSubstitution base.signature source target :=
  fun index => eraseK1qTerm signature (substitution index)

theorem eraseK1qSubstitution_lift
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {source target : Nat}
    (substitution : K1qSubstitution signature source target)
    (index : Fin (source + 1)) :
    eraseK1qSubstitution signature substitution.lift index =
      (eraseK1qSubstitution signature substitution).lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact eraseK1qTerm_rename signature (K1qRenaming.weaken target)
        (substitution ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

theorem k1qWeakenClosedType_substitute
    {signature : K1pBindingSignature} {source target : Nat}
    (type : K1pRawType signature 0)
    (substitution : K1pSubstitution signature source target) :
    (k1qWeakenClosedType type source).substitute substitution =
      k1qWeakenClosedType type target := by
  rw [k1qWeakenClosedType_eq_rename, k1qWeakenClosedType_eq_rename]
  exact
    (type.substitute_afterRenaming
      (k1qClosedRenaming source) substitution).trans
    ((type.substitute_congr
      (K1pSubstitution.precomposeRenaming
        (k1qClosedRenaming source) substitution)
      (k1qClosedRenaming target).toSubstitution
      (fun index => Fin.elim0 index)).trans
    (type.substitute_ofRenaming (k1qClosedRenaming target)))

theorem k1qWeakenClosedTerm_substitute
    {signature : K1pBindingSignature} {source target : Nat}
    (term : K1pRawTerm signature 0)
    (substitution : K1pSubstitution signature source target) :
    (k1qWeakenClosedTerm term source).substitute substitution =
      k1qWeakenClosedTerm term target := by
  rw [k1qWeakenClosedTerm_eq_rename, k1qWeakenClosedTerm_eq_rename]
  exact
    (term.substitute_afterRenaming
      (k1qClosedRenaming source) substitution).trans
    ((term.substitute_congr
      (K1pSubstitution.precomposeRenaming
        (k1qClosedRenaming source) substitution)
      (k1qClosedRenaming target).toSubstitution
      (fun index => Fin.elim0 index)).trans
    (term.substitute_ofRenaming (k1qClosedRenaming target)))

theorem k1qWeakenClosedFunctionType
    {signature : K1pBindingSignature}
    (source target : K1pRawType signature 0) (scope : Nat) :
    k1qWeakenClosedType (k1qClosedFunctionType source target) scope =
      .pi (k1qWeakenClosedType source scope)
        ((k1qWeakenClosedType target scope).rename
          (K1pRenaming.weaken scope)) := by
  rw [k1qWeakenClosedType_eq_rename]
  unfold k1qClosedFunctionType
  change K1pRawType.pi
      (source.rename (k1qClosedRenaming scope))
      ((k1qWeakenClosedType target 1).rename
        (k1qClosedRenaming scope).lift) = _
  rw [← k1qWeakenClosedType_eq_rename source scope]
  rw [k1qWeakenClosedType_rename target (k1qClosedRenaming scope).lift]
  rw [k1qWeakenClosedType_rename target (K1pRenaming.weaken scope)]

set_option linter.defProp false in
mutual
  def eraseK1qType_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat}
      (substitution : K1qSubstitution signature source target)
      (type : K1qRawType signature source) :
      eraseK1qType signature (type.substitute substitution) =
        (eraseK1qType signature type).substitute
          (eraseK1qSubstitution signature substitution) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1qType_substitute signature substitution domain)
          ((eraseK1qType_substitute signature substitution.lift codomain).trans
            ((eraseK1qType signature codomain).substitute_congr
              (eraseK1qSubstitution signature substitution.lift)
              (eraseK1qSubstitution signature substitution).lift
              (eraseK1qSubstitution_lift signature substitution)))
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1qType_substitute signature substitution domain)
          ((eraseK1qType_substitute signature substitution.lift codomain).trans
            ((eraseK1qType signature codomain).substitute_congr
              (eraseK1qSubstitution signature substitution.lift)
              (eraseK1qSubstitution signature substitution).lift
              (eraseK1qSubstitution_lift signature substitution)))
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1qType_substitute signature substitution left)
          (eraseK1qType_substitute signature substitution right)
    | .identity type left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1qType_substitute signature substitution type)
          (eraseK1qTerm_substitute signature substitution left)
          (eraseK1qTerm_substitute signature substitution right)
    | .relation symbol arguments =>
        congrArg (K1pRawType.relation symbol)
          (eraseK1qRelationArguments_substitute signature substitution arguments)
    | .w code => congrArg K1pRawType.w
        (eraseK1qPolynomial_substitute signature substitution code)
    | .quotient symbol =>
        (k1qWeakenClosedType_substitute
          (signature.presentation symbol).normal
          (eraseK1qSubstitution signature substitution)).symm

  def eraseK1qTerm_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat}
      (substitution : K1qSubstitution signature source target)
      (term : K1qRawTerm signature source) :
      eraseK1qTerm signature (term.substitute substitution) =
        (eraseK1qTerm signature term).substitute
          (eraseK1qSubstitution signature substitution) :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1pRawTerm.emptyElim
          (eraseK1qType_substitute signature substitution motive)
          (eraseK1qTerm_substitute signature substitution absurd)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1pRawTerm.unitElim
          (eraseK1qType_substitute signature substitution result)
          (eraseK1qTerm_substitute signature substitution case)
          (eraseK1qTerm_substitute signature substitution scrutinee)
    | .abstraction domain body =>
        twoArgumentExact K1pRawTerm.abstraction
          (eraseK1qType_substitute signature substitution domain)
          ((eraseK1qTerm_substitute signature substitution.lift body).trans
            ((eraseK1qTerm signature body).substitute_congr
              (eraseK1qSubstitution signature substitution.lift)
              (eraseK1qSubstitution signature substitution).lift
              (eraseK1qSubstitution_lift signature substitution)))
    | .application function argument =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1qTerm_substitute signature substitution function)
          (eraseK1qTerm_substitute signature substitution argument)
    | .pair first second =>
        twoArgumentExact K1pRawTerm.pair
          (eraseK1qTerm_substitute signature substitution first)
          (eraseK1qTerm_substitute signature substitution second)
    | .first pair => congrArg K1pRawTerm.first
        (eraseK1qTerm_substitute signature substitution pair)
    | .second pair => congrArg K1pRawTerm.second
        (eraseK1qTerm_substitute signature substitution pair)
    | .left rightType value =>
        twoArgumentExact K1pRawTerm.left
          (eraseK1qType_substitute signature substitution rightType)
          (eraseK1qTerm_substitute signature substitution value)
    | .right leftType value =>
        twoArgumentExact K1pRawTerm.right
          (eraseK1qType_substitute signature substitution leftType)
          (eraseK1qTerm_substitute signature substitution value)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1pRawTerm.sumElim
          (eraseK1qType_substitute signature substitution result)
          (eraseK1qTerm_substitute signature substitution scrutinee)
          ((eraseK1qTerm_substitute
            signature substitution.lift leftCase).trans
            ((eraseK1qTerm signature leftCase).substitute_congr
              (eraseK1qSubstitution signature substitution.lift)
              (eraseK1qSubstitution signature substitution).lift
              (eraseK1qSubstitution_lift signature substitution)))
          ((eraseK1qTerm_substitute
            signature substitution.lift rightCase).trans
            ((eraseK1qTerm signature rightCase).substitute_congr
              (eraseK1qSubstitution signature substitution.lift)
              (eraseK1qSubstitution signature substitution).lift
              (eraseK1qSubstitution_lift signature substitution)))
    | .refl value => congrArg K1pRawTerm.refl
        (eraseK1qTerm_substitute signature substitution value)
    | .identityElim motive reflexiveCase left right proof =>
        fiveArgumentExact K1pRawTerm.identityElim
          ((eraseK1qType_substitute
            signature substitution.lift.lift motive).trans
            ((eraseK1qType signature motive).substitute_congr
              (eraseK1qSubstitution signature substitution.lift.lift)
              (eraseK1qSubstitution signature substitution).lift.lift
              (fun index =>
                (eraseK1qSubstitution_lift
                  signature substitution.lift index).trans
                (K1pSubstitution.lift_pointwise
                  (eraseK1qSubstitution signature substitution.lift)
                  (eraseK1qSubstitution signature substitution).lift
                  (eraseK1qSubstitution_lift signature substitution)
                  index))))
          (eraseK1qTerm_substitute signature substitution reflexiveCase)
          (eraseK1qTerm_substitute signature substitution left)
          (eraseK1qTerm_substitute signature substitution right)
          (eraseK1qTerm_substitute signature substitution proof)
    | .wSup code layer =>
        twoArgumentExact K1pRawTerm.wSup
          (eraseK1qPolynomial_substitute signature substitution code)
          (eraseK1qTerm_substitute signature substitution layer)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1pRawTerm.polynomialMap
          (eraseK1qPolynomial_substitute signature substitution code)
          (eraseK1qType_substitute signature substitution sourceType)
          (eraseK1qType_substitute signature substitution targetType)
          (eraseK1qTerm_substitute signature substitution function)
          (eraseK1qTerm_substitute signature substitution layer)
    | .wRec code result step tree =>
        fourArgumentExact K1pRawTerm.wRec
          (eraseK1qPolynomial_substitute signature substitution code)
          (eraseK1qType_substitute signature substitution result)
          (eraseK1qTerm_substitute signature substitution step)
          (eraseK1qTerm_substitute signature substitution tree)
    | .quotientClass symbol value =>
        twoArgumentExact K1pRawTerm.application
          (k1qWeakenClosedTerm_substitute
            (signature.presentation symbol).normalize
            (eraseK1qSubstitution signature substitution)).symm
          (eraseK1qTerm_substitute signature substitution value)
    | .quotientLift _ normal =>
        eraseK1qTerm_substitute signature substitution normal
    | .quotientRead _ quotient =>
        eraseK1qTerm_substitute signature substitution quotient
    | .quotientElim symbol _result map _respects quotient =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1qTerm_substitute signature substitution map)
          (twoArgumentExact K1pRawTerm.application
            (k1qWeakenClosedTerm_substitute
              (signature.presentation symbol).representative
              (eraseK1qSubstitution signature substitution)).symm
            (eraseK1qTerm_substitute signature substitution quotient))
    | .quotientRelated symbol left right witness =>
        twoArgumentExact K1pRawTerm.application
          (twoArgumentExact K1pRawTerm.application
            (twoArgumentExact K1pRawTerm.application
              (k1qWeakenClosedTerm_substitute
                (signature.presentation symbol).relatedNormalizes
                (eraseK1qSubstitution signature substitution)).symm
              (eraseK1qTerm_substitute signature substitution left))
            (eraseK1qTerm_substitute signature substitution right))
          (eraseK1qTerm_substitute signature substitution witness)

  def eraseK1qRelationArguments_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target arity : Nat}
      (substitution : K1qSubstitution signature source target)
      (arguments : K1qRelationArguments signature source arity) :
      eraseK1qRelationArguments signature
          (arguments.substitute substitution) =
        (eraseK1qRelationArguments signature arguments).substitute
          (eraseK1qSubstitution signature substitution) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1pRelationArguments.cons
          (eraseK1qType_substitute signature substitution type)
          (eraseK1qTerm_substitute signature substitution term)
          (eraseK1qRelationArguments_substitute signature substitution tail)

  def eraseK1qPolynomial_substitute
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {source target : Nat}
      (substitution : K1qSubstitution signature source target)
      (code : K1qPolynomialCode signature source) :
      eraseK1qPolynomial signature (code.substitute substitution) =
        (eraseK1qPolynomial signature code).substitute
          (eraseK1qSubstitution signature substitution) :=
    match code with
    | .constant type => congrArg K1pPolynomialCode.constant
        (eraseK1qType_substitute signature substitution type)
    | .recursive => rfl
    | .sum left right =>
        twoArgumentExact K1pPolynomialCode.sum
          (eraseK1qPolynomial_substitute signature substitution left)
          (eraseK1qPolynomial_substitute signature substitution right)
    | .product domain body =>
        twoArgumentExact K1pPolynomialCode.product
          (eraseK1qType_substitute signature substitution domain)
          ((eraseK1qPolynomial_substitute
            signature substitution.lift body).trans
            ((eraseK1qPolynomial signature body).substitute_congr
              (eraseK1qSubstitution signature substitution.lift)
              (eraseK1qSubstitution signature substitution).lift
              (eraseK1qSubstitution_lift signature substitution)))
end

theorem eraseK1qInstantiate_pointwise
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (value : K1qRawTerm signature scope)
    (index : Fin (scope + 1)) :
    eraseK1qSubstitution signature
        (K1qSubstitution.instantiate value) index =
      K1pSubstitution.instantiate (eraseK1qTerm signature value) index := by
  rcases index with ⟨position, bound⟩
  cases position <;> rfl

theorem eraseK1qInstantiateTwo_pointwise
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (previous newest : K1qRawTerm signature scope)
    (index : Fin (scope + 2)) :
    eraseK1qSubstitution signature
        (K1qSubstitution.instantiateTwo previous newest) index =
      K1pSubstitution.instantiateTwo
        (eraseK1qTerm signature previous) (eraseK1qTerm signature newest)
        index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      cases position <;> rfl

theorem eraseK1qType_instantiate
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (body : K1qRawType signature (scope + 1))
    (value : K1qRawTerm signature scope) :
    eraseK1qType signature (body.instantiate value) =
      (eraseK1qType signature body).instantiate
        (eraseK1qTerm signature value) := by
  unfold K1qRawType.instantiate K1pRawType.instantiate
  exact
    (eraseK1qType_substitute signature
      (K1qSubstitution.instantiate value) body).trans
    ((eraseK1qType signature body).substitute_congr
      (eraseK1qSubstitution signature
        (K1qSubstitution.instantiate value))
      (K1pSubstitution.instantiate (eraseK1qTerm signature value))
      (eraseK1qInstantiate_pointwise signature value))

theorem eraseK1qTerm_instantiate
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (body : K1qRawTerm signature (scope + 1))
    (value : K1qRawTerm signature scope) :
    eraseK1qTerm signature (body.instantiate value) =
      (eraseK1qTerm signature body).instantiate
        (eraseK1qTerm signature value) := by
  unfold K1qRawTerm.instantiate K1pRawTerm.instantiate
  exact
    (eraseK1qTerm_substitute signature
      (K1qSubstitution.instantiate value) body).trans
    ((eraseK1qTerm signature body).substitute_congr
      (eraseK1qSubstitution signature
        (K1qSubstitution.instantiate value))
      (K1pSubstitution.instantiate (eraseK1qTerm signature value))
      (eraseK1qInstantiate_pointwise signature value))

theorem eraseK1qType_instantiateTwo
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (body : K1qRawType signature (scope + 2))
    (previous newest : K1qRawTerm signature scope) :
    eraseK1qType signature (body.instantiateTwo previous newest) =
      (eraseK1qType signature body).instantiateTwo
        (eraseK1qTerm signature previous) (eraseK1qTerm signature newest) := by
  unfold K1qRawType.instantiateTwo K1pRawType.instantiateTwo
  exact
    (eraseK1qType_substitute signature
      (K1qSubstitution.instantiateTwo previous newest) body).trans
    ((eraseK1qType signature body).substitute_congr
      (eraseK1qSubstitution signature
        (K1qSubstitution.instantiateTwo previous newest))
      (K1pSubstitution.instantiateTwo
        (eraseK1qTerm signature previous) (eraseK1qTerm signature newest))
      (eraseK1qInstantiateTwo_pointwise signature previous newest))

set_option linter.defProp false in
def eraseK1qPolynomial_action
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (code : K1qPolynomialCode signature scope)
    (recursiveCarrier : K1qRawType signature scope) :
    eraseK1qType signature (code.action recursiveCarrier) =
      (eraseK1qPolynomial signature code).action
        (eraseK1qType signature recursiveCarrier) :=
  match code with
  | .constant _ | .recursive => rfl
  | .sum left right =>
      twoArgumentExact K1pRawType.sum
        (eraseK1qPolynomial_action signature left recursiveCarrier)
        (eraseK1qPolynomial_action signature right recursiveCarrier)
  | .product _domain body =>
      twoArgumentExact K1pRawType.pi rfl
        ((eraseK1qPolynomial_action signature body
          (recursiveCarrier.rename (K1qRenaming.weaken scope))).trans
        (congrArg (K1pPolynomialCode.action
          (eraseK1qPolynomial signature body))
          (eraseK1qType_rename signature
            (K1qRenaming.weaken scope) recursiveCarrier)))

def eraseK1qContext
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    {scope : Nat} → K1qContext signature scope → K1pContext base.signature scope
  | _, .empty => .empty
  | _, .extend context type =>
      .extend (eraseK1qContext signature context) (eraseK1qType signature type)

theorem eraseK1qContext_append
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (type : K1qRawType signature scope) :
    eraseK1qContext signature (context.append type) =
      (eraseK1qContext signature context).append
        (eraseK1qType signature type) :=
  rfl

/-- Exact dependent elimination of a finite position into its newest and old
cases.  Unlike `Fin.cases`, this eliminator is built directly from the
received constructor and introduces no extensionality axiom. -/
def k1qFinCasesExact
    {size : Nat} {motive : Fin (size + 1) → Sort u}
    (newest : motive ⟨0, Nat.zero_lt_succ size⟩)
    (old : (index : Fin size) → motive index.succ)
    (index : Fin (size + 1)) : motive index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => exact newest
  | succ previous =>
      exact old ⟨previous, Nat.lt_of_succ_lt_succ bound⟩

/-- Positive structural receipt aligning one source lookup with the lookup in
its erased context.  The receipt is calculated from the context and the
received position; consumers transport along its field instead of invoking an
opaque dependent eliminator. -/
structure K1qLookupErasureReceipt
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (index : Fin scope) : Type where
  lookupExact :
    eraseK1qType signature (context.lookup index) =
      (eraseK1qContext signature context).lookup index

/-- Internal proof component of the structural lookup receipt.  It follows
the context and its finite position together and uses only the exact finite
eliminator above. -/
private theorem k1qLookupErasureExact
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (index : Fin scope) :
    eraseK1qType signature (context.lookup index) =
      (eraseK1qContext signature context).lookup index := by
  induction context with
  | empty => exact Fin.elim0 index
  | @extend scope previous latest inductionHypothesis =>
      exact k1qFinCasesExact
        (motive := fun selected =>
          eraseK1qType signature
              ((K1qContext.extend previous latest).lookup selected) =
            (eraseK1qContext signature
              (K1qContext.extend previous latest)).lookup selected)
        (eraseK1qType_rename signature (K1qRenaming.weaken scope) latest)
        (fun oldIndex =>
          (eraseK1qType_rename signature (K1qRenaming.weaken scope)
              (previous.lookup oldIndex)).trans
            (congrArg
              (fun type => type.rename (K1pRenaming.weaken scope))
              (inductionHypothesis oldIndex)))
        index

/-- Calculate the positive lookup-erasure receipt from its structural proof
component.  The proof field is erased computationally; the receipt itself is
the public authority consumed by the conservative translation. -/
def k1qLookupErasureReceipt
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (index : Fin scope) : K1qLookupErasureReceipt signature context index :=
  ⟨k1qLookupErasureExact signature context index⟩

theorem eraseK1qQuotientMapType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (result : K1qRawType signature scope) :
    eraseK1qType signature (quotientMapType signature symbol result) =
      .pi
        (eraseK1qType signature
          (k1qPresentationSource signature symbol scope))
        ((eraseK1qType signature result).rename
          (K1pRenaming.weaken scope)) := by
  unfold quotientMapType k1qLiftType
  exact congrArg
    (K1pRawType.pi
      (eraseK1qType signature
        (k1qPresentationSource signature symbol scope)))
    (eraseK1qType_rename signature (K1qRenaming.weaken scope) result)

/-- Erasing and instantiating one lifted type returns the exact erased source
type. -/
theorem eraseK1qLiftType_instantiate
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (type : K1qRawType signature scope)
    (argument : K1pRawTerm base.signature scope) :
    (eraseK1qType signature (k1qLiftType type)).instantiate argument =
      eraseK1qType signature type := by
  unfold k1qLiftType
  rw [eraseK1qType_rename]
  exact K1pRawType.substitute_instantiate_after_weaken
    (eraseK1qType signature type) argument

def eraseK1qJudgment
    {base : ReconstructibleTheory} (signature : K1qSignature base) :
    K1qJudgment signature → K1pJudgment base.signature
  | .wellFormedContext context =>
      .wellFormedContext (eraseK1qContext signature context)
  | .wellFormedType context type =>
      .wellFormedType (eraseK1qContext signature context)
        (eraseK1qType signature type)
  | .wellFormedPolynomial context code =>
      .wellFormedPolynomial (eraseK1qContext signature context)
        (eraseK1qPolynomial signature code)
  | .hasType context term type =>
      .hasType (eraseK1qContext signature context)
        (eraseK1qTerm signature term) (eraseK1qType signature type)
  | .equalType context left right =>
      .equalType (eraseK1qContext signature context)
        (eraseK1qType signature left) (eraseK1qType signature right)
  | .equalTerm context left right type =>
      .equalTerm (eraseK1qContext signature context)
        (eraseK1qTerm signature left) (eraseK1qTerm signature right)
        (eraseK1qType signature type)

set_option linter.defProp false in
def eraseK1qRelationArguments_formationPremises
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope arity : Nat} (context : K1qContext signature scope)
    (arguments : K1qRelationArguments signature scope arity) :
    List.map (eraseK1qJudgment signature)
        (arguments.formationPremises context) =
      (eraseK1qRelationArguments signature arguments).formationPremises
        (eraseK1qContext signature context) :=
  match arguments with
  | .nil => rfl
  | .cons _domain _term tail =>
      congrArg (List.cons _ ∘ List.cons _)
        (eraseK1qRelationArguments_formationPremises
          signature context tail)

theorem eraseK1qIdentityMotiveContext
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1qContext signature scope)
    (domain : K1qRawType signature scope)
    (left : K1qRawTerm signature scope) :
    eraseK1qContext signature
        (K1qRuleSupport.identityMotiveContext context domain left) =
      K1pRuleSupport.identityMotiveContext
        (eraseK1qContext signature context) (eraseK1qType signature domain)
        (eraseK1qTerm signature left) := by
  unfold K1qRuleSupport.identityMotiveContext
    K1pRuleSupport.identityMotiveContext
  dsimp only
  rw [eraseK1qContext_append, eraseK1qContext_append]
  rw [eraseK1qType]
  rw [eraseK1qType_rename, eraseK1qTerm_rename]
  rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]
  rfl

theorem eraseK1qIdentityReflexiveType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (motive : K1qRawType signature (scope + 2))
    (left : K1qRawTerm signature scope) :
    eraseK1qType signature
        (K1qRuleSupport.identityReflexiveType motive left) =
      K1pRuleSupport.identityReflexiveType
        (eraseK1qType signature motive) (eraseK1qTerm signature left) := by
  unfold K1qRuleSupport.identityReflexiveType
    K1pRuleSupport.identityReflexiveType
  exact eraseK1qType_instantiateTwo signature motive left (.refl left)

theorem eraseK1qIdentityResultType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (motive : K1qRawType signature (scope + 2))
    (right proof : K1qRawTerm signature scope) :
    eraseK1qType signature
        (K1qRuleSupport.identityResultType motive right proof) =
      K1pRuleSupport.identityResultType (eraseK1qType signature motive)
        (eraseK1qTerm signature right) (eraseK1qTerm signature proof) := by
  unfold K1qRuleSupport.identityResultType
    K1pRuleSupport.identityResultType
  exact eraseK1qType_instantiateTwo signature motive right proof

theorem eraseK1qWRecursiveFunction
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (code : K1qPolynomialCode signature scope)
    (result : K1qRawType signature scope)
    (step : K1qRawTerm signature scope) :
    eraseK1qTerm signature
        (K1qRuleSupport.wRecursiveFunction code result step) =
      K1pRuleSupport.wRecursiveFunction
        (eraseK1qPolynomial signature code) (eraseK1qType signature result)
        (eraseK1qTerm signature step) := by
  unfold K1qRuleSupport.wRecursiveFunction
    K1pRuleSupport.wRecursiveFunction
  dsimp only [eraseK1qTerm, eraseK1qPolynomial, eraseK1qType]
  rw [eraseK1qPolynomial_rename, eraseK1qType_rename,
    eraseK1qTerm_rename]
  rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]

theorem eraseK1qPolynomialProductMapResult
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (domain : K1qRawType signature scope)
    (body : K1qPolynomialCode signature (scope + 1))
    (source target : K1qRawType signature scope)
    (function layer : K1qRawTerm signature scope) :
    eraseK1qTerm signature
        (K1qRuleSupport.polynomialProductMapResult
          domain body source target function layer) =
      K1pRuleSupport.polynomialProductMapResult
        (eraseK1qType signature domain) (eraseK1qPolynomial signature body)
        (eraseK1qType signature source) (eraseK1qType signature target)
        (eraseK1qTerm signature function) (eraseK1qTerm signature layer) := by
  unfold K1qRuleSupport.polynomialProductMapResult
    K1pRuleSupport.polynomialProductMapResult
  dsimp only [eraseK1qTerm, eraseK1qType]
  rw [eraseK1qType_rename, eraseK1qType_rename,
    eraseK1qTerm_rename, eraseK1qTerm_rename]
  rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]

set_option linter.defProp false in
mutual
  def eraseK1qType_embedK1p
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {scope : Nat} (type : K1pRawType base.signature scope) :
      eraseK1qType signature (embedK1pType signature type) = type :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1pRawType.pi
          (eraseK1qType_embedK1p signature domain)
          (eraseK1qType_embedK1p signature codomain)
    | .sigma domain codomain =>
        twoArgumentExact K1pRawType.sigma
          (eraseK1qType_embedK1p signature domain)
          (eraseK1qType_embedK1p signature codomain)
    | .sum left right =>
        twoArgumentExact K1pRawType.sum
          (eraseK1qType_embedK1p signature left)
          (eraseK1qType_embedK1p signature right)
    | .identity type left right =>
        threeArgumentExact K1pRawType.identity
          (eraseK1qType_embedK1p signature type)
          (eraseK1qTerm_embedK1p signature left)
          (eraseK1qTerm_embedK1p signature right)
    | .relation symbol arguments =>
        congrArg (K1pRawType.relation symbol)
          (eraseK1qRelationArguments_embedK1p signature arguments)
    | .w code => congrArg K1pRawType.w
        (eraseK1qPolynomial_embedK1p signature code)

  def eraseK1qTerm_embedK1p
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {scope : Nat} (term : K1pRawTerm base.signature scope) :
      eraseK1qTerm signature (embedK1pTerm signature term) = term :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1pRawTerm.emptyElim
          (eraseK1qType_embedK1p signature motive)
          (eraseK1qTerm_embedK1p signature absurd)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1pRawTerm.unitElim
          (eraseK1qType_embedK1p signature result)
          (eraseK1qTerm_embedK1p signature case)
          (eraseK1qTerm_embedK1p signature scrutinee)
    | .abstraction domain body =>
        twoArgumentExact K1pRawTerm.abstraction
          (eraseK1qType_embedK1p signature domain)
          (eraseK1qTerm_embedK1p signature body)
    | .application function argument =>
        twoArgumentExact K1pRawTerm.application
          (eraseK1qTerm_embedK1p signature function)
          (eraseK1qTerm_embedK1p signature argument)
    | .pair first second =>
        twoArgumentExact K1pRawTerm.pair
          (eraseK1qTerm_embedK1p signature first)
          (eraseK1qTerm_embedK1p signature second)
    | .first pair => congrArg K1pRawTerm.first
        (eraseK1qTerm_embedK1p signature pair)
    | .second pair => congrArg K1pRawTerm.second
        (eraseK1qTerm_embedK1p signature pair)
    | .left rightType value =>
        twoArgumentExact K1pRawTerm.left
          (eraseK1qType_embedK1p signature rightType)
          (eraseK1qTerm_embedK1p signature value)
    | .right leftType value =>
        twoArgumentExact K1pRawTerm.right
          (eraseK1qType_embedK1p signature leftType)
          (eraseK1qTerm_embedK1p signature value)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1pRawTerm.sumElim
          (eraseK1qType_embedK1p signature result)
          (eraseK1qTerm_embedK1p signature scrutinee)
          (eraseK1qTerm_embedK1p signature leftCase)
          (eraseK1qTerm_embedK1p signature rightCase)
    | .refl value => congrArg K1pRawTerm.refl
        (eraseK1qTerm_embedK1p signature value)
    | .identityElim motive reflexiveCase left right proof =>
        fiveArgumentExact K1pRawTerm.identityElim
          (eraseK1qType_embedK1p signature motive)
          (eraseK1qTerm_embedK1p signature reflexiveCase)
          (eraseK1qTerm_embedK1p signature left)
          (eraseK1qTerm_embedK1p signature right)
          (eraseK1qTerm_embedK1p signature proof)
    | .wSup code layer =>
        twoArgumentExact K1pRawTerm.wSup
          (eraseK1qPolynomial_embedK1p signature code)
          (eraseK1qTerm_embedK1p signature layer)
    | .polynomialMap code source target function layer =>
        fiveArgumentExact K1pRawTerm.polynomialMap
          (eraseK1qPolynomial_embedK1p signature code)
          (eraseK1qType_embedK1p signature source)
          (eraseK1qType_embedK1p signature target)
          (eraseK1qTerm_embedK1p signature function)
          (eraseK1qTerm_embedK1p signature layer)
    | .wRec code result step tree =>
        fourArgumentExact K1pRawTerm.wRec
          (eraseK1qPolynomial_embedK1p signature code)
          (eraseK1qType_embedK1p signature result)
          (eraseK1qTerm_embedK1p signature step)
          (eraseK1qTerm_embedK1p signature tree)

  def eraseK1qRelationArguments_embedK1p
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {scope arity : Nat}
      (arguments : K1pRelationArguments base.signature scope arity) :
      eraseK1qRelationArguments signature
          (embedK1pRelationArguments signature arguments) = arguments :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1pRelationArguments.cons
          (eraseK1qType_embedK1p signature type)
          (eraseK1qTerm_embedK1p signature term)
          (eraseK1qRelationArguments_embedK1p signature tail)

  def eraseK1qPolynomial_embedK1p
      {base : ReconstructibleTheory} (signature : K1qSignature base)
      {scope : Nat} (code : K1pPolynomialCode base.signature scope) :
      eraseK1qPolynomial signature (embedK1pPolynomial signature code) = code :=
    match code with
    | .constant type => congrArg K1pPolynomialCode.constant
        (eraseK1qType_embedK1p signature type)
    | .recursive => rfl
    | .sum left right =>
        twoArgumentExact K1pPolynomialCode.sum
          (eraseK1qPolynomial_embedK1p signature left)
          (eraseK1qPolynomial_embedK1p signature right)
    | .product domain body =>
        twoArgumentExact K1pPolynomialCode.product
          (eraseK1qType_embedK1p signature domain)
          (eraseK1qPolynomial_embedK1p signature body)
end

theorem eraseK1qWeakenEmbeddedClosedType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (type : K1pRawType base.signature 0) (scope : Nat) :
    eraseK1qType signature
        (k1qWeakenEmbeddedClosedType (embedK1pType signature type) scope) =
      k1qWeakenClosedType type scope := by
  induction scope with
  | zero => exact eraseK1qType_embedK1p signature type
  | succ scope inductionHypothesis =>
      exact
        (eraseK1qType_rename signature (K1qRenaming.weaken scope)
          (k1qWeakenEmbeddedClosedType
            (embedK1pType signature type) scope)).trans
        (congrArg
          (fun weakened =>
            weakened.rename (K1pRenaming.weaken scope))
          inductionHypothesis)

theorem eraseK1qWeakenEmbeddedClosedTerm
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (term : K1pRawTerm base.signature 0) (scope : Nat) :
    eraseK1qTerm signature
        (k1qWeakenEmbeddedClosedTerm (embedK1pTerm signature term) scope) =
      k1qWeakenClosedTerm term scope := by
  induction scope with
  | zero => exact eraseK1qTerm_embedK1p signature term
  | succ scope inductionHypothesis =>
      exact
        (eraseK1qTerm_rename signature (K1qRenaming.weaken scope)
          (k1qWeakenEmbeddedClosedTerm
            (embedK1pTerm signature term) scope)).trans
        (congrArg
          (fun weakened =>
            weakened.rename (K1pRenaming.weaken scope))
          inductionHypothesis)

theorem eraseK1qPresentationSource
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qType signature (k1qPresentationSource signature symbol scope) =
      k1qWeakenClosedType (signature.presentation symbol).source scope :=
  eraseK1qWeakenEmbeddedClosedType signature
    (signature.presentation symbol).source scope

theorem eraseK1qPresentationNormal
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qType signature (k1qPresentationNormal signature symbol scope) =
      k1qWeakenClosedType (signature.presentation symbol).normal scope :=
  eraseK1qWeakenEmbeddedClosedType signature
    (signature.presentation symbol).normal scope

private theorem k1qClosedRenamingLiftLift_zero
    (index : Fin 2) :
    K1pRenaming.identity 2 index =
      (k1qClosedRenaming 0).lift.lift index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      cases position with
      | zero => rfl
      | succ impossible =>
          exact (Nat.not_lt_of_ge (Nat.le_add_left 2 impossible) bound).elim

private theorem k1qClosedRenamingLiftLift_succ
    (scope : Nat) (index : Fin 2) :
    ((k1qClosedRenaming scope).lift.lift.compose Fin.castSucc) index =
      (k1qClosedRenaming (scope + 1)).lift.lift index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      cases position with
      | zero => rfl
      | succ impossible =>
          exact (Nat.not_lt_of_ge (Nat.le_add_left 2 impossible) bound).elim

/-- Erasure of the widened binary relation is the unique renaming of the
stored two-variable relation which retains its two head variables. -/
theorem eraseK1qPresentationRelated
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qType signature (k1qPresentationRelated signature symbol scope) =
      (signature.presentation symbol).related.rename
        (k1qClosedRenaming scope).lift.lift := by
  induction scope with
  | zero =>
      exact
        (eraseK1qType_embedK1p signature
          (signature.presentation symbol).related).trans
        (((signature.presentation symbol).related.rename_identity).symm.trans
          ((signature.presentation symbol).related.rename_congr
            (K1pRenaming.identity 2)
            (k1qClosedRenaming 0).lift.lift
            k1qClosedRenamingLiftLift_zero))
  | succ scope inductionHypothesis =>
      exact
        (eraseK1qType_rename signature Fin.castSucc
          (k1qPresentationRelated signature symbol scope)).trans
        ((congrArg (fun relation => relation.rename Fin.castSucc)
          inductionHypothesis).trans
        (((signature.presentation symbol).related.rename_composition
          (k1qClosedRenaming scope).lift.lift Fin.castSucc).trans
        ((signature.presentation symbol).related.rename_congr
          ((k1qClosedRenaming scope).lift.lift.compose Fin.castSucc)
          (k1qClosedRenaming (scope + 1)).lift.lift
          (k1qClosedRenamingLiftLift_succ scope))))

private theorem k1qClosedRenamingLiftThree_zero
    (index : Fin 3) :
    K1pRenaming.identity 3 index =
      (k1qClosedRenaming 0).lift.lift.lift index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      cases position with
      | zero => rfl
      | succ position =>
          cases position with
          | zero => rfl
          | succ impossible =>
              exact (Nat.not_lt_of_ge (Nat.le_add_left 3 impossible)
                bound).elim

private theorem k1qClosedRenamingLiftThree_succ
    (scope : Nat) (index : Fin 3) :
    ((k1qClosedRenaming scope).lift.lift.lift.compose Fin.castSucc) index =
      (k1qClosedRenaming (scope + 1)).lift.lift.lift index := by
  rcases index with ⟨position, bound⟩
  cases position with
  | zero => rfl
  | succ position =>
      cases position with
      | zero => rfl
      | succ position =>
          cases position with
          | zero => rfl
          | succ impossible =>
              exact (Nat.not_lt_of_ge (Nat.le_add_left 3 impossible)
                bound).elim

theorem eraseK1qWidenTernaryVariable
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (index : Fin 3) (scope : Nat) :
    eraseK1qTerm signature
        (k1qWidenTernaryTerm
          (K1qRawTerm.variable (signature := signature) index) scope) =
      (K1pRawTerm.variable (signature := base.signature) index).rename
        (k1qClosedRenaming scope).lift.lift.lift := by
  induction scope with
  | zero =>
      exact
        ((K1pRawTerm.variable
          (signature := base.signature) index).rename_identity).symm.trans
        ((K1pRawTerm.variable
          (signature := base.signature) index).rename_congr
            (K1pRenaming.identity 3)
            (k1qClosedRenaming 0).lift.lift.lift
            k1qClosedRenamingLiftThree_zero)
  | succ scope inductionHypothesis =>
      exact
        (eraseK1qTerm_rename signature Fin.castSucc
          (k1qWidenTernaryTerm
            (K1qRawTerm.variable (signature := signature) index) scope)).trans
        ((congrArg (fun term => term.rename Fin.castSucc)
          inductionHypothesis).trans
        (((K1pRawTerm.variable
          (signature := base.signature) index).rename_composition
            (k1qClosedRenaming scope).lift.lift.lift Fin.castSucc).trans
        ((K1pRawTerm.variable
          (signature := base.signature) index).rename_congr
            ((k1qClosedRenaming scope).lift.lift.lift.compose Fin.castSucc)
            (k1qClosedRenaming (scope + 1)).lift.lift.lift
            (k1qClosedRenamingLiftThree_succ scope))))

theorem eraseK1qLeftUnderRelation
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (scope : Nat) :
    eraseK1qTerm signature (k1qLeftUnderRelation signature scope) =
      (k1qLeftAtThree base.signature).rename
        (k1qClosedRenaming scope).lift.lift.lift :=
  eraseK1qWidenTernaryVariable signature
    ⟨2, Nat.lt_succ_self 2⟩ scope

theorem eraseK1qRightUnderRelation
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (scope : Nat) :
    eraseK1qTerm signature (k1qRightUnderRelation signature scope) =
      (k1qRightAtThree base.signature).rename
        (k1qClosedRenaming scope).lift.lift.lift :=
  eraseK1qWidenTernaryVariable signature
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ scope

theorem eraseK1qPresentationNormalize
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qTerm signature (k1qPresentationNormalize signature symbol scope) =
      k1qWeakenClosedTerm (signature.presentation symbol).normalize scope :=
  eraseK1qWeakenEmbeddedClosedTerm signature
    (signature.presentation symbol).normalize scope

theorem eraseK1qPresentationRepresentative
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qTerm signature
        (k1qPresentationRepresentative signature symbol scope) =
      k1qWeakenClosedTerm (signature.presentation symbol).representative scope :=
  eraseK1qWeakenEmbeddedClosedTerm signature
    (signature.presentation symbol).representative scope

theorem eraseK1qPresentationRepresentativeNormalizes
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qTerm signature
        (k1qPresentationRepresentativeNormalizes signature symbol scope) =
      k1qWeakenClosedTerm
        (signature.presentation symbol).representativeNormalizes scope :=
  eraseK1qWeakenEmbeddedClosedTerm signature
    (signature.presentation symbol).representativeNormalizes scope

theorem eraseK1qPresentationRelatedNormalizes
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qTerm signature
        (k1qPresentationRelatedNormalizes signature symbol scope) =
      k1qWeakenClosedTerm
        (signature.presentation symbol).relatedNormalizes scope :=
  eraseK1qWeakenEmbeddedClosedTerm signature
    (signature.presentation symbol).relatedNormalizes scope

theorem eraseK1qPresentationSameNormalRelates
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) (scope : Nat) :
    eraseK1qTerm signature
        (k1qPresentationSameNormalRelates signature symbol scope) =
      k1qWeakenClosedTerm
        (signature.presentation symbol).sameNormalRelates scope :=
  eraseK1qWeakenEmbeddedClosedTerm signature
    (signature.presentation symbol).sameNormalRelates scope

/-- Erasure of the explicit class-beta witness preserves the exact retained
provenance: normalization, representation, the right-inverse witness and the
completeness witness are the very terms consumed by `respects`. -/
theorem eraseK1qQuotientClassBetaProof
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (respects source : K1qRawTerm signature scope) :
    let normalized : K1pRawTerm base.signature scope := .application
      (k1qWeakenClosedTerm (signature.presentation symbol).normalize scope)
      (eraseK1qTerm signature source)
    let represented : K1pRawTerm base.signature scope := .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representative scope)
      normalized
    let rightInverseProof : K1pRawTerm base.signature scope := .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representativeNormalizes scope)
      normalized
    let relatedProof : K1pRawTerm base.signature scope := .application
      (.application
        (.application
          (k1qWeakenClosedTerm
            (signature.presentation symbol).sameNormalRelates scope)
          represented)
        (eraseK1qTerm signature source))
      rightInverseProof
    eraseK1qTerm signature
        (quotientClassBetaProof signature symbol respects source) =
      .application
        (.application
          (.application (eraseK1qTerm signature respects) represented)
          (eraseK1qTerm signature source))
        relatedProof := by
  unfold quotientClassBetaProof
  simp only [eraseK1qTerm]
  rw [eraseK1qPresentationNormalize]
  rw [eraseK1qPresentationRepresentative]
  rw [eraseK1qPresentationRepresentativeNormalizes]
  rw [eraseK1qPresentationSameNormalRelates]

/-- Exact base type of a candidate factorization after erasure. -/
theorem eraseK1qQuotientFactorizationCandidateType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (result : K1qRawType signature scope) :
    eraseK1qType signature
        (quotientFactorizationCandidateType signature symbol result) =
      .pi
        (k1qWeakenClosedType (signature.presentation symbol).normal scope)
        ((eraseK1qType signature result).rename
          (K1pRenaming.weaken scope)) := by
  unfold quotientFactorizationCandidateType k1qLiftType
  rw [eraseK1qType]
  rw [eraseK1qPresentationNormal]
  rw [eraseK1qType_rename]
  rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]

/-- Exact base term of the canonical factorization value after erasure. -/
theorem eraseK1qQuotientCanonicalFactorizationValue
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (map normal : K1qRawTerm signature scope) :
    eraseK1qTerm signature
        (quotientCanonicalFactorizationValue signature symbol map normal) =
      .application (eraseK1qTerm signature map)
        (.application
          (k1qWeakenClosedTerm
            (signature.presentation symbol).representative scope)
          (eraseK1qTerm signature normal)) := by
  unfold quotientCanonicalFactorizationValue
  simp only [eraseK1qTerm]
  rw [eraseK1qPresentationRepresentative]

/-- Exact erased body of the pointwise commutation certificate. -/
theorem eraseK1qQuotientFactorizationCommutesType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate : K1qRawTerm signature scope) :
    let source :=
      k1qWeakenClosedType (signature.presentation symbol).source scope
    let normalize :=
      k1qWeakenClosedTerm (signature.presentation symbol).normalize scope
    let sourceValue : K1pRawTerm base.signature (scope + 1) :=
      .variable ⟨0, Nat.zero_lt_succ scope⟩
    eraseK1qType signature
        (quotientFactorizationCommutesType signature symbol result map
          candidate) =
      .pi source
        (.identity
          ((eraseK1qType signature result).rename
            (K1pRenaming.weaken scope))
          (.application
            ((eraseK1qTerm signature candidate).rename
              (K1pRenaming.weaken scope))
            (.application
              (normalize.rename (K1pRenaming.weaken scope)) sourceValue))
          (.application
            ((eraseK1qTerm signature map).rename
              (K1pRenaming.weaken scope))
            sourceValue)) := by
  unfold quotientFactorizationCommutesType k1qLiftType k1qLiftTerm
  simp only [eraseK1qType, eraseK1qTerm]
  rw [eraseK1qPresentationSource]
  rw [eraseK1qType_rename]
  rw [eraseK1qTerm_rename, eraseK1qTerm_rename, eraseK1qTerm_rename]
  rw [eraseK1qPresentationNormalize]
  repeat' rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]

/-- Exact erased motive used by pointwise factorization uniqueness. -/
theorem eraseK1qQuotientFactorizationUniquenessMotive
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate normal : K1qRawTerm signature scope) :
    let endpoint : K1pRawTerm base.signature (scope + 2) :=
      .variable ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ scope)⟩
    let canonical : K1pRawTerm base.signature scope :=
      .application (eraseK1qTerm signature map)
      (.application
        (k1qWeakenClosedTerm
          (signature.presentation symbol).representative scope)
        (eraseK1qTerm signature normal))
    eraseK1qType signature
        (quotientFactorizationUniquenessMotive signature symbol result map
          candidate normal) =
      .identity
        (((eraseK1qType signature result).rename
          (K1pRenaming.weaken scope)).rename
            (K1pRenaming.weaken (scope + 1)))
        (.application
          (((eraseK1qTerm signature candidate).rename
            (K1pRenaming.weaken scope)).rename
              (K1pRenaming.weaken (scope + 1)))
          endpoint)
        ((canonical.rename (K1pRenaming.weaken scope)).rename
          (K1pRenaming.weaken (scope + 1))) := by
  unfold quotientFactorizationUniquenessMotive
    quotientCanonicalFactorizationValue k1qLiftType k1qLiftTerm
  simp only [eraseK1qType, eraseK1qTerm]
  rw [eraseK1qType_rename, eraseK1qType_rename]
  repeat' rw [eraseK1qTerm_rename]
  simp only [eraseK1qTerm]
  rw [eraseK1qPresentationRepresentative]
  repeat' rw [k1pRenaming_weaken_eq_k1qRenaming_weaken]

/-- The corrected based reflexive case of the uniqueness motive is exactly
the commutation identity at the normalized representative. -/
theorem eraseK1qQuotientFactorizationReflexiveType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate normal : K1qRawTerm signature scope) :
    let representative : K1pRawTerm base.signature scope := .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representative scope)
      (eraseK1qTerm signature normal)
    let normalizedRepresentative : K1pRawTerm base.signature scope :=
      .application
        (k1qWeakenClosedTerm
          (signature.presentation symbol).normalize scope)
        representative
    K1pRuleSupport.identityReflexiveType
        (eraseK1qType signature
          (quotientFactorizationUniquenessMotive signature symbol result map
            candidate normal))
        normalizedRepresentative =
      .identity (eraseK1qType signature result)
        (.application (eraseK1qTerm signature candidate)
          normalizedRepresentative)
        (.application (eraseK1qTerm signature map)
          representative) := by
  unfold K1pRuleSupport.identityReflexiveType
    quotientFactorizationUniquenessMotive
  simp only [K1pRawType.instantiateTwo, K1pRawType.substitute,
    K1pRawTerm.substitute, eraseK1qType, eraseK1qTerm,
    k1qLiftType, k1qLiftTerm]
  rw [eraseK1qType_rename, eraseK1qType_rename]
  repeat' rw [eraseK1qTerm_rename]
  repeat' rw [← k1pRenaming_weaken_eq_k1qRenaming_weaken]
  rw [K1pRawType.substitute_instantiateTwo_after_weakenTwo]
  rw [K1pRawTerm.substitute_instantiateTwo_after_weakenTwo]
  simp only [K1pSubstitution.instantiateTwo]
  rw [K1pRawTerm.substitute_instantiateTwo_after_weakenTwo]
  rw [eraseK1qQuotientCanonicalFactorizationValue]

/-- The result of the uniqueness motive at the received normal form and the
retained right-inverse path is the erased pointwise uniqueness identity. -/
theorem eraseK1qQuotientFactorizationResultType
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate normal : K1qRawTerm signature scope)
    (rightInverse : K1pRawTerm base.signature scope) :
    K1pRuleSupport.identityResultType
        (eraseK1qType signature
          (quotientFactorizationUniquenessMotive signature symbol result map
            candidate normal))
        (eraseK1qTerm signature normal) rightInverse =
      eraseK1qType signature
        (.identity result (.application candidate normal)
          (quotientCanonicalFactorizationValue signature symbol map normal)) := by
  unfold K1pRuleSupport.identityResultType
    quotientFactorizationUniquenessMotive
  simp only [K1pRawType.instantiateTwo, K1pRawType.substitute,
    K1pRawTerm.substitute, eraseK1qType, eraseK1qTerm,
    k1qLiftType, k1qLiftTerm]
  rw [eraseK1qType_rename, eraseK1qType_rename]
  repeat' rw [eraseK1qTerm_rename]
  repeat' rw [← k1pRenaming_weaken_eq_k1qRenaming_weaken]
  rw [K1pRawType.substitute_instantiateTwo_after_weakenTwo]
  rw [K1pRawTerm.substitute_instantiateTwo_after_weakenTwo]
  simp only [K1pSubstitution.instantiateTwo]
  rw [K1pRawTerm.substitute_instantiateTwo_after_weakenTwo]

/-- Erasure exposes the exact based `J` term used by pointwise quotient
factorization uniqueness. -/
theorem eraseK1qQuotientFactorizationUniqueProof
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (symbol : Fin signature.presentationCount) {scope : Nat}
    (result : K1qRawType signature scope)
    (map candidate commutes normal : K1qRawTerm signature scope) :
    let representative := .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representative scope)
      (eraseK1qTerm signature normal)
    let normalizedRepresentative := .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).normalize scope)
      representative
    let rightInverse := .application
      (k1qWeakenClosedTerm
        (signature.presentation symbol).representativeNormalizes scope)
      (eraseK1qTerm signature normal)
    eraseK1qTerm signature
        (quotientFactorizationUniqueProof signature symbol result map
          candidate commutes normal) =
      .identityElim
        (eraseK1qType signature
          (quotientFactorizationUniquenessMotive signature symbol result map
            candidate normal))
        (.application (eraseK1qTerm signature commutes) representative)
        normalizedRepresentative (eraseK1qTerm signature normal)
        rightInverse := by
  unfold quotientFactorizationUniqueProof
  simp only [eraseK1qTerm]
  rw [eraseK1qPresentationRepresentative]
  rw [eraseK1qPresentationNormalize]
  rw [eraseK1qPresentationRepresentativeNormalizes]

theorem eraseK1qContext_embedK1p
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    {scope : Nat} (context : K1pContext base.signature scope) :
    eraseK1qContext signature (embedK1pContext signature context) = context :=
  match context with
  | .empty => rfl
  | .extend previous type =>
      twoArgumentExact K1pContext.extend
        (eraseK1qContext_embedK1p signature previous)
        (eraseK1qType_embedK1p signature type)

theorem eraseK1qJudgment_embedK1p
    {base : ReconstructibleTheory} (signature : K1qSignature base)
    (judgment : K1pJudgment base.signature) :
    eraseK1qJudgment signature (embedK1pJudgment signature judgment) =
      judgment := by
  cases judgment <;>
    dsimp only [eraseK1qJudgment, embedK1pJudgment]
  all_goals
    repeat
      first
      | rw [eraseK1qContext_embedK1p]
      | rw [eraseK1qType_embedK1p]
      | rw [eraseK1qTerm_embedK1p]
      | rw [eraseK1qPolynomial_embedK1p]
      | rfl

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qClosedRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedType_eq_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedTerm_eq_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedTerm_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qRelationArguments
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPolynomial
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qType_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qTerm_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qRelationArguments_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPolynomial_rename
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qSubstitution_lift
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedTerm_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qWeakenClosedFunctionType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qType_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qTerm_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qRelationArguments_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPolynomial_substitute
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qInstantiate_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qInstantiateTwo_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qType_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qTerm_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qType_instantiateTwo
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPolynomial_action
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qContext
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qContext_append
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qFinCasesExact
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qLookupErasureReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.k1qLookupErasureReceipt
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientMapType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qLiftType_instantiate
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qJudgment
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qRelationArguments_formationPremises
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qIdentityMotiveContext
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qIdentityReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qIdentityResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qWRecursiveFunction
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPolynomialProductMapResult
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qType_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qTerm_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qRelationArguments_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPolynomial_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qContext_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qJudgment_embedK1p
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qWeakenEmbeddedClosedType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qWeakenEmbeddedClosedTerm
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationSource
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationNormal
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationRelated
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qWidenTernaryVariable
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qLeftUnderRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qRightUnderRelation
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationNormalize
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationRepresentative
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationRepresentativeNormalizes
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationRelatedNormalizes
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qPresentationSameNormalRelates
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientClassBetaProof
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientFactorizationCandidateType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientCanonicalFactorizationValue
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientFactorizationCommutesType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientFactorizationUniquenessMotive
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientFactorizationReflexiveType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientFactorizationResultType
#print axioms ConstitutiveSearch.TheoryReconstruction.eraseK1qQuotientFactorizationUniqueProof
/- AXIOM_AUDIT_END -/
