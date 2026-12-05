import ConstitutiveCircularity.Theory.Reconstruction.Quotient.Substitution

/-!
# Structural laws of the `K1q` syntax

The laws are proved on the intrinsically scoped formations themselves.  They
are pointwise in renamings and substitutions, so no equality of functions and
no extensionality principle is used.  In particular, substitution by a
renaming is proved to be the structural renaming already defined upstream,
and identity substitution is then obtained from that exact comparison.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace TheoryReconstruction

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

theorem K1qRenaming.lift_pointwise
    {source target : Nat}
    (left right : K1qRenaming source target)
    (pointwise : (index : Fin source) → left index = right index)
    (index : Fin (source + 1)) :
    left.lift index = right.lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact congrArg Fin.succ
        (pointwise ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

theorem K1qRenaming.lift_identity
    {scope : Nat} (index : Fin (scope + 1)) :
    (K1qRenaming.identity scope).lift index = index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

set_option linter.defProp false in
mutual
  def K1qRawType.rename_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (left right : K1qRenaming source target)
      (pointwise : (index : Fin source) → left index = right index)
      (type : K1qRawType signature source) :
      type.rename left = type.rename right :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi
          (domain.rename_congr left right pointwise)
          (codomain.rename_congr left.lift right.lift
            (K1qRenaming.lift_pointwise left right pointwise))
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma
          (domain.rename_congr left right pointwise)
          (codomain.rename_congr left.lift right.lift
            (K1qRenaming.lift_pointwise left right pointwise))
    | .sum first second =>
        twoArgumentExact K1qRawType.sum
          (first.rename_congr left right pointwise)
          (second.rename_congr left right pointwise)
    | .identity type first second =>
        threeArgumentExact K1qRawType.identity
          (type.rename_congr left right pointwise)
          (first.rename_congr left right pointwise)
          (second.rename_congr left right pointwise)
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol)
          (arguments.rename_congr left right pointwise)
    | .w code => congrArg K1qRawType.w
        (code.rename_congr left right pointwise)
    | .quotient _ => rfl

  def K1qRawTerm.rename_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (left right : K1qRenaming source target)
      (pointwise : (index : Fin source) → left index = right index)
      (term : K1qRawTerm signature source) :
      term.rename left = term.rename right :=
    match term with
    | .variable index => congrArg K1qRawTerm.variable (pointwise index)
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim
          (motive.rename_congr left right pointwise)
          (absurd.rename_congr left right pointwise)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim
          (result.rename_congr left right pointwise)
          (case.rename_congr left right pointwise)
          (scrutinee.rename_congr left right pointwise)
    | .unitIntro => rfl
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction
          (domain.rename_congr left right pointwise)
          (body.rename_congr left.lift right.lift
            (K1qRenaming.lift_pointwise left right pointwise))
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application
          (function.rename_congr left right pointwise)
          (argument.rename_congr left right pointwise)
    | .pair first second =>
        twoArgumentExact K1qRawTerm.pair
          (first.rename_congr left right pointwise)
          (second.rename_congr left right pointwise)
    | .first pair => congrArg K1qRawTerm.first
        (pair.rename_congr left right pointwise)
    | .second pair => congrArg K1qRawTerm.second
        (pair.rename_congr left right pointwise)
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left
          (rightType.rename_congr left right pointwise)
          (value.rename_congr left right pointwise)
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right
          (leftType.rename_congr left right pointwise)
          (value.rename_congr left right pointwise)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim
          (result.rename_congr left right pointwise)
          (scrutinee.rename_congr left right pointwise)
          (leftCase.rename_congr left.lift right.lift
            (K1qRenaming.lift_pointwise left right pointwise))
          (rightCase.rename_congr left.lift right.lift
            (K1qRenaming.lift_pointwise left right pointwise))
    | .refl value => congrArg K1qRawTerm.refl
        (value.rename_congr left right pointwise)
    | .identityElim motive reflexiveCase first second proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          (motive.rename_congr left.lift.lift right.lift.lift
            (K1qRenaming.lift_pointwise left.lift right.lift
              (K1qRenaming.lift_pointwise left right pointwise)))
          (reflexiveCase.rename_congr left right pointwise)
          (first.rename_congr left right pointwise)
          (second.rename_congr left right pointwise)
          (proof.rename_congr left right pointwise)
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup
          (code.rename_congr left right pointwise)
          (layer.rename_congr left right pointwise)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap
          (code.rename_congr left right pointwise)
          (sourceType.rename_congr left right pointwise)
          (targetType.rename_congr left right pointwise)
          (function.rename_congr left right pointwise)
          (layer.rename_congr left right pointwise)
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec
          (code.rename_congr left right pointwise)
          (motive.rename_congr left right pointwise)
          (step.rename_congr left right pointwise)
          (tree.rename_congr left right pointwise)
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol)
          (source.rename_congr left right pointwise)
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol)
          (normal.rename_congr left right pointwise)
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol)
          (quotient.rename_congr left right pointwise)
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          (result.rename_congr left right pointwise)
          (map.rename_congr left right pointwise)
          (respects.rename_congr left right pointwise)
          (quotient.rename_congr left right pointwise)
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          (first.rename_congr left right pointwise)
          (second.rename_congr left right pointwise)
          (witness.rename_congr left right pointwise)

  def K1qRelationArguments.rename_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target arity : Nat}
      (left right : K1qRenaming source target)
      (pointwise : (index : Fin source) → left index = right index)
      (arguments : K1qRelationArguments signature source arity) :
      arguments.rename left = arguments.rename right :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons
          (type.rename_congr left right pointwise)
          (term.rename_congr left right pointwise)
          (tail.rename_congr left right pointwise)

  def K1qPolynomialCode.rename_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (left right : K1qRenaming source target)
      (pointwise : (index : Fin source) → left index = right index)
      (code : K1qPolynomialCode signature source) :
      code.rename left = code.rename right :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        (type.rename_congr left right pointwise)
    | .recursive => rfl
    | .sum first second =>
        twoArgumentExact K1qPolynomialCode.sum
          (first.rename_congr left right pointwise)
          (second.rename_congr left right pointwise)
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product
          (domain.rename_congr left right pointwise)
          (body.rename_congr left.lift right.lift
            (K1qRenaming.lift_pointwise left right pointwise))
end

set_option linter.defProp false in
mutual
  def K1qRawType.rename_identity
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
      (type : K1qRawType signature scope) :
      type.rename (K1qRenaming.identity scope) = type :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi domain.rename_identity
          ((codomain.rename_congr
            (K1qRenaming.identity scope).lift
            (K1qRenaming.identity (scope + 1))
            K1qRenaming.lift_identity).trans codomain.rename_identity)
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma domain.rename_identity
          ((codomain.rename_congr
            (K1qRenaming.identity scope).lift
            (K1qRenaming.identity (scope + 1))
            K1qRenaming.lift_identity).trans codomain.rename_identity)
    | .sum first second =>
        twoArgumentExact K1qRawType.sum first.rename_identity
          second.rename_identity
    | .identity type first second =>
        threeArgumentExact K1qRawType.identity type.rename_identity
          first.rename_identity second.rename_identity
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol) arguments.rename_identity
    | .w code => congrArg K1qRawType.w code.rename_identity
    | .quotient _ => rfl

  def K1qRawTerm.rename_identity
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
      (term : K1qRawTerm signature scope) :
      term.rename (K1qRenaming.identity scope) = term :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim motive.rename_identity
          absurd.rename_identity
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim result.rename_identity
          case.rename_identity scrutinee.rename_identity
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction domain.rename_identity
          ((body.rename_congr
            (K1qRenaming.identity scope).lift
            (K1qRenaming.identity (scope + 1))
            K1qRenaming.lift_identity).trans body.rename_identity)
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application function.rename_identity
          argument.rename_identity
    | .pair first second =>
        twoArgumentExact K1qRawTerm.pair first.rename_identity
          second.rename_identity
    | .first pair => congrArg K1qRawTerm.first pair.rename_identity
    | .second pair => congrArg K1qRawTerm.second pair.rename_identity
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left rightType.rename_identity
          value.rename_identity
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right leftType.rename_identity
          value.rename_identity
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim result.rename_identity
          scrutinee.rename_identity
          ((leftCase.rename_congr
            (K1qRenaming.identity scope).lift
            (K1qRenaming.identity (scope + 1))
            K1qRenaming.lift_identity).trans leftCase.rename_identity)
          ((rightCase.rename_congr
            (K1qRenaming.identity scope).lift
            (K1qRenaming.identity (scope + 1))
            K1qRenaming.lift_identity).trans rightCase.rename_identity)
    | .refl value => congrArg K1qRawTerm.refl value.rename_identity
    | .identityElim motive reflexiveCase first second proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          ((motive.rename_congr
            (K1qRenaming.identity scope).lift.lift
            (K1qRenaming.identity (scope + 2))
            (fun index =>
              (K1qRenaming.lift_pointwise
                (K1qRenaming.identity scope).lift
                (K1qRenaming.identity (scope + 1))
                K1qRenaming.lift_identity index).trans
                (K1qRenaming.lift_identity index))).trans
              motive.rename_identity)
          reflexiveCase.rename_identity
          first.rename_identity second.rename_identity proof.rename_identity
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup code.rename_identity
          layer.rename_identity
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap code.rename_identity
          sourceType.rename_identity targetType.rename_identity
          function.rename_identity layer.rename_identity
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec code.rename_identity
          motive.rename_identity step.rename_identity tree.rename_identity
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol) source.rename_identity
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol) normal.rename_identity
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol) quotient.rename_identity
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          result.rename_identity map.rename_identity respects.rename_identity
          quotient.rename_identity
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          first.rename_identity second.rename_identity witness.rename_identity

  def K1qRelationArguments.rename_identity
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope arity : Nat}
      (arguments : K1qRelationArguments signature scope arity) :
      arguments.rename (K1qRenaming.identity scope) = arguments :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons type.rename_identity
          term.rename_identity tail.rename_identity

  def K1qPolynomialCode.rename_identity
      {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
      (code : K1qPolynomialCode signature scope) :
      code.rename (K1qRenaming.identity scope) = code :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        type.rename_identity
    | .recursive => rfl
    | .sum first second =>
        twoArgumentExact K1qPolynomialCode.sum first.rename_identity
          second.rename_identity
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product domain.rename_identity
          ((body.rename_congr
            (K1qRenaming.identity scope).lift
            (K1qRenaming.identity (scope + 1))
            K1qRenaming.lift_identity).trans body.rename_identity)
end

theorem K1qRenaming.lift_composition
    {first middle last : Nat}
    (left : K1qRenaming first middle)
    (right : K1qRenaming middle last)
    (index : Fin (first + 1)) :
    (left.compose right).lift index = left.lift.compose right.lift index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

set_option linter.defProp false in
mutual
  def K1qRawType.rename_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
      (left : K1qRenaming first middle)
      (right : K1qRenaming middle last)
      (type : K1qRawType signature first) :
      (type.rename left).rename right = type.rename (left.compose right) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi
          (domain.rename_composition left right)
          ((codomain.rename_composition left.lift right.lift).trans
            (codomain.rename_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (fun index =>
                (K1qRenaming.lift_composition left right index).symm)))
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma
          (domain.rename_composition left right)
          ((codomain.rename_composition left.lift right.lift).trans
            (codomain.rename_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (fun index =>
                (K1qRenaming.lift_composition left right index).symm)))
    | .sum firstType secondType =>
        twoArgumentExact K1qRawType.sum
          (firstType.rename_composition left right)
          (secondType.rename_composition left right)
    | .identity type firstTerm secondTerm =>
        threeArgumentExact K1qRawType.identity
          (type.rename_composition left right)
          (firstTerm.rename_composition left right)
          (secondTerm.rename_composition left right)
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol)
          (arguments.rename_composition left right)
    | .w code => congrArg K1qRawType.w
        (code.rename_composition left right)
    | .quotient _ => rfl

  def K1qRawTerm.rename_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
      (left : K1qRenaming first middle)
      (right : K1qRenaming middle last)
      (term : K1qRawTerm signature first) :
      (term.rename left).rename right = term.rename (left.compose right) :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim
          (motive.rename_composition left right)
          (absurd.rename_composition left right)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim
          (result.rename_composition left right)
          (case.rename_composition left right)
          (scrutinee.rename_composition left right)
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction
          (domain.rename_composition left right)
          ((body.rename_composition left.lift right.lift).trans
            (body.rename_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (fun index =>
                (K1qRenaming.lift_composition left right index).symm)))
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application
          (function.rename_composition left right)
          (argument.rename_composition left right)
    | .pair firstTerm secondTerm =>
        twoArgumentExact K1qRawTerm.pair
          (firstTerm.rename_composition left right)
          (secondTerm.rename_composition left right)
    | .first pair => congrArg K1qRawTerm.first
        (pair.rename_composition left right)
    | .second pair => congrArg K1qRawTerm.second
        (pair.rename_composition left right)
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left
          (rightType.rename_composition left right)
          (value.rename_composition left right)
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right
          (leftType.rename_composition left right)
          (value.rename_composition left right)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim
          (result.rename_composition left right)
          (scrutinee.rename_composition left right)
          ((leftCase.rename_composition left.lift right.lift).trans
            (leftCase.rename_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (fun index =>
                (K1qRenaming.lift_composition left right index).symm)))
          ((rightCase.rename_composition left.lift right.lift).trans
            (rightCase.rename_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (fun index =>
                (K1qRenaming.lift_composition left right index).symm)))
    | .refl value => congrArg K1qRawTerm.refl
        (value.rename_composition left right)
    | .identityElim motive reflexiveCase firstTerm secondTerm proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          ((motive.rename_composition left.lift.lift right.lift.lift).trans
            (motive.rename_congr
              (left.lift.lift.compose right.lift.lift)
              (left.compose right).lift.lift
              (fun index =>
                (K1qRenaming.lift_composition left.lift right.lift index).symm.trans
                  (K1qRenaming.lift_pointwise
                    (left.lift.compose right.lift)
                    (left.compose right).lift
                    (fun inner =>
                      (K1qRenaming.lift_composition left right inner).symm)
                    index))))
          (reflexiveCase.rename_composition left right)
          (firstTerm.rename_composition left right)
          (secondTerm.rename_composition left right)
          (proof.rename_composition left right)
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup
          (code.rename_composition left right)
          (layer.rename_composition left right)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap
          (code.rename_composition left right)
          (sourceType.rename_composition left right)
          (targetType.rename_composition left right)
          (function.rename_composition left right)
          (layer.rename_composition left right)
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec
          (code.rename_composition left right)
          (motive.rename_composition left right)
          (step.rename_composition left right)
          (tree.rename_composition left right)
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol)
          (source.rename_composition left right)
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol)
          (normal.rename_composition left right)
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol)
          (quotient.rename_composition left right)
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          (result.rename_composition left right)
          (map.rename_composition left right)
          (respects.rename_composition left right)
          (quotient.rename_composition left right)
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          (first.rename_composition left right)
          (second.rename_composition left right)
          (witness.rename_composition left right)

  def K1qRelationArguments.rename_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last arity : Nat}
      (left : K1qRenaming first middle)
      (right : K1qRenaming middle last)
      (arguments : K1qRelationArguments signature first arity) :
      (arguments.rename left).rename right =
        arguments.rename (left.compose right) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons
          (type.rename_composition left right)
          (term.rename_composition left right)
          (tail.rename_composition left right)

  def K1qPolynomialCode.rename_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
      (left : K1qRenaming first middle)
      (right : K1qRenaming middle last)
      (code : K1qPolynomialCode signature first) :
      (code.rename left).rename right = code.rename (left.compose right) :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        (type.rename_composition left right)
    | .recursive => rfl
    | .sum firstCode secondCode =>
        twoArgumentExact K1qPolynomialCode.sum
          (firstCode.rename_composition left right)
          (secondCode.rename_composition left right)
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product
          (domain.rename_composition left right)
          ((body.rename_composition left.lift right.lift).trans
            (body.rename_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (fun index =>
                (K1qRenaming.lift_composition left right index).symm)))
end

theorem K1qSubstitution.lift_pointwise
    {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
    (left right : K1qSubstitution signature source target)
    (pointwise : (index : Fin source) → left index = right index)
    (index : Fin (source + 1)) :
    left.lift index = right.lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      exact congrArg
        (fun term => term.rename (K1qRenaming.weaken target))
        (pointwise ⟨value, Nat.lt_of_succ_lt_succ bound⟩)

set_option linter.defProp false in
mutual
  def K1qRawType.substitute_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (left right : K1qSubstitution signature source target)
      (pointwise : (index : Fin source) → left index = right index)
      (type : K1qRawType signature source) :
      type.substitute left = type.substitute right :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi
          (domain.substitute_congr left right pointwise)
          (codomain.substitute_congr left.lift right.lift
            (K1qSubstitution.lift_pointwise left right pointwise))
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma
          (domain.substitute_congr left right pointwise)
          (codomain.substitute_congr left.lift right.lift
            (K1qSubstitution.lift_pointwise left right pointwise))
    | .sum first second =>
        twoArgumentExact K1qRawType.sum
          (first.substitute_congr left right pointwise)
          (second.substitute_congr left right pointwise)
    | .identity type first second =>
        threeArgumentExact K1qRawType.identity
          (type.substitute_congr left right pointwise)
          (first.substitute_congr left right pointwise)
          (second.substitute_congr left right pointwise)
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol)
          (arguments.substitute_congr left right pointwise)
    | .w code => congrArg K1qRawType.w
        (code.substitute_congr left right pointwise)
    | .quotient _ => rfl

  def K1qRawTerm.substitute_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (left right : K1qSubstitution signature source target)
      (pointwise : (index : Fin source) → left index = right index)
      (term : K1qRawTerm signature source) :
      term.substitute left = term.substitute right :=
    match term with
    | .variable index => pointwise index
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim
          (motive.substitute_congr left right pointwise)
          (absurd.substitute_congr left right pointwise)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim
          (result.substitute_congr left right pointwise)
          (case.substitute_congr left right pointwise)
          (scrutinee.substitute_congr left right pointwise)
    | .unitIntro => rfl
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction
          (domain.substitute_congr left right pointwise)
          (body.substitute_congr left.lift right.lift
            (K1qSubstitution.lift_pointwise left right pointwise))
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application
          (function.substitute_congr left right pointwise)
          (argument.substitute_congr left right pointwise)
    | .pair first second =>
        twoArgumentExact K1qRawTerm.pair
          (first.substitute_congr left right pointwise)
          (second.substitute_congr left right pointwise)
    | .first pair => congrArg K1qRawTerm.first
        (pair.substitute_congr left right pointwise)
    | .second pair => congrArg K1qRawTerm.second
        (pair.substitute_congr left right pointwise)
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left
          (rightType.substitute_congr left right pointwise)
          (value.substitute_congr left right pointwise)
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right
          (leftType.substitute_congr left right pointwise)
          (value.substitute_congr left right pointwise)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim
          (result.substitute_congr left right pointwise)
          (scrutinee.substitute_congr left right pointwise)
          (leftCase.substitute_congr left.lift right.lift
            (K1qSubstitution.lift_pointwise left right pointwise))
          (rightCase.substitute_congr left.lift right.lift
            (K1qSubstitution.lift_pointwise left right pointwise))
    | .refl value => congrArg K1qRawTerm.refl
        (value.substitute_congr left right pointwise)
    | .identityElim motive reflexiveCase first second proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          (motive.substitute_congr left.lift.lift right.lift.lift
            (K1qSubstitution.lift_pointwise left.lift right.lift
              (K1qSubstitution.lift_pointwise left right pointwise)))
          (reflexiveCase.substitute_congr left right pointwise)
          (first.substitute_congr left right pointwise)
          (second.substitute_congr left right pointwise)
          (proof.substitute_congr left right pointwise)
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup
          (code.substitute_congr left right pointwise)
          (layer.substitute_congr left right pointwise)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap
          (code.substitute_congr left right pointwise)
          (sourceType.substitute_congr left right pointwise)
          (targetType.substitute_congr left right pointwise)
          (function.substitute_congr left right pointwise)
          (layer.substitute_congr left right pointwise)
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec
          (code.substitute_congr left right pointwise)
          (motive.substitute_congr left right pointwise)
          (step.substitute_congr left right pointwise)
          (tree.substitute_congr left right pointwise)
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol)
          (source.substitute_congr left right pointwise)
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol)
          (normal.substitute_congr left right pointwise)
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol)
          (quotient.substitute_congr left right pointwise)
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          (result.substitute_congr left right pointwise)
          (map.substitute_congr left right pointwise)
          (respects.substitute_congr left right pointwise)
          (quotient.substitute_congr left right pointwise)
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          (first.substitute_congr left right pointwise)
          (second.substitute_congr left right pointwise)
          (witness.substitute_congr left right pointwise)

  def K1qRelationArguments.substitute_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target arity : Nat}
      (left right : K1qSubstitution signature source target)
      (pointwise : (index : Fin source) → left index = right index)
      (arguments : K1qRelationArguments signature source arity) :
      arguments.substitute left = arguments.substitute right :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons
          (type.substitute_congr left right pointwise)
          (term.substitute_congr left right pointwise)
          (tail.substitute_congr left right pointwise)

  def K1qPolynomialCode.substitute_congr
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (left right : K1qSubstitution signature source target)
      (pointwise : (index : Fin source) → left index = right index)
      (code : K1qPolynomialCode signature source) :
      code.substitute left = code.substitute right :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        (type.substitute_congr left right pointwise)
    | .recursive => rfl
    | .sum first second =>
        twoArgumentExact K1qPolynomialCode.sum
          (first.substitute_congr left right pointwise)
          (second.substitute_congr left right pointwise)
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product
          (domain.substitute_congr left right pointwise)
          (body.substitute_congr left.lift right.lift
            (K1qSubstitution.lift_pointwise left right pointwise))
end

theorem K1qSubstitution.lift_ofRenaming
    {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
    (rho : K1qRenaming source target)
    (index : Fin (source + 1)) :
    (rho.toSubstitution (signature := signature)).lift index =
      rho.lift.toSubstitution index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

set_option linter.defProp false in
mutual
  def K1qRawType.substitute_ofRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (rho : K1qRenaming source target)
      (type : K1qRawType signature source) :
      type.substitute rho.toSubstitution = type.rename rho :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi
          (domain.substitute_ofRenaming rho)
          ((codomain.substitute_congr
            (rho.toSubstitution (signature := signature)).lift
            rho.lift.toSubstitution
            (K1qSubstitution.lift_ofRenaming rho)).trans
            (codomain.substitute_ofRenaming rho.lift))
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma
          (domain.substitute_ofRenaming rho)
          ((codomain.substitute_congr
            (rho.toSubstitution (signature := signature)).lift
            rho.lift.toSubstitution
            (K1qSubstitution.lift_ofRenaming rho)).trans
            (codomain.substitute_ofRenaming rho.lift))
    | .sum first second =>
        twoArgumentExact K1qRawType.sum
          (first.substitute_ofRenaming rho)
          (second.substitute_ofRenaming rho)
    | .identity type first second =>
        threeArgumentExact K1qRawType.identity
          (type.substitute_ofRenaming rho)
          (first.substitute_ofRenaming rho)
          (second.substitute_ofRenaming rho)
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol)
          (arguments.substitute_ofRenaming rho)
    | .w code => congrArg K1qRawType.w
        (code.substitute_ofRenaming rho)
    | .quotient _ => rfl

  def K1qRawTerm.substitute_ofRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (rho : K1qRenaming source target)
      (term : K1qRawTerm signature source) :
      term.substitute rho.toSubstitution = term.rename rho :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim
          (motive.substitute_ofRenaming rho)
          (absurd.substitute_ofRenaming rho)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim
          (result.substitute_ofRenaming rho)
          (case.substitute_ofRenaming rho)
          (scrutinee.substitute_ofRenaming rho)
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction
          (domain.substitute_ofRenaming rho)
          ((body.substitute_congr
            (rho.toSubstitution (signature := signature)).lift
            rho.lift.toSubstitution
            (K1qSubstitution.lift_ofRenaming rho)).trans
            (body.substitute_ofRenaming rho.lift))
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application
          (function.substitute_ofRenaming rho)
          (argument.substitute_ofRenaming rho)
    | .pair first second =>
        twoArgumentExact K1qRawTerm.pair
          (first.substitute_ofRenaming rho)
          (second.substitute_ofRenaming rho)
    | .first pair => congrArg K1qRawTerm.first
        (pair.substitute_ofRenaming rho)
    | .second pair => congrArg K1qRawTerm.second
        (pair.substitute_ofRenaming rho)
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left
          (rightType.substitute_ofRenaming rho)
          (value.substitute_ofRenaming rho)
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right
          (leftType.substitute_ofRenaming rho)
          (value.substitute_ofRenaming rho)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim
          (result.substitute_ofRenaming rho)
          (scrutinee.substitute_ofRenaming rho)
          ((leftCase.substitute_congr
            (rho.toSubstitution (signature := signature)).lift
            rho.lift.toSubstitution
            (K1qSubstitution.lift_ofRenaming rho)).trans
            (leftCase.substitute_ofRenaming rho.lift))
          ((rightCase.substitute_congr
            (rho.toSubstitution (signature := signature)).lift
            rho.lift.toSubstitution
            (K1qSubstitution.lift_ofRenaming rho)).trans
            (rightCase.substitute_ofRenaming rho.lift))
    | .refl value => congrArg K1qRawTerm.refl
        (value.substitute_ofRenaming rho)
    | .identityElim motive reflexiveCase first second proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          ((motive.substitute_congr
            (rho.toSubstitution (signature := signature)).lift.lift
            rho.lift.lift.toSubstitution
            (fun index =>
              (K1qSubstitution.lift_pointwise
                (rho.toSubstitution (signature := signature)).lift
                rho.lift.toSubstitution
                (K1qSubstitution.lift_ofRenaming rho) index).trans
                (K1qSubstitution.lift_ofRenaming rho.lift index))).trans
            (motive.substitute_ofRenaming rho.lift.lift))
          (reflexiveCase.substitute_ofRenaming rho)
          (first.substitute_ofRenaming rho)
          (second.substitute_ofRenaming rho)
          (proof.substitute_ofRenaming rho)
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup
          (code.substitute_ofRenaming rho)
          (layer.substitute_ofRenaming rho)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap
          (code.substitute_ofRenaming rho)
          (sourceType.substitute_ofRenaming rho)
          (targetType.substitute_ofRenaming rho)
          (function.substitute_ofRenaming rho)
          (layer.substitute_ofRenaming rho)
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec
          (code.substitute_ofRenaming rho)
          (motive.substitute_ofRenaming rho)
          (step.substitute_ofRenaming rho)
          (tree.substitute_ofRenaming rho)
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol)
          (source.substitute_ofRenaming rho)
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol)
          (normal.substitute_ofRenaming rho)
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol)
          (quotient.substitute_ofRenaming rho)
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          (result.substitute_ofRenaming rho)
          (map.substitute_ofRenaming rho)
          (respects.substitute_ofRenaming rho)
          (quotient.substitute_ofRenaming rho)
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          (first.substitute_ofRenaming rho)
          (second.substitute_ofRenaming rho)
          (witness.substitute_ofRenaming rho)

  def K1qRelationArguments.substitute_ofRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target arity : Nat}
      (rho : K1qRenaming source target)
      (arguments : K1qRelationArguments signature source arity) :
      arguments.substitute rho.toSubstitution =
        arguments.rename rho :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons
          (type.substitute_ofRenaming rho)
          (term.substitute_ofRenaming rho)
          (tail.substitute_ofRenaming rho)

  def K1qPolynomialCode.substitute_ofRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source target : Nat}
      (rho : K1qRenaming source target)
      (code : K1qPolynomialCode signature source) :
      code.substitute rho.toSubstitution = code.rename rho :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        (type.substitute_ofRenaming rho)
    | .recursive => rfl
    | .sum first second =>
        twoArgumentExact K1qPolynomialCode.sum
          (first.substitute_ofRenaming rho)
          (second.substitute_ofRenaming rho)
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product
          (domain.substitute_ofRenaming rho)
          ((body.substitute_congr
            (rho.toSubstitution (signature := signature)).lift
            rho.lift.toSubstitution
            (K1qSubstitution.lift_ofRenaming rho)).trans
            (body.substitute_ofRenaming rho.lift))
end

/-- Reindex the source variables of a substitution by a received renaming. -/
def K1qSubstitution.precomposeRenaming
    {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
    (rho : K1qRenaming source middle)
    (substitution : K1qSubstitution signature middle target) :
    K1qSubstitution signature source target :=
  fun index => substitution (rho index)

/-- Rename every image of a substitution. -/
def K1qSubstitution.renameImages
    {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
    (substitution : K1qSubstitution signature source middle)
    (rho : K1qRenaming middle target) :
    K1qSubstitution signature source target :=
  fun index => (substitution index).rename rho

theorem K1qSubstitution.lift_afterRenaming
    {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
    (rho : K1qRenaming source middle)
    (substitution : K1qSubstitution signature middle target)
    (index : Fin (source + 1)) :
    substitution.lift (rho.lift index) =
      (K1qSubstitution.precomposeRenaming rho substitution).lift index := by
  rcases index with ⟨value, bound⟩
  cases value <;> rfl

set_option linter.defProp false in
mutual
  def K1qRawType.substitute_afterRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
      (rho : K1qRenaming source middle)
      (substitution : K1qSubstitution signature middle target)
      (type : K1qRawType signature source) :
      (type.rename rho).substitute substitution =
        type.substitute (K1qSubstitution.precomposeRenaming rho substitution) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi
          (domain.substitute_afterRenaming rho substitution)
          ((codomain.substitute_afterRenaming rho.lift
            substitution.lift).trans
            (codomain.substitute_congr
              (fun index => substitution.lift (rho.lift index))
              (K1qSubstitution.precomposeRenaming rho substitution).lift
              (K1qSubstitution.lift_afterRenaming rho substitution)))
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma
          (domain.substitute_afterRenaming rho substitution)
          ((codomain.substitute_afterRenaming rho.lift
            substitution.lift).trans
            (codomain.substitute_congr
              (fun index => substitution.lift (rho.lift index))
              (K1qSubstitution.precomposeRenaming rho substitution).lift
              (K1qSubstitution.lift_afterRenaming rho substitution)))
    | .sum first second =>
        twoArgumentExact K1qRawType.sum
          (first.substitute_afterRenaming rho substitution)
          (second.substitute_afterRenaming rho substitution)
    | .identity type first second =>
        threeArgumentExact K1qRawType.identity
          (type.substitute_afterRenaming rho substitution)
          (first.substitute_afterRenaming rho substitution)
          (second.substitute_afterRenaming rho substitution)
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol)
          (arguments.substitute_afterRenaming rho substitution)
    | .w code => congrArg K1qRawType.w
        (code.substitute_afterRenaming rho substitution)
    | .quotient _ => rfl

  def K1qRawTerm.substitute_afterRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
      (rho : K1qRenaming source middle)
      (substitution : K1qSubstitution signature middle target)
      (term : K1qRawTerm signature source) :
      (term.rename rho).substitute substitution =
        term.substitute (K1qSubstitution.precomposeRenaming rho substitution) :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim
          (motive.substitute_afterRenaming rho substitution)
          (absurd.substitute_afterRenaming rho substitution)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim
          (result.substitute_afterRenaming rho substitution)
          (case.substitute_afterRenaming rho substitution)
          (scrutinee.substitute_afterRenaming rho substitution)
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction
          (domain.substitute_afterRenaming rho substitution)
          ((body.substitute_afterRenaming rho.lift substitution.lift).trans
            (body.substitute_congr
              (fun index => substitution.lift (rho.lift index))
              (K1qSubstitution.precomposeRenaming rho substitution).lift
              (K1qSubstitution.lift_afterRenaming rho substitution)))
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application
          (function.substitute_afterRenaming rho substitution)
          (argument.substitute_afterRenaming rho substitution)
    | .pair first second =>
        twoArgumentExact K1qRawTerm.pair
          (first.substitute_afterRenaming rho substitution)
          (second.substitute_afterRenaming rho substitution)
    | .first pair => congrArg K1qRawTerm.first
        (pair.substitute_afterRenaming rho substitution)
    | .second pair => congrArg K1qRawTerm.second
        (pair.substitute_afterRenaming rho substitution)
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left
          (rightType.substitute_afterRenaming rho substitution)
          (value.substitute_afterRenaming rho substitution)
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right
          (leftType.substitute_afterRenaming rho substitution)
          (value.substitute_afterRenaming rho substitution)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim
          (result.substitute_afterRenaming rho substitution)
          (scrutinee.substitute_afterRenaming rho substitution)
          ((leftCase.substitute_afterRenaming rho.lift
            substitution.lift).trans
            (leftCase.substitute_congr
              (fun index => substitution.lift (rho.lift index))
              (K1qSubstitution.precomposeRenaming rho substitution).lift
              (K1qSubstitution.lift_afterRenaming rho substitution)))
          ((rightCase.substitute_afterRenaming rho.lift
            substitution.lift).trans
            (rightCase.substitute_congr
              (fun index => substitution.lift (rho.lift index))
              (K1qSubstitution.precomposeRenaming rho substitution).lift
              (K1qSubstitution.lift_afterRenaming rho substitution)))
    | .refl value => congrArg K1qRawTerm.refl
        (value.substitute_afterRenaming rho substitution)
    | .identityElim motive reflexiveCase first second proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          ((motive.substitute_afterRenaming rho.lift.lift
            substitution.lift.lift).trans
            (motive.substitute_congr
              (fun index => substitution.lift.lift (rho.lift.lift index))
              (K1qSubstitution.precomposeRenaming rho substitution).lift.lift
              (fun index =>
                (K1qSubstitution.lift_afterRenaming rho.lift
                  substitution.lift index).trans
                  (K1qSubstitution.lift_pointwise
                    (K1qSubstitution.precomposeRenaming rho.lift
                      substitution.lift)
                    (K1qSubstitution.precomposeRenaming rho substitution).lift
                    (K1qSubstitution.lift_afterRenaming rho substitution)
                    index))))
          (reflexiveCase.substitute_afterRenaming rho substitution)
          (first.substitute_afterRenaming rho substitution)
          (second.substitute_afterRenaming rho substitution)
          (proof.substitute_afterRenaming rho substitution)
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup
          (code.substitute_afterRenaming rho substitution)
          (layer.substitute_afterRenaming rho substitution)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap
          (code.substitute_afterRenaming rho substitution)
          (sourceType.substitute_afterRenaming rho substitution)
          (targetType.substitute_afterRenaming rho substitution)
          (function.substitute_afterRenaming rho substitution)
          (layer.substitute_afterRenaming rho substitution)
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec
          (code.substitute_afterRenaming rho substitution)
          (motive.substitute_afterRenaming rho substitution)
          (step.substitute_afterRenaming rho substitution)
          (tree.substitute_afterRenaming rho substitution)
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol)
          (source.substitute_afterRenaming rho substitution)
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol)
          (normal.substitute_afterRenaming rho substitution)
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol)
          (quotient.substitute_afterRenaming rho substitution)
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          (result.substitute_afterRenaming rho substitution)
          (map.substitute_afterRenaming rho substitution)
          (respects.substitute_afterRenaming rho substitution)
          (quotient.substitute_afterRenaming rho substitution)
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          (first.substitute_afterRenaming rho substitution)
          (second.substitute_afterRenaming rho substitution)
          (witness.substitute_afterRenaming rho substitution)

  def K1qRelationArguments.substitute_afterRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base}
      {source middle target arity : Nat}
      (rho : K1qRenaming source middle)
      (substitution : K1qSubstitution signature middle target)
      (arguments : K1qRelationArguments signature source arity) :
      (arguments.rename rho).substitute substitution =
        arguments.substitute
          (K1qSubstitution.precomposeRenaming rho substitution) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons
          (type.substitute_afterRenaming rho substitution)
          (term.substitute_afterRenaming rho substitution)
          (tail.substitute_afterRenaming rho substitution)

  def K1qPolynomialCode.substitute_afterRenaming
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
      (rho : K1qRenaming source middle)
      (substitution : K1qSubstitution signature middle target)
      (code : K1qPolynomialCode signature source) :
      (code.rename rho).substitute substitution =
        code.substitute (K1qSubstitution.precomposeRenaming rho substitution) :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        (type.substitute_afterRenaming rho substitution)
    | .recursive => rfl
    | .sum first second =>
        twoArgumentExact K1qPolynomialCode.sum
          (first.substitute_afterRenaming rho substitution)
          (second.substitute_afterRenaming rho substitution)
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product
          (domain.substitute_afterRenaming rho substitution)
          ((body.substitute_afterRenaming rho.lift substitution.lift).trans
            (body.substitute_congr
              (fun index => substitution.lift (rho.lift index))
              (K1qSubstitution.precomposeRenaming rho substitution).lift
              (K1qSubstitution.lift_afterRenaming rho substitution)))
end

theorem K1qSubstitution.rename_lift
    {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
    (substitution : K1qSubstitution signature source middle)
    (rho : K1qRenaming middle target)
    (index : Fin (source + 1)) :
    (substitution.lift index).rename rho.lift =
      (K1qSubstitution.renameImages substitution rho).lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      let sourceIndex : Fin source :=
        ⟨value, Nat.lt_of_succ_lt_succ bound⟩
      exact
        ((substitution sourceIndex).rename_composition
          (K1qRenaming.weaken middle) rho.lift).trans
        (((substitution sourceIndex).rename_congr
          ((K1qRenaming.weaken middle).compose rho.lift)
          (rho.compose (K1qRenaming.weaken target))
          (fun _ => rfl)).trans
        ((substitution sourceIndex).rename_composition rho
          (K1qRenaming.weaken target)).symm)

set_option linter.defProp false in
mutual
  def K1qRawType.rename_afterSubstitution
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
      (substitution : K1qSubstitution signature source middle)
      (rho : K1qRenaming middle target)
      (type : K1qRawType signature source) :
      (type.substitute substitution).rename rho =
        type.substitute (K1qSubstitution.renameImages substitution rho) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi
          (domain.rename_afterSubstitution substitution rho)
          ((codomain.rename_afterSubstitution substitution.lift rho.lift).trans
            (codomain.substitute_congr
              (fun index => (substitution.lift index).rename rho.lift)
              (K1qSubstitution.renameImages substitution rho).lift
              (K1qSubstitution.rename_lift substitution rho)))
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma
          (domain.rename_afterSubstitution substitution rho)
          ((codomain.rename_afterSubstitution substitution.lift rho.lift).trans
            (codomain.substitute_congr
              (fun index => (substitution.lift index).rename rho.lift)
              (K1qSubstitution.renameImages substitution rho).lift
              (K1qSubstitution.rename_lift substitution rho)))
    | .sum first second =>
        twoArgumentExact K1qRawType.sum
          (first.rename_afterSubstitution substitution rho)
          (second.rename_afterSubstitution substitution rho)
    | .identity type first second =>
        threeArgumentExact K1qRawType.identity
          (type.rename_afterSubstitution substitution rho)
          (first.rename_afterSubstitution substitution rho)
          (second.rename_afterSubstitution substitution rho)
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol)
          (arguments.rename_afterSubstitution substitution rho)
    | .w code => congrArg K1qRawType.w
        (code.rename_afterSubstitution substitution rho)
    | .quotient _ => rfl

  def K1qRawTerm.rename_afterSubstitution
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
      (substitution : K1qSubstitution signature source middle)
      (rho : K1qRenaming middle target)
      (term : K1qRawTerm signature source) :
      (term.substitute substitution).rename rho =
        term.substitute (K1qSubstitution.renameImages substitution rho) :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim
          (motive.rename_afterSubstitution substitution rho)
          (absurd.rename_afterSubstitution substitution rho)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim
          (result.rename_afterSubstitution substitution rho)
          (case.rename_afterSubstitution substitution rho)
          (scrutinee.rename_afterSubstitution substitution rho)
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction
          (domain.rename_afterSubstitution substitution rho)
          ((body.rename_afterSubstitution substitution.lift rho.lift).trans
            (body.substitute_congr
              (fun index => (substitution.lift index).rename rho.lift)
              (K1qSubstitution.renameImages substitution rho).lift
              (K1qSubstitution.rename_lift substitution rho)))
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application
          (function.rename_afterSubstitution substitution rho)
          (argument.rename_afterSubstitution substitution rho)
    | .pair first second =>
        twoArgumentExact K1qRawTerm.pair
          (first.rename_afterSubstitution substitution rho)
          (second.rename_afterSubstitution substitution rho)
    | .first pair => congrArg K1qRawTerm.first
        (pair.rename_afterSubstitution substitution rho)
    | .second pair => congrArg K1qRawTerm.second
        (pair.rename_afterSubstitution substitution rho)
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left
          (rightType.rename_afterSubstitution substitution rho)
          (value.rename_afterSubstitution substitution rho)
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right
          (leftType.rename_afterSubstitution substitution rho)
          (value.rename_afterSubstitution substitution rho)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim
          (result.rename_afterSubstitution substitution rho)
          (scrutinee.rename_afterSubstitution substitution rho)
          ((leftCase.rename_afterSubstitution substitution.lift rho.lift).trans
            (leftCase.substitute_congr
              (fun index => (substitution.lift index).rename rho.lift)
              (K1qSubstitution.renameImages substitution rho).lift
              (K1qSubstitution.rename_lift substitution rho)))
          ((rightCase.rename_afterSubstitution substitution.lift rho.lift).trans
            (rightCase.substitute_congr
              (fun index => (substitution.lift index).rename rho.lift)
              (K1qSubstitution.renameImages substitution rho).lift
              (K1qSubstitution.rename_lift substitution rho)))
    | .refl value => congrArg K1qRawTerm.refl
        (value.rename_afterSubstitution substitution rho)
    | .identityElim motive reflexiveCase first second proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          ((motive.rename_afterSubstitution
            substitution.lift.lift rho.lift.lift).trans
            (motive.substitute_congr
              (fun index => (substitution.lift.lift index).rename rho.lift.lift)
              (K1qSubstitution.renameImages substitution rho).lift.lift
              (fun index =>
                (K1qSubstitution.rename_lift substitution.lift rho.lift
                  index).trans
                  (K1qSubstitution.lift_pointwise
                    (K1qSubstitution.renameImages substitution.lift rho.lift)
                    (K1qSubstitution.renameImages substitution rho).lift
                    (K1qSubstitution.rename_lift substitution rho)
                    index))))
          (reflexiveCase.rename_afterSubstitution substitution rho)
          (first.rename_afterSubstitution substitution rho)
          (second.rename_afterSubstitution substitution rho)
          (proof.rename_afterSubstitution substitution rho)
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup
          (code.rename_afterSubstitution substitution rho)
          (layer.rename_afterSubstitution substitution rho)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap
          (code.rename_afterSubstitution substitution rho)
          (sourceType.rename_afterSubstitution substitution rho)
          (targetType.rename_afterSubstitution substitution rho)
          (function.rename_afterSubstitution substitution rho)
          (layer.rename_afterSubstitution substitution rho)
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec
          (code.rename_afterSubstitution substitution rho)
          (motive.rename_afterSubstitution substitution rho)
          (step.rename_afterSubstitution substitution rho)
          (tree.rename_afterSubstitution substitution rho)
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol)
          (source.rename_afterSubstitution substitution rho)
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol)
          (normal.rename_afterSubstitution substitution rho)
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol)
          (quotient.rename_afterSubstitution substitution rho)
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          (result.rename_afterSubstitution substitution rho)
          (map.rename_afterSubstitution substitution rho)
          (respects.rename_afterSubstitution substitution rho)
          (quotient.rename_afterSubstitution substitution rho)
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          (first.rename_afterSubstitution substitution rho)
          (second.rename_afterSubstitution substitution rho)
          (witness.rename_afterSubstitution substitution rho)

  def K1qRelationArguments.rename_afterSubstitution
      {base : ReconstructibleTheory} {signature : K1qSignature base}
      {source middle target arity : Nat}
      (substitution : K1qSubstitution signature source middle)
      (rho : K1qRenaming middle target)
      (arguments : K1qRelationArguments signature source arity) :
      (arguments.substitute substitution).rename rho =
        arguments.substitute
          (K1qSubstitution.renameImages substitution rho) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons
          (type.rename_afterSubstitution substitution rho)
          (term.rename_afterSubstitution substitution rho)
          (tail.rename_afterSubstitution substitution rho)

  def K1qPolynomialCode.rename_afterSubstitution
      {base : ReconstructibleTheory} {signature : K1qSignature base} {source middle target : Nat}
      (substitution : K1qSubstitution signature source middle)
      (rho : K1qRenaming middle target)
      (code : K1qPolynomialCode signature source) :
      (code.substitute substitution).rename rho =
        code.substitute (K1qSubstitution.renameImages substitution rho) :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        (type.rename_afterSubstitution substitution rho)
    | .recursive => rfl
    | .sum first second =>
        twoArgumentExact K1qPolynomialCode.sum
          (first.rename_afterSubstitution substitution rho)
          (second.rename_afterSubstitution substitution rho)
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product
          (domain.rename_afterSubstitution substitution rho)
          ((body.rename_afterSubstitution substitution.lift rho.lift).trans
            (body.substitute_congr
              (fun index => (substitution.lift index).rename rho.lift)
              (K1qSubstitution.renameImages substitution rho).lift
              (K1qSubstitution.rename_lift substitution rho)))
end

/-- Composition in the actual direction in which syntax receives two
successive substitutions. -/
def K1qSubstitution.compose
    {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
    (left : K1qSubstitution signature first middle)
    (right : K1qSubstitution signature middle last) :
    K1qSubstitution signature first last :=
  fun index => (left index).substitute right

theorem K1qSubstitution.lift_composition
    {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
    (left : K1qSubstitution signature first middle)
    (right : K1qSubstitution signature middle last)
    (index : Fin (first + 1)) :
    (left.lift index).substitute right.lift =
      (left.compose right).lift index := by
  rcases index with ⟨value, bound⟩
  cases value with
  | zero => rfl
  | succ value =>
      let sourceIndex : Fin first :=
        ⟨value, Nat.lt_of_succ_lt_succ bound⟩
      exact
        ((left sourceIndex).substitute_afterRenaming
          (K1qRenaming.weaken middle) right.lift).trans
        (((left sourceIndex).substitute_congr
          (K1qSubstitution.precomposeRenaming
            (K1qRenaming.weaken middle) right.lift)
          (K1qSubstitution.renameImages right
            (K1qRenaming.weaken last))
          (fun _ => rfl)).trans
        ((left sourceIndex).rename_afterSubstitution right
          (K1qRenaming.weaken last)).symm)

set_option linter.defProp false in
mutual
  def K1qRawType.substitute_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
      (left : K1qSubstitution signature first middle)
      (right : K1qSubstitution signature middle last)
      (type : K1qRawType signature first) :
      (type.substitute left).substitute right =
        type.substitute (left.compose right) :=
    match type with
    | .empty | .unit => rfl
    | .pi domain codomain =>
        twoArgumentExact K1qRawType.pi
          (domain.substitute_composition left right)
          ((codomain.substitute_composition left.lift right.lift).trans
            (codomain.substitute_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (K1qSubstitution.lift_composition left right)))
    | .sigma domain codomain =>
        twoArgumentExact K1qRawType.sigma
          (domain.substitute_composition left right)
          ((codomain.substitute_composition left.lift right.lift).trans
            (codomain.substitute_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (K1qSubstitution.lift_composition left right)))
    | .sum firstType secondType =>
        twoArgumentExact K1qRawType.sum
          (firstType.substitute_composition left right)
          (secondType.substitute_composition left right)
    | .identity type firstTerm secondTerm =>
        threeArgumentExact K1qRawType.identity
          (type.substitute_composition left right)
          (firstTerm.substitute_composition left right)
          (secondTerm.substitute_composition left right)
    | .relation symbol arguments =>
        congrArg (K1qRawType.relation symbol)
          (arguments.substitute_composition left right)
    | .w code => congrArg K1qRawType.w
        (code.substitute_composition left right)
    | .quotient _ => rfl

  def K1qRawTerm.substitute_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
      (left : K1qSubstitution signature first middle)
      (right : K1qSubstitution signature middle last)
      (term : K1qRawTerm signature first) :
      (term.substitute left).substitute right =
        term.substitute (left.compose right) :=
    match term with
    | .variable _ | .unitIntro => rfl
    | .emptyElim motive absurd =>
        twoArgumentExact K1qRawTerm.emptyElim
          (motive.substitute_composition left right)
          (absurd.substitute_composition left right)
    | .unitElim result case scrutinee =>
        threeArgumentExact K1qRawTerm.unitElim
          (result.substitute_composition left right)
          (case.substitute_composition left right)
          (scrutinee.substitute_composition left right)
    | .abstraction domain body =>
        twoArgumentExact K1qRawTerm.abstraction
          (domain.substitute_composition left right)
          ((body.substitute_composition left.lift right.lift).trans
            (body.substitute_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (K1qSubstitution.lift_composition left right)))
    | .application function argument =>
        twoArgumentExact K1qRawTerm.application
          (function.substitute_composition left right)
          (argument.substitute_composition left right)
    | .pair firstTerm secondTerm =>
        twoArgumentExact K1qRawTerm.pair
          (firstTerm.substitute_composition left right)
          (secondTerm.substitute_composition left right)
    | .first pair => congrArg K1qRawTerm.first
        (pair.substitute_composition left right)
    | .second pair => congrArg K1qRawTerm.second
        (pair.substitute_composition left right)
    | .left rightType value =>
        twoArgumentExact K1qRawTerm.left
          (rightType.substitute_composition left right)
          (value.substitute_composition left right)
    | .right leftType value =>
        twoArgumentExact K1qRawTerm.right
          (leftType.substitute_composition left right)
          (value.substitute_composition left right)
    | .sumElim result scrutinee leftCase rightCase =>
        fourArgumentExact K1qRawTerm.sumElim
          (result.substitute_composition left right)
          (scrutinee.substitute_composition left right)
          ((leftCase.substitute_composition left.lift right.lift).trans
            (leftCase.substitute_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (K1qSubstitution.lift_composition left right)))
          ((rightCase.substitute_composition left.lift right.lift).trans
            (rightCase.substitute_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (K1qSubstitution.lift_composition left right)))
    | .refl value => congrArg K1qRawTerm.refl
        (value.substitute_composition left right)
    | .identityElim motive reflexiveCase firstTerm secondTerm proof =>
        fiveArgumentExact K1qRawTerm.identityElim
          ((motive.substitute_composition left.lift.lift right.lift.lift).trans
            (motive.substitute_congr
              (left.lift.lift.compose right.lift.lift)
              (left.compose right).lift.lift
              (fun index =>
                (K1qSubstitution.lift_composition left.lift right.lift
                  index).trans
                  (K1qSubstitution.lift_pointwise
                    (left.lift.compose right.lift)
                    (left.compose right).lift
                    (K1qSubstitution.lift_composition left right)
                    index))))
          (reflexiveCase.substitute_composition left right)
          (firstTerm.substitute_composition left right)
          (secondTerm.substitute_composition left right)
          (proof.substitute_composition left right)
    | .wSup code layer =>
        twoArgumentExact K1qRawTerm.wSup
          (code.substitute_composition left right)
          (layer.substitute_composition left right)
    | .polynomialMap code sourceType targetType function layer =>
        fiveArgumentExact K1qRawTerm.polynomialMap
          (code.substitute_composition left right)
          (sourceType.substitute_composition left right)
          (targetType.substitute_composition left right)
          (function.substitute_composition left right)
          (layer.substitute_composition left right)
    | .wRec code motive step tree =>
        fourArgumentExact K1qRawTerm.wRec
          (code.substitute_composition left right)
          (motive.substitute_composition left right)
          (step.substitute_composition left right)
          (tree.substitute_composition left right)
    | .quotientClass symbol source =>
        congrArg (K1qRawTerm.quotientClass symbol)
          (source.substitute_composition left right)
    | .quotientLift symbol normal =>
        congrArg (K1qRawTerm.quotientLift symbol)
          (normal.substitute_composition left right)
    | .quotientRead symbol quotient =>
        congrArg (K1qRawTerm.quotientRead symbol)
          (quotient.substitute_composition left right)
    | .quotientElim symbol result map respects quotient =>
        fourArgumentExact (K1qRawTerm.quotientElim symbol)
          (result.substitute_composition left right)
          (map.substitute_composition left right)
          (respects.substitute_composition left right)
          (quotient.substitute_composition left right)
    | .quotientRelated symbol first second witness =>
        threeArgumentExact (K1qRawTerm.quotientRelated symbol)
          (first.substitute_composition left right)
          (second.substitute_composition left right)
          (witness.substitute_composition left right)

  def K1qRelationArguments.substitute_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last arity : Nat}
      (left : K1qSubstitution signature first middle)
      (right : K1qSubstitution signature middle last)
      (arguments : K1qRelationArguments signature first arity) :
      (arguments.substitute left).substitute right =
        arguments.substitute (left.compose right) :=
    match arguments with
    | .nil => rfl
    | .cons type term tail =>
        threeArgumentExact K1qRelationArguments.cons
          (type.substitute_composition left right)
          (term.substitute_composition left right)
          (tail.substitute_composition left right)

  def K1qPolynomialCode.substitute_composition
      {base : ReconstructibleTheory} {signature : K1qSignature base} {first middle last : Nat}
      (left : K1qSubstitution signature first middle)
      (right : K1qSubstitution signature middle last)
      (code : K1qPolynomialCode signature first) :
      (code.substitute left).substitute right =
        code.substitute (left.compose right) :=
    match code with
    | .constant type => congrArg K1qPolynomialCode.constant
        (type.substitute_composition left right)
    | .recursive => rfl
    | .sum firstCode secondCode =>
        twoArgumentExact K1qPolynomialCode.sum
          (firstCode.substitute_composition left right)
          (secondCode.substitute_composition left right)
    | .product domain body =>
        twoArgumentExact K1qPolynomialCode.product
          (domain.substitute_composition left right)
          ((body.substitute_composition left.lift right.lift).trans
            (body.substitute_congr
              (left.lift.compose right.lift)
              (left.compose right).lift
              (K1qSubstitution.lift_composition left right)))
end

theorem K1qRawType.substitute_identity
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (type : K1qRawType signature scope) :
    type.substitute (K1qSubstitution.identity signature scope) = type :=
  (type.substitute_ofRenaming (K1qRenaming.identity scope)).trans
    type.rename_identity

theorem K1qRawTerm.substitute_identity
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (term : K1qRawTerm signature scope) :
    term.substitute (K1qSubstitution.identity signature scope) = term :=
  (term.substitute_ofRenaming (K1qRenaming.identity scope)).trans
    term.rename_identity

theorem K1qRelationArguments.substitute_identity
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope arity : Nat}
    (arguments : K1qRelationArguments signature scope arity) :
    arguments.substitute (K1qSubstitution.identity signature scope) =
      arguments :=
  (arguments.substitute_ofRenaming (K1qRenaming.identity scope)).trans
    arguments.rename_identity

theorem K1qPolynomialCode.substitute_identity
    {base : ReconstructibleTheory} {signature : K1qSignature base} {scope : Nat}
    (code : K1qPolynomialCode signature scope) :
    code.substitute (K1qSubstitution.identity signature scope) = code :=
  (code.substitute_ofRenaming (K1qRenaming.identity scope)).trans
    code.rename_identity

end TheoryReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRenaming.lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRenaming.lift_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.rename_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.rename_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.rename_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.rename_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.rename_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.rename_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.rename_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.rename_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRenaming.lift_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.rename_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.rename_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.rename_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.rename_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.lift_pointwise
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.substitute_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.substitute_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.substitute_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.substitute_congr
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.lift_ofRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.substitute_ofRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.substitute_ofRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.substitute_ofRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.substitute_ofRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.precomposeRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.renameImages
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.lift_afterRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.substitute_afterRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.substitute_afterRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.substitute_afterRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.substitute_afterRenaming
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.rename_lift
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.rename_afterSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.rename_afterSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.rename_afterSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.rename_afterSubstitution
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.compose
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qSubstitution.lift_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.substitute_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.substitute_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.substitute_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.substitute_composition
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawType.substitute_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRawTerm.substitute_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qRelationArguments.substitute_identity
#print axioms ConstitutiveSearch.TheoryReconstruction.K1qPolynomialCode.substitute_identity
/- AXIOM_AUDIT_END -/
