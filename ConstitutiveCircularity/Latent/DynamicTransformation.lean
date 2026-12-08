import ConstitutiveCircularity.Latent.TransformationAlgebra

/-! Strict dynamic morphisms refine faithful transformations by transporting
produced inputs, encoded seeds, predictions, and finite latent rollouts. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u v

variable {Source Input : Type u} {Event Observation : Type v}
variable {contract : FutureContract Source Input Event Observation}
variable {coverage : Coverage contract}

structure DynamicTransformation
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    (leftView : ReachableContractView minimality leftDynamics)
    (rightView : ReachableContractView minimality rightDynamics) where
  faithful : FaithfulTransformation leftView rightView
  inputMap : LeftModelInput → RightModelInput
  modelInput_exact : (source : Source) →
    inputMap (leftDynamics.modelInput source) = rightDynamics.modelInput source
  seed_exact : (covered : CoveredSource coverage) →
    faithful.transform
        (leftDynamics.encode (leftDynamics.modelInput covered.1)) =
      rightDynamics.encode
        (inputMap (leftDynamics.modelInput covered.1))
  predict_exact : (latent : LeftLatent) →
    ReachableLatent coverage leftDynamics latent →
    (input : Input) →
    faithful.transform (leftDynamics.predict latent input) =
      rightDynamics.predict (faithful.transform latent) input

def DynamicTransformation.ofSameInput
    {ModelInput LeftLatent RightLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage ModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage ModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (faithful : FaithfulTransformation leftView rightView)
    (modelInput_exact : (source : Source) →
      leftDynamics.modelInput source = rightDynamics.modelInput source)
    (seed_target_exact : (covered : CoveredSource coverage) →
      faithful.transform
          (leftDynamics.encode (leftDynamics.modelInput covered.1)) =
        rightDynamics.encode (rightDynamics.modelInput covered.1))
    (predict_exact : (latent : LeftLatent) →
      ReachableLatent coverage leftDynamics latent →
      (input : Input) →
      faithful.transform (leftDynamics.predict latent input) =
        rightDynamics.predict (faithful.transform latent) input) :
    DynamicTransformation leftView rightView where
  faithful := faithful
  inputMap := id
  modelInput_exact := modelInput_exact
  seed_exact := by
    intro covered
    calc
      faithful.transform
          (leftDynamics.encode (leftDynamics.modelInput covered.1)) =
        rightDynamics.encode (rightDynamics.modelInput covered.1) :=
          seed_target_exact covered
      _ = rightDynamics.encode (id (leftDynamics.modelInput covered.1)) :=
        congrArg rightDynamics.encode (modelInput_exact covered.1).symm
  predict_exact := predict_exact

theorem DynamicTransformation.seed_target_exact
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (covered : CoveredSource coverage) :
    transformation.faithful.transform
        (leftDynamics.encode (leftDynamics.modelInput covered.1)) =
      rightDynamics.encode (rightDynamics.modelInput covered.1) := by
  calc
    transformation.faithful.transform
        (leftDynamics.encode (leftDynamics.modelInput covered.1)) =
      rightDynamics.encode
        (transformation.inputMap (leftDynamics.modelInput covered.1)) :=
      transformation.seed_exact covered
    _ = rightDynamics.encode (rightDynamics.modelInput covered.1) :=
      congrArg rightDynamics.encode
        (transformation.modelInput_exact covered.1)

theorem DynamicTransformation.run_exact
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (latent : LeftLatent)
    (reachable : ReachableLatent coverage leftDynamics latent)
    (inputs : List Input) :
    transformation.faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          leftDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (transformation.faithful.transform latent) inputs := by
  induction inputs generalizing latent with
  | nil => rfl
  | cons input rest inductionHypothesis =>
      calc
        transformation.faithful.transform
            (ConstitutiveSearch.Grouping.Continuation.run
              leftDynamics.predict latent (input :: rest)) =
          transformation.faithful.transform
            (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
              (leftDynamics.predict latent input) rest) := rfl
        _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
              (transformation.faithful.transform
                (leftDynamics.predict latent input)) rest :=
          inductionHypothesis (leftDynamics.predict latent input)
            (reachable.step input)
        _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
              (rightDynamics.predict
                (transformation.faithful.transform latent) input) rest :=
          congrArg
            (fun current =>
              ConstitutiveSearch.Grouping.Continuation.run
                rightDynamics.predict current rest)
            (transformation.predict_exact latent reachable input)
        _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
              (transformation.faithful.transform latent) (input :: rest) := rfl

theorem DynamicTransformation.run_from_source_exact
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (covered : CoveredSource coverage)
    (inputs : List Input) :
    transformation.faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput covered.1)) inputs) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (rightDynamics.encode (rightDynamics.modelInput covered.1)) inputs := by
  calc
    transformation.faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run leftDynamics.predict
          (leftDynamics.encode (leftDynamics.modelInput covered.1)) inputs) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (transformation.faithful.transform
          (leftDynamics.encode (leftDynamics.modelInput covered.1))) inputs :=
      transformation.run_exact _ (.seed covered) inputs
    _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
          (rightDynamics.encode (rightDynamics.modelInput covered.1)) inputs :=
      congrArg
        (fun latent =>
          ConstitutiveSearch.Grouping.Continuation.run
            rightDynamics.predict latent inputs)
        (transformation.seed_target_exact covered)

def DynamicTransformation.identity
    {ModelInput Latent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (view : ReachableContractView minimality dynamics) :
    DynamicTransformation view view where
  faithful := FaithfulTransformation.identity view
  inputMap := id
  modelInput_exact := fun _ => rfl
  seed_exact := fun _ => rfl
  predict_exact := fun _ _ _ => rfl

def DynamicTransformation.compose
    {FirstModelInput FirstLatent MiddleModelInput MiddleLatent
      LastModelInput LastLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {middleDynamics : NeuralDynamics coverage MiddleModelInput MiddleLatent}
    {lastDynamics : NeuralDynamics coverage LastModelInput LastLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {middleView : ReachableContractView minimality middleDynamics}
    {lastView : ReachableContractView minimality lastDynamics}
    (first : DynamicTransformation firstView middleView)
    (second : DynamicTransformation middleView lastView) :
    DynamicTransformation firstView lastView where
  faithful := FaithfulTransformation.compose first.faithful second.faithful
  inputMap := fun input => second.inputMap (first.inputMap input)
  modelInput_exact := by
    intro source
    calc
      second.inputMap (first.inputMap (firstDynamics.modelInput source)) =
          second.inputMap (middleDynamics.modelInput source) :=
        congrArg second.inputMap (first.modelInput_exact source)
      _ = lastDynamics.modelInput source := second.modelInput_exact source
  seed_exact := by
    intro covered
    calc
      second.faithful.transform
          (first.faithful.transform
            (firstDynamics.encode (firstDynamics.modelInput covered.1))) =
        second.faithful.transform
          (middleDynamics.encode
            (first.inputMap (firstDynamics.modelInput covered.1))) :=
        congrArg second.faithful.transform (first.seed_exact covered)
      _ = second.faithful.transform
          (middleDynamics.encode (middleDynamics.modelInput covered.1)) :=
        congrArg (fun input =>
          second.faithful.transform (middleDynamics.encode input))
          (first.modelInput_exact covered.1)
      _ = lastDynamics.encode
          (second.inputMap (middleDynamics.modelInput covered.1)) :=
        second.seed_exact covered
      _ = lastDynamics.encode
          (second.inputMap
            (first.inputMap (firstDynamics.modelInput covered.1))) :=
        congrArg (fun input => lastDynamics.encode (second.inputMap input))
          (first.modelInput_exact covered.1).symm
  predict_exact := by
    intro latent reachable input
    calc
      second.faithful.transform
          (first.faithful.transform
            (firstDynamics.predict latent input)) =
        second.faithful.transform
          (middleDynamics.predict (first.faithful.transform latent) input) :=
        congrArg second.faithful.transform
          (first.predict_exact latent reachable input)
      _ = lastDynamics.predict
          (second.faithful.transform (first.faithful.transform latent)) input :=
        second.predict_exact (first.faithful.transform latent)
          (first.faithful.reachable latent reachable) input

theorem DynamicTransformation.identity_transform
    {ModelInput Latent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (view : ReachableContractView minimality dynamics)
    (latent : Latent) :
    (DynamicTransformation.identity view).faithful.transform latent = latent := rfl

theorem DynamicTransformation.identity_inputMap
    {ModelInput Latent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (view : ReachableContractView minimality dynamics)
    (input : ModelInput) :
    (DynamicTransformation.identity view).inputMap input = input := rfl

theorem DynamicTransformation.identity_run_exact
    {ModelInput Latent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {dynamics : NeuralDynamics coverage ModelInput Latent}
    (view : ReachableContractView minimality dynamics)
    (latent : Latent)
    (reachable : ReachableLatent coverage dynamics latent)
    (inputs : List Input) :
    (DynamicTransformation.identity view).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          dynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run
        dynamics.predict latent inputs := by
  calc
    (DynamicTransformation.identity view).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          dynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run dynamics.predict
        ((DynamicTransformation.identity view).faithful.transform latent) inputs :=
      (DynamicTransformation.identity view).run_exact latent reachable inputs
    _ = ConstitutiveSearch.Grouping.Continuation.run
          dynamics.predict latent inputs :=
      congrArg
        (fun current =>
          ConstitutiveSearch.Grouping.Continuation.run
            dynamics.predict current inputs)
        (DynamicTransformation.identity_transform view latent)

theorem DynamicTransformation.compose_transform
    {FirstModelInput FirstLatent MiddleModelInput MiddleLatent
      LastModelInput LastLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {middleDynamics : NeuralDynamics coverage MiddleModelInput MiddleLatent}
    {lastDynamics : NeuralDynamics coverage LastModelInput LastLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {middleView : ReachableContractView minimality middleDynamics}
    {lastView : ReachableContractView minimality lastDynamics}
    (first : DynamicTransformation firstView middleView)
    (second : DynamicTransformation middleView lastView)
    (latent : FirstLatent) :
    (DynamicTransformation.compose first second).faithful.transform latent =
      second.faithful.transform (first.faithful.transform latent) := rfl

theorem DynamicTransformation.compose_inputMap
    {FirstModelInput FirstLatent MiddleModelInput MiddleLatent
      LastModelInput LastLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {middleDynamics : NeuralDynamics coverage MiddleModelInput MiddleLatent}
    {lastDynamics : NeuralDynamics coverage LastModelInput LastLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {middleView : ReachableContractView minimality middleDynamics}
    {lastView : ReachableContractView minimality lastDynamics}
    (first : DynamicTransformation firstView middleView)
    (second : DynamicTransformation middleView lastView)
    (input : FirstModelInput) :
    (DynamicTransformation.compose first second).inputMap input =
      second.inputMap (first.inputMap input) := rfl

theorem DynamicTransformation.compose_run_exact
    {FirstModelInput FirstLatent MiddleModelInput MiddleLatent
      LastModelInput LastLatent ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {middleDynamics : NeuralDynamics coverage MiddleModelInput MiddleLatent}
    {lastDynamics : NeuralDynamics coverage LastModelInput LastLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {middleView : ReachableContractView minimality middleDynamics}
    {lastView : ReachableContractView minimality lastDynamics}
    (first : DynamicTransformation firstView middleView)
    (second : DynamicTransformation middleView lastView)
    (latent : FirstLatent)
    (reachable : ReachableLatent coverage firstDynamics latent)
    (inputs : List Input) :
    (DynamicTransformation.compose first second).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          firstDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run lastDynamics.predict
        (second.faithful.transform (first.faithful.transform latent)) inputs := by
  calc
    (DynamicTransformation.compose first second).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          firstDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run lastDynamics.predict
        ((DynamicTransformation.compose first second).faithful.transform latent)
        inputs :=
      (DynamicTransformation.compose first second).run_exact latent reachable inputs
    _ = ConstitutiveSearch.Grouping.Continuation.run lastDynamics.predict
          (second.faithful.transform (first.faithful.transform latent)) inputs :=
      congrArg
        (fun current =>
          ConstitutiveSearch.Grouping.Continuation.run
            lastDynamics.predict current inputs)
        (DynamicTransformation.compose_transform first second latent)

theorem DynamicTransformation.left_identity_transform
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (latent : LeftLatent) :
    (DynamicTransformation.compose
        (DynamicTransformation.identity leftView)
        transformation).faithful.transform latent =
      transformation.faithful.transform latent := rfl

theorem DynamicTransformation.left_identity_inputMap
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (input : LeftModelInput) :
    (DynamicTransformation.compose
        (DynamicTransformation.identity leftView)
        transformation).inputMap input =
      transformation.inputMap input := rfl

theorem DynamicTransformation.left_identity_run_exact
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (latent : LeftLatent)
    (reachable : ReachableLatent coverage leftDynamics latent)
    (inputs : List Input) :
    (DynamicTransformation.compose
        (DynamicTransformation.identity leftView) transformation).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          leftDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (transformation.faithful.transform latent) inputs := by
  calc
    (DynamicTransformation.compose
        (DynamicTransformation.identity leftView) transformation).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          leftDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        ((DynamicTransformation.compose
          (DynamicTransformation.identity leftView)
          transformation).faithful.transform latent) inputs :=
      (DynamicTransformation.compose
        (DynamicTransformation.identity leftView) transformation).run_exact
          latent reachable inputs
    _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
          (transformation.faithful.transform latent) inputs :=
      congrArg
        (fun current =>
          ConstitutiveSearch.Grouping.Continuation.run
            rightDynamics.predict current inputs)
        (DynamicTransformation.left_identity_transform transformation latent)

theorem DynamicTransformation.right_identity_transform
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (latent : LeftLatent) :
    (DynamicTransformation.compose transformation
        (DynamicTransformation.identity rightView)).faithful.transform latent =
      transformation.faithful.transform latent := rfl

theorem DynamicTransformation.right_identity_inputMap
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (input : LeftModelInput) :
    (DynamicTransformation.compose transformation
        (DynamicTransformation.identity rightView)).inputMap input =
      transformation.inputMap input := rfl

theorem DynamicTransformation.right_identity_run_exact
    {LeftModelInput LeftLatent RightModelInput RightLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {leftDynamics : NeuralDynamics coverage LeftModelInput LeftLatent}
    {rightDynamics : NeuralDynamics coverage RightModelInput RightLatent}
    {leftView : ReachableContractView minimality leftDynamics}
    {rightView : ReachableContractView minimality rightDynamics}
    (transformation : DynamicTransformation leftView rightView)
    (latent : LeftLatent)
    (reachable : ReachableLatent coverage leftDynamics latent)
    (inputs : List Input) :
    (DynamicTransformation.compose transformation
        (DynamicTransformation.identity rightView)).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          leftDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        (transformation.faithful.transform latent) inputs := by
  calc
    (DynamicTransformation.compose transformation
        (DynamicTransformation.identity rightView)).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          leftDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
        ((DynamicTransformation.compose transformation
          (DynamicTransformation.identity rightView)).faithful.transform latent)
        inputs :=
      (DynamicTransformation.compose transformation
        (DynamicTransformation.identity rightView)).run_exact
          latent reachable inputs
    _ = ConstitutiveSearch.Grouping.Continuation.run rightDynamics.predict
          (transformation.faithful.transform latent) inputs :=
      congrArg
        (fun current =>
          ConstitutiveSearch.Grouping.Continuation.run
            rightDynamics.predict current inputs)
        (DynamicTransformation.right_identity_transform transformation latent)

theorem DynamicTransformation.compose_associative_transform
    {FirstModelInput FirstLatent SecondModelInput SecondLatent
      ThirdModelInput ThirdLatent FourthModelInput FourthLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {secondDynamics : NeuralDynamics coverage SecondModelInput SecondLatent}
    {thirdDynamics : NeuralDynamics coverage ThirdModelInput ThirdLatent}
    {fourthDynamics : NeuralDynamics coverage FourthModelInput FourthLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {secondView : ReachableContractView minimality secondDynamics}
    {thirdView : ReachableContractView minimality thirdDynamics}
    {fourthView : ReachableContractView minimality fourthDynamics}
    (first : DynamicTransformation firstView secondView)
    (second : DynamicTransformation secondView thirdView)
    (third : DynamicTransformation thirdView fourthView)
    (latent : FirstLatent) :
    (DynamicTransformation.compose
        (DynamicTransformation.compose first second) third).faithful.transform latent =
      (DynamicTransformation.compose first
        (DynamicTransformation.compose second third)).faithful.transform latent := rfl

theorem DynamicTransformation.compose_associative_inputMap
    {FirstModelInput FirstLatent SecondModelInput SecondLatent
      ThirdModelInput ThirdLatent FourthModelInput FourthLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {secondDynamics : NeuralDynamics coverage SecondModelInput SecondLatent}
    {thirdDynamics : NeuralDynamics coverage ThirdModelInput ThirdLatent}
    {fourthDynamics : NeuralDynamics coverage FourthModelInput FourthLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {secondView : ReachableContractView minimality secondDynamics}
    {thirdView : ReachableContractView minimality thirdDynamics}
    {fourthView : ReachableContractView minimality fourthDynamics}
    (first : DynamicTransformation firstView secondView)
    (second : DynamicTransformation secondView thirdView)
    (third : DynamicTransformation thirdView fourthView)
    (input : FirstModelInput) :
    (DynamicTransformation.compose
        (DynamicTransformation.compose first second) third).inputMap input =
      (DynamicTransformation.compose first
        (DynamicTransformation.compose second third)).inputMap input := rfl

theorem DynamicTransformation.compose_associative_run_exact
    {FirstModelInput FirstLatent SecondModelInput SecondLatent
      ThirdModelInput ThirdLatent FourthModelInput FourthLatent
      ContractMemory : Type u}
    {minimality : BehavioralMinimality contract ContractMemory}
    {firstDynamics : NeuralDynamics coverage FirstModelInput FirstLatent}
    {secondDynamics : NeuralDynamics coverage SecondModelInput SecondLatent}
    {thirdDynamics : NeuralDynamics coverage ThirdModelInput ThirdLatent}
    {fourthDynamics : NeuralDynamics coverage FourthModelInput FourthLatent}
    {firstView : ReachableContractView minimality firstDynamics}
    {secondView : ReachableContractView minimality secondDynamics}
    {thirdView : ReachableContractView minimality thirdDynamics}
    {fourthView : ReachableContractView minimality fourthDynamics}
    (first : DynamicTransformation firstView secondView)
    (second : DynamicTransformation secondView thirdView)
    (third : DynamicTransformation thirdView fourthView)
    (latent : FirstLatent)
    (reachable : ReachableLatent coverage firstDynamics latent)
    (inputs : List Input) :
    (DynamicTransformation.compose
        (DynamicTransformation.compose first second) third).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          firstDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run fourthDynamics.predict
        ((DynamicTransformation.compose first
          (DynamicTransformation.compose second third)).faithful.transform latent)
        inputs := by
  calc
    (DynamicTransformation.compose
        (DynamicTransformation.compose first second) third).faithful.transform
        (ConstitutiveSearch.Grouping.Continuation.run
          firstDynamics.predict latent inputs) =
      ConstitutiveSearch.Grouping.Continuation.run fourthDynamics.predict
        ((DynamicTransformation.compose
          (DynamicTransformation.compose first second) third).faithful.transform
          latent) inputs :=
      (DynamicTransformation.compose
        (DynamicTransformation.compose first second) third).run_exact
          latent reachable inputs
    _ = ConstitutiveSearch.Grouping.Continuation.run fourthDynamics.predict
          ((DynamicTransformation.compose first
            (DynamicTransformation.compose second third)).faithful.transform latent)
          inputs :=
      congrArg
        (fun current =>
          ConstitutiveSearch.Grouping.Continuation.run
            fourthDynamics.predict current inputs)
        (DynamicTransformation.compose_associative_transform
          first second third latent)

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.ofSameInput
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.seed_target_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.run_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.run_from_source_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.identity
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.compose
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.identity_transform
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.identity_inputMap
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.identity_run_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.compose_transform
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.compose_inputMap
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.compose_run_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.left_identity_transform
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.left_identity_inputMap
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.left_identity_run_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.right_identity_transform
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.right_identity_inputMap
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.right_identity_run_exact
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.compose_associative_transform
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.compose_associative_inputMap
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.DynamicTransformation.compose_associative_run_exact
/- AXIOM_AUDIT_END -/
