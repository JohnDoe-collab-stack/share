import ConstitutiveCircularity.Search.Finite.FiniteExtensiveAddressing

/-!
# Finite obligation regimes and exact conservation

This module is the common authority for a finite surjective obligation regime,
its exact preservation of already constituted identities, and the factorized
separate addressing forced through the regime.  It consumes finite addressing;
it contains no instance history, SAT object, or quantitative benchmark.
-/

namespace ConstitutiveSearch
namespace Extensive

/-- A surjective operational regime over already constituted source identities. -/
structure ObligationRegime (source : FiniteCarrier) where
  Obligation : Type
  decEq : DecidableEq Obligation
  frontier : List Obligation
  complete : (obligation : Obligation) → obligation ∈ frontier
  nodup : frontier.Nodup
  carry : source.Identity → Obligation
  carry_surjective :
    (obligation : Obligation) → ∃ identity, carry identity = obligation

namespace ObligationRegime

/-- The finite carrier of obligations induced by a regime. -/
def asFiniteCarrier
    {source : FiniteCarrier}
    (regime : ObligationRegime source) : FiniteCarrier :=
  { Identity := regime.Obligation
    decEq := regime.decEq
    frontier := regime.frontier
    complete := regime.complete
    nodup := regime.nodup }

/-- The regime has full extensive width exactly when it has source width. -/
def HasFullExtensiveWidth
    {source : FiniteCarrier}
    (regime : ObligationRegime source) : Prop :=
  regime.frontier.length = source.frontier.length

end ObligationRegime

/--
The identity regime is a positive witness that the full-width side is
inhabited for every finite source.  It does not reconstruct identities from a
cardinality: it carries each already constituted identity as itself.
-/
def identityObligationRegime
    (source : FiniteCarrier) : ObligationRegime source :=
  { Obligation := source.Identity
    decEq := source.decEq
    frontier := source.frontier
    complete := source.complete
    nodup := source.nodup
    carry := id
    carry_surjective := fun identity => ⟨identity, rfl⟩ }

/-- The identity regime has exactly the source width. -/
theorem identityObligationRegime_fullWidth
    (source : FiniteCarrier) :
    (identityObligationRegime source).HasFullExtensiveWidth :=
  rfl

/-- The regime carries distinct constituted identities to distinct obligations. -/
def PreservesIdentitiesSeparately
    {source : FiniteCarrier}
    (regime : ObligationRegime source) : Prop :=
  Function.Injective regime.carry

/-- The identity regime preserves constituted identities definitionally. -/
theorem identityObligationRegime_preserves
    (source : FiniteCarrier) :
    PreservesIdentitiesSeparately (identityObligationRegime source) := by
  intro left right same
  exact same

/-- Surjectivity alone bounds obligation width by source width. -/
theorem regime_width_le_source_width
    {source : FiniteCarrier}
    (regime : ObligationRegime source) :
    regime.frontier.length ≤ source.frontier.length := by
  letI : DecidableEq source.Identity := source.decEq
  letI : DecidableEq regime.Obligation := regime.decEq
  let image := source.frontier.map regime.carry
  have targetContained : regime.frontier ⊆ image := by
    intro obligation _member
    rcases regime.carry_surjective obligation with ⟨identity, carried⟩
    have sourceMember := source.complete identity
    have imageMember : regime.carry identity ∈ image :=
      Constructive.list_mem_map regime.carry sourceMember
    exact carried ▸ imageMember
  have bound := FinitePresentation.nodup_length_le_of_subset regime.nodup targetContained
  rw [Constructive.list_length_map regime.carry source.frontier] at bound
  exact bound

/-- Injective carrying bounds source width by obligation width. -/
theorem source_width_le_regime_width_of_preserves
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (preserves : PreservesIdentitiesSeparately regime) :
    source.frontier.length ≤ regime.frontier.length := by
  letI : DecidableEq source.Identity := source.decEq
  letI : DecidableEq regime.Obligation := regime.decEq
  let image := source.frontier.map regime.carry
  have imageNodup : image.Nodup :=
    Constructive.list_nodup_map
      regime.carry
      (fun {_left _right} same => preserves same)
      source.nodup
  have imageContained : image ⊆ regime.frontier := by
    intro obligation _member
    exact regime.complete obligation
  have bound := FinitePresentation.nodup_length_le_of_subset imageNodup imageContained
  rw [Constructive.list_length_map regime.carry source.frontier] at bound
  exact bound

/-- Separate preservation gives exact full width. -/
theorem full_width_of_preserves
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (preserves : PreservesIdentitiesSeparately regime) :
    regime.HasFullExtensiveWidth := by
  unfold ObligationRegime.HasFullExtensiveWidth
  exact Nat.le_antisymm
    (regime_width_le_source_width regime)
    (source_width_le_regime_width_of_preserves regime preserves)

/-- A surjective full-width regime must preserve every source identity separately. -/
theorem preserves_of_full_width
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (fullWidth : regime.HasFullExtensiveWidth) :
    PreservesIdentitiesSeparately regime := by
  letI : DecidableEq source.Identity := source.decEq
  letI : DecidableEq regime.Obligation := regime.decEq
  intro left right carriedExact
  by_cases same : left = right
  · exact same
  · let withoutLeft := FinitePresentation.removeFirst left source.frontier
    let image := withoutLeft.map regime.carry
    have rightMember : right ∈ withoutLeft :=
      FinitePresentation.removeFirst_preserves_other left right (fun rightLeft => same rightLeft.symm)
        (source.complete right)
    have targetContained : regime.frontier ⊆ image := by
      intro obligation _member
      rcases regime.carry_surjective obligation with ⟨identity, identityCarries⟩
      by_cases identityLeft : identity = left
      · have replacement : regime.carry right = obligation := by
          exact Eq.trans carriedExact.symm (identityLeft ▸ identityCarries)
        have mapped : regime.carry right ∈ image :=
          Constructive.list_mem_map regime.carry rightMember
        exact replacement ▸ mapped
      · have identityMember : identity ∈ withoutLeft :=
          FinitePresentation.removeFirst_preserves_other left identity identityLeft
            (source.complete identity)
        have mapped : regime.carry identity ∈ image :=
          Constructive.list_mem_map regime.carry identityMember
        exact identityCarries ▸ mapped
    have targetBound : regime.frontier.length ≤ image.length :=
      FinitePresentation.nodup_length_le_of_subset regime.nodup targetContained
    have imageLength : image.length = withoutLeft.length :=
      Constructive.list_length_map regime.carry withoutLeft
    have removedLength : withoutLeft.length + 1 = source.frontier.length :=
      FinitePresentation.removeFirst_length_of_mem left (source.complete left)
    have impossible : withoutLeft.length + 1 ≤ withoutLeft.length := by
      calc
        withoutLeft.length + 1 = source.frontier.length := removedLength
        _ = regime.frontier.length := fullWidth.symm
        _ ≤ image.length := targetBound
        _ = withoutLeft.length := imageLength
    exact False.elim
      ((Nat.not_le_of_gt (Nat.lt_succ_self withoutLeft.length)) impossible)

/-- General finite theorem: full width is exactly separate preservation. -/
theorem preservesIdentitiesSeparately_iff_fullWidth
    {source : FiniteCarrier}
    (regime : ObligationRegime source) :
    PreservesIdentitiesSeparately regime ↔
      regime.HasFullExtensiveWidth :=
  ⟨full_width_of_preserves regime, preserves_of_full_width regime⟩
/-- Addressing of source identities that is forced to pass through obligations. -/
structure RegimeSeparateAddressingAt
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (slotCount : Nat) where
  addressObligation : regime.Obligation → Fin slotCount
  separatesCarriedIdentities :
    Function.Injective (fun identity => addressObligation (regime.carry identity))

/--
The regime keeps the already constituted source identities distinct and gives
them separate addresses through its own obligation carrier.  The factorization
condition rules out an address assigned directly behind the regime's back.
-/
structure ConservesConstitutedIdentitiesDistinctlyAndSeparatelyAddressably
    {source : FiniteCarrier}
    (regime : ObligationRegime source) : Prop where
  preservesDistinctIdentities : PreservesIdentitiesSeparately regime
  separatelyAddressableThroughRegime :
    Nonempty (RegimeSeparateAddressingAt regime source.frontier.length)

/-- Exact minimum factorized capacity of one obligation regime. -/
structure ExactRegimeSeparateCapacity
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (minimum : Nat) where
  attained : RegimeSeparateAddressingAt regime minimum
  minimal :
    (slotCount : Nat) →
      RegimeSeparateAddressingAt regime slotCount → minimum ≤ slotCount

/-- Factorized addressing itself forces the regime's carry map to be injective. -/
theorem preserves_of_regimeAddressing
    {source : FiniteCarrier}
    {regime : ObligationRegime source}
    {slotCount : Nat}
    (addressing : RegimeSeparateAddressingAt regime slotCount) :
    PreservesIdentitiesSeparately regime := by
  intro left right carriedExact
  apply addressing.separatesCarriedIdentities
  exact congrArg addressing.addressObligation carriedExact

/-- Separate preservation constructs exact source-width capacity through the regime. -/
def exactRegimeCapacityOfPreserves
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (preserves : PreservesIdentitiesSeparately regime) :
    ExactRegimeSeparateCapacity regime source.frontier.length :=
  let obligationAddressing :=
    separateAddressingOfWidthLe
      regime.asFiniteCarrier
      source.frontier.length
      (regime_width_le_source_width regime)
  { attained :=
      { addressObligation := obligationAddressing.address
        separatesCarriedIdentities := by
          intro left right same
          exact preserves (obligationAddressing.injective same) }
    minimal := fun _slotCount addressing =>
      widthLeOfSeparateAddressing
        { address := fun identity =>
            addressing.addressObligation (regime.carry identity)
          injective := addressing.separatesCarriedIdentities } }

/-- Separate preservation positively supplies the factorized addressing. -/
theorem conservationOfPreserves
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (preserves : PreservesIdentitiesSeparately regime) :
    ConservesConstitutedIdentitiesDistinctlyAndSeparatelyAddressably regime :=
  { preservesDistinctIdentities := preserves
    separatelyAddressableThroughRegime :=
      ⟨(exactRegimeCapacityOfPreserves regime preserves).attained⟩ }

/--
The positive full-width regime really satisfies the complete conservation
condition, including addressing factorized through its obligation carrier.
-/
theorem identityObligationRegime_conserves
    (source : FiniteCarrier) :
    ConservesConstitutedIdentitiesDistinctlyAndSeparatelyAddressably
      (identityObligationRegime source) :=
  conservationOfPreserves
    (identityObligationRegime source)
    (identityObligationRegime_preserves source)

/-- The explicit conservation certificate has exactly the injective content. -/
theorem preservesIdentitiesSeparately_iff_distinctSeparateConservation
    {source : FiniteCarrier}
    (regime : ObligationRegime source) :
    PreservesIdentitiesSeparately regime ↔
      ConservesConstitutedIdentitiesDistinctlyAndSeparatelyAddressably regime :=
  ⟨conservationOfPreserves regime,
    fun conservation => conservation.preservesDistinctIdentities⟩

/-- Exact factorized capacity recovers separate preservation. -/
theorem preserves_of_exactRegimeCapacity
    {source : FiniteCarrier}
    {regime : ObligationRegime source}
    {minimum : Nat}
    (capacity : ExactRegimeSeparateCapacity regime minimum) :
    PreservesIdentitiesSeparately regime :=
  preserves_of_regimeAddressing capacity.attained

/--
Central capacity theorem: for any surjective finite regime, preserving the
constituted identities separately is equivalent to exact source-width
addressability through that regime.
-/
theorem preservesIdentitiesSeparately_iff_exactRegimeCapacity
    {source : FiniteCarrier}
    (regime : ObligationRegime source) :
    PreservesIdentitiesSeparately regime ↔
      Nonempty
        (ExactRegimeSeparateCapacity regime source.frontier.length) :=
  ⟨fun preserves => ⟨exactRegimeCapacityOfPreserves regime preserves⟩,
    fun witness =>
      match witness with
      | ⟨capacity⟩ => preserves_of_exactRegimeCapacity capacity⟩

/--
Compatibility vocabulary for the generic conservation certificate formerly
declared in a mixed role-history module. The authority is the regime-level
certificate above; no role history enters this definition.
-/
abbrev ConservesRoleIdentitiesAsDistinctSeparatelyAddressable
    {source : FiniteCarrier}
    (regime : ObligationRegime source) : Prop :=
  ConservesConstitutedIdentitiesDistinctlyAndSeparatelyAddressably regime

/-- Generic role-identity vocabulary delegates to regime conservation. -/
theorem roleIdentityConservationOfPreserves
    {source : FiniteCarrier}
    (regime : ObligationRegime source)
    (preserves : PreservesIdentitiesSeparately regime) :
    ConservesRoleIdentitiesAsDistinctSeparatelyAddressable regime :=
  conservationOfPreserves regime preserves

/-- The delegated role-identity vocabulary has exactly the injective content. -/
theorem preservesIdentitiesSeparately_iff_roleIdentityConservation
    {source : FiniteCarrier}
    (regime : ObligationRegime source) :
    PreservesIdentitiesSeparately regime ↔
      ConservesRoleIdentitiesAsDistinctSeparatelyAddressable regime :=
  preservesIdentitiesSeparately_iff_distinctSeparateConservation regime

end Extensive
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.Extensive.ObligationRegime
#print axioms ConstitutiveSearch.Extensive.ObligationRegime.asFiniteCarrier
#print axioms ConstitutiveSearch.Extensive.ObligationRegime.HasFullExtensiveWidth
#print axioms ConstitutiveSearch.Extensive.identityObligationRegime
#print axioms ConstitutiveSearch.Extensive.identityObligationRegime_fullWidth
#print axioms ConstitutiveSearch.Extensive.PreservesIdentitiesSeparately
#print axioms ConstitutiveSearch.Extensive.identityObligationRegime_preserves
#print axioms ConstitutiveSearch.Extensive.regime_width_le_source_width
#print axioms ConstitutiveSearch.Extensive.source_width_le_regime_width_of_preserves
#print axioms ConstitutiveSearch.Extensive.full_width_of_preserves
#print axioms ConstitutiveSearch.Extensive.preserves_of_full_width
#print axioms ConstitutiveSearch.Extensive.preservesIdentitiesSeparately_iff_fullWidth
#print axioms ConstitutiveSearch.Extensive.RegimeSeparateAddressingAt
#print axioms ConstitutiveSearch.Extensive.ConservesConstitutedIdentitiesDistinctlyAndSeparatelyAddressably
#print axioms ConstitutiveSearch.Extensive.ExactRegimeSeparateCapacity
#print axioms ConstitutiveSearch.Extensive.preserves_of_regimeAddressing
#print axioms ConstitutiveSearch.Extensive.exactRegimeCapacityOfPreserves
#print axioms ConstitutiveSearch.Extensive.conservationOfPreserves
#print axioms ConstitutiveSearch.Extensive.identityObligationRegime_conserves
#print axioms ConstitutiveSearch.Extensive.preservesIdentitiesSeparately_iff_distinctSeparateConservation
#print axioms ConstitutiveSearch.Extensive.preserves_of_exactRegimeCapacity
#print axioms ConstitutiveSearch.Extensive.preservesIdentitiesSeparately_iff_exactRegimeCapacity
#print axioms ConstitutiveSearch.Extensive.ConservesRoleIdentitiesAsDistinctSeparatelyAddressable
#print axioms ConstitutiveSearch.Extensive.roleIdentityConservationOfPreserves
#print axioms ConstitutiveSearch.Extensive.preservesIdentitiesSeparately_iff_roleIdentityConservation
/- AXIOM_AUDIT_END -/
