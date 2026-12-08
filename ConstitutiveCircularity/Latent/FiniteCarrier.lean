import ConstitutiveCircularity.Foundation.FinitePresentation

/-! A finite latent code bounds duplicate-free reachable lists without enumerating the ambient carrier. -/
set_option autoImplicit false
set_option genInjectivity false

namespace ConstitutiveSearch.ContinuationSignatures.Latent

universe u

structure FiniteLatentCode (Latent : Type u) where
  capacity : Nat
  encodeCode : Latent → Fin capacity
  injective : Function.Injective encodeCode
  decEq : DecidableEq Latent

theorem FiniteLatentCode.list_length_le_capacity
    {Latent : Type u}
    (code : FiniteLatentCode Latent)
    {values : List Latent}
    (nodup : values.Nodup) :
    values.length ≤ code.capacity := by
  let codes := values.map code.encodeCode
  let naturals := codes.map Fin.val
  have codesNodup : codes.Nodup :=
    ConstitutiveSearch.Constructive.list_nodup_map
      code.encodeCode code.injective nodup
  have naturalsNodup : naturals.Nodup :=
    ConstitutiveSearch.Constructive.list_nodup_map
      Fin.val
      (fun left right same => Fin.ext same)
      codesNodup
  have contained : naturals ⊆
      ConstitutiveSearch.FinitePresentation.naturalsBelow code.capacity := by
    intro value member
    let ⟨encoded, _encodedMember, encodedExact⟩ :=
      ConstitutiveSearch.Constructive.list_mem_map_preimage Fin.val member
    cases encodedExact
    exact ConstitutiveSearch.FinitePresentation.naturalsBelow_complete
      encoded.val encoded.isLt
  have bound : naturals.length ≤
      (ConstitutiveSearch.FinitePresentation.naturalsBelow code.capacity).length :=
    ConstitutiveSearch.FinitePresentation.nodup_length_le_of_subset
      naturalsNodup contained
  calc
    values.length = codes.length :=
      (ConstitutiveSearch.Constructive.list_length_map code.encodeCode values).symm
    _ = naturals.length :=
      (ConstitutiveSearch.Constructive.list_length_map Fin.val codes).symm
    _ ≤ (ConstitutiveSearch.FinitePresentation.naturalsBelow code.capacity).length :=
      bound
    _ = code.capacity :=
      ConstitutiveSearch.FinitePresentation.naturalsBelow_length code.capacity

end ConstitutiveSearch.ContinuationSignatures.Latent

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteLatentCode
#print axioms ConstitutiveSearch.ContinuationSignatures.Latent.FiniteLatentCode.list_length_le_capacity
/- AXIOM_AUDIT_END -/
