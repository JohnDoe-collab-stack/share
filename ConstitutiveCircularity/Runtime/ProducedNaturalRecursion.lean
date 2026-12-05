import ConstitutiveCircularity.Runtime.ProducedNatural

/-!
# Internal recursion and induction for produced naturals

These principles eliminate the produced history directly.  They import no
numeric readout and perform no recursion on the host natural numbers.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

namespace ProducedNatural

universe uMotive

/-- Direct recursion over produced unary histories. -/
def foldC
    {Motive : Type uMotive}
    (atZero : Motive)
    (atSucc : Motive → Motive) :
    ProducedNatural → Motive
  | .zeroC => atZero
  | .succC prior => atSucc (foldC atZero atSucc prior)

@[simp] theorem foldC_zero
    {Motive : Type uMotive}
    (atZero : Motive)
    (atSucc : Motive → Motive) :
    foldC atZero atSucc zeroC = atZero := rfl

@[simp] theorem foldC_succ
    {Motive : Type uMotive}
    (atZero : Motive)
    (atSucc : Motive → Motive)
    (source : ProducedNatural) :
    foldC atZero atSucc source.succC =
      atSucc (foldC atZero atSucc source) := rfl

/-- Direct dependent induction over produced unary histories. -/
theorem inductionC
    {Motive : ProducedNatural → Prop}
    (atZero : Motive zeroC)
    (atSucc : (source : ProducedNatural) →
      Motive source → Motive source.succC) :
    (source : ProducedNatural) → Motive source
  | .zeroC => atZero
  | .succC prior => atSucc prior (inductionC atZero atSucc prior)

/-- Pointwise uniqueness of every recursor satisfying the two computation
equations. -/
theorem foldC_unique
    {Motive : Type uMotive}
    (atZero : Motive)
    (atSucc : Motive → Motive)
    (candidate : ProducedNatural → Motive)
    (candidateZero : candidate zeroC = atZero)
    (candidateSucc : (source : ProducedNatural) →
      candidate source.succC = atSucc (candidate source)) :
    (source : ProducedNatural) →
      candidate source = foldC atZero atSucc source
  | .zeroC => candidateZero
  | .succC prior => by
      calc
        candidate prior.succC = atSucc (candidate prior) :=
          candidateSucc prior
        _ = atSucc (foldC atZero atSucc prior) :=
          congrArg atSucc
            (foldC_unique atZero atSucc candidate
              candidateZero candidateSucc prior)
        _ = foldC atZero atSucc prior.succC := rfl

end ProducedNatural
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.foldC
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.foldC_zero
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.foldC_succ
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.inductionC
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.ProducedNatural.foldC_unique
/- AXIOM_AUDIT_END -/
