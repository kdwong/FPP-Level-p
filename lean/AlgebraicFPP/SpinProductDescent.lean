import ClassicalFPP.SectionSevenContraction

/-! A prescribed identification on a covering group gives the
target representation on its original tensor space. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open Representation

theorem compact_product_target {K H : Type*} [Group K] [Group H]
    {p : H →* K} {ρ : Representation ℂ K X} {π : Representation ℂ H Y}
    (E : Representation.Equiv (ρ.comp p) π) :
    ∃ σ : Representation ℂ K Y, σ.comp p = π ∧ Nonempty (σ.Equiv ρ) := by
  let e := E.toLinearEquiv
  let σ : Representation ℂ K Y :=
    { toFun := fun k ↦ e.conj (ρ k)
      map_one' := by
        apply LinearMap.ext
        intro y
        rw [LinearEquiv.conj_apply_apply,map_one,End.one_apply]
        exact e.apply_symm_apply y
      map_mul' := fun a b ↦ by
        rw [map_mul]
        exact e.conj_comp (ρ b) (ρ a) }
  refine ⟨σ,?_,⟨Representation.Equiv.mk e.symm ?_⟩⟩
  · apply DFunLike.ext
    intro h
    apply LinearMap.ext
    intro y
    change e (ρ (p h) (e.symm y)) = π h y
    exact (LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' h) (e.symm y)).trans
      (congrArg (π h) (e.apply_symm_apply y))
  intro k
  apply LinearMap.ext
  intro y
  exact e.symm_apply_apply (ρ k (e.symm y))

end ClassicalFPP.SectionSeven
