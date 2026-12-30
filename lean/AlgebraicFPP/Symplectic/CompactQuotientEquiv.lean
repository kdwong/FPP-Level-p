import SharedGK.Modules.Basic

/-! Uniqueness of a surjective Hopf quotient with prescribed kernel. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A B D : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

theorem compact_quotient_equiv (u : A →ₐc[ℂ] B) (v : A →ₐc[ℂ] D)
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (he : ∀ x, u x = 0 ↔ v x = 0) :
    ∃ e : B ≃ₐc[ℂ] D, e.toBialgHom.comp u = v := by
  have hker : RingHom.ker u.toAlgHom.toRingHom ≤ RingHom.ker v.toAlgHom.toRingHom :=
    fun x hx ↦ (he x).mp hx
  let f := u.toAlgHom.liftOfSurjective hu
    v.toAlgHom hker
  have hf : f.comp u.toAlgHom = v.toAlgHom :=
    AlgHom.liftOfSurjective_comp _ hu _ hker
  have hf' (x : A) : f (u x) = v x := DFunLike.congr_fun hf x
  let r : B →ₐc[ℂ] D := BialgHom.ofAlgHom f (by
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := hu b
    change Coalgebra.counit (R := ℂ) (f (u x)) =
      Coalgebra.counit (R := ℂ) (u x)
    rw [hf', CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]) (by
    apply AlgHom.ext
    intro b
    obtain ⟨x, rfl⟩ := hu b
    change TensorProduct.map f.toLinearMap f.toLinearMap
      (Coalgebra.comul (R := ℂ) (u x)) =
      Coalgebra.comul (R := ℂ) (f (u x))
    rw [hf', ← CoalgHomClass.map_comp_comul_apply u,
      ← CoalgHomClass.map_comp_comul_apply v]
    generalize Coalgebra.comul (R := ℂ) x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul]
      change f (u x) ⊗ₜ[ℂ] f (u y) =
        v x ⊗ₜ[ℂ] v y
      rw [hf', hf'])
  have hinj : Function.Injective r := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨x,rfl⟩ := hu b
    exact (he x).mpr ((hf' x).symm.trans hb)
  have hsurj : Function.Surjective r := by
    intro z
    obtain ⟨x,rfl⟩ := hv z
    exact ⟨u x,hf' x⟩
  exact ⟨BialgEquiv.ofBijective r ⟨hinj,hsurj⟩,BialgHom.ext hf'⟩

end ClassicalFPP
