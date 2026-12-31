import AlgebraicFPP.TangentCover

/-! Fibres and differentials of an affine quotient by a translation of order two. -/
noncomputable section
open Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ClassicalFPP.Rotation
open RationalComodule

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (i : A →ₐc[ℂ] B) (σ : B →ₐ[ℂ] B) (z : B →ₐ[ℂ] ℂ)
  (h : Function.Involutive σ) (hs : ∀ x, σ x = x → ∃ a, i a = x)
  (hz : ∀ x, Coalgebra.counit (R := ℂ) (σ x) = z x)
local notation "ε" => Bialgebra.counitAlgHom ℂ B

private theorem alternatives {f g : B →ₗ[ℂ] ℂ} (hp : ∀ x, f x * g x = 0) :
    f = 0 ∨ g = 0 := by
  by_cases hf : f = 0
  · exact .inl hf
  right
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := not_forall.mp (fun h ↦ hf (LinearMap.ext h))
  have gx := (mul_eq_zero.mp (hp x)).resolve_left hx
  ext y
  change g y = 0
  by_contra hy
  have fy := (mul_eq_zero.mp (hp y)).resolve_right hy
  have H := hp (x+y)
  rw [map_add,map_add,fy,gx,add_zero,zero_add] at H
  exact mul_ne_zero hx hy H

include h hs hz in
theorem point_kernel (k : B →ₐ[ℂ] ℂ) (hk : ∀ a, k (i a) = Coalgebra.counit (R := ℂ) (i a)) :
    k = ε ∨ k = z := by
  have fix (x : B) (hx : σ x = x) : k x = Coalgebra.counit (R := ℂ) x := by
    obtain ⟨a,rfl⟩ := hs x hx
    exact hk a
  suffices k.toLinearMap - (ε).toLinearMap = 0 ∨ k.toLinearMap - z.toLinearMap = 0 by
    exact this.imp (fun e ↦ AlgHom.ext (LinearMap.congr_fun (sub_eq_zero.mp e)))
      (fun e ↦ AlgHom.ext (LinearMap.congr_fun (sub_eq_zero.mp e)))
  apply alternatives
  intro x
  have a := fix (x+σ x) (by rw [map_add,h x,add_comm])
  have b := fix (x*σ x) (by rw [map_mul,h x,mul_comm])
  rw [map_add,map_add,hz] at a
  rw [map_mul,← Bialgebra.counitAlgHom_apply,map_mul,Bialgebra.counitAlgHom_apply,
    Bialgebra.counitAlgHom_apply,hz] at b
  change (k x - Coalgebra.counit (R := ℂ) x) * (k x - z x) = 0
  linear_combination k x * a - b

include h hs hz in
theorem tangent_kernel (hne : z ≠ ε) : Function.Injective (coordinateTangentMap i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  have fix (x : B) (hx : σ x = x) : tangentFunctional B D x = 0 := by
    obtain ⟨a,rfl⟩ := hs x hx
    have e := LinearMap.congr_fun (coordinateTangentMap_functional i D).symm a
    rw [hD] at e
    exact e.trans (by change Coalgebra.counit (R := ℂ) ((0 : AlgebraicGroupLieAlgebra ℂ A).val a) = 0
                      simp)
  have H : tangentFunctional B D = 0 ∨ z.toLinearMap - (ε).toLinearMap = 0 := by
    apply alternatives
    intro x
    have a := fix (x+σ x) (by rw [map_add,h x,add_comm])
    have b := fix (x*σ x) (by rw [map_mul,h x,mul_comm])
    rw [map_add] at a
    rw [tangentFunctional_mul,hz] at b
    change tangentFunctional B D x * (z x - Coalgebra.counit (R := ℂ) x) = 0
    linear_combination b - Coalgebra.counit (R := ℂ) x * a
  apply tangentFunctional_injective
  rw [H.resolve_right (fun e ↦ hne (AlgHom.ext (LinearMap.congr_fun (sub_eq_zero.mp e))))]
  ext x
  change 0 = Coalgebra.counit (R := ℂ) ((0 : AlgebraicGroupLieAlgebra ℂ B).val x)
  simp

end ClassicalFPP.Rotation
