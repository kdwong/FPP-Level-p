import AlgebraicFPP.GeneratedPointAction
import AlgebraicFPP.ExponentialFixed

/-! Connectedness of the real subgroup closure after complexification. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open TauCeti.Comodule

private theorem derivative_zero {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    (D : AlgebraicGroupLieAlgebra ℂ C) {x : C} (h : x * x = x) :
    lieAction C D x = 0 := by
  have hd : D.val x = x * D.val x + x * D.val x := by
    simpa only [smul_eq_mul] using (congrArg D.val h).symm.trans (D.val.leibniz x x)
  have hu := congrArg (x * ·) hd
  rw [mul_add,← mul_assoc,h] at hu
  have hx : x * D.val x = 0 := by
    linear_combination -hu
  have he : D.val x = 0 := by rw [hd,hx,add_zero]
  exact (congrArg (fun f : Derivation ℂ C C ↦ f x)
    (extend_evaluateDerivationAtIdentity ℂ C D.val D.property)).trans he

variable (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
local notation "C₀" => ℂ ⊗[ℝ] coordinate U

/-- A regular idempotent on the closure is fixed by every generator,
hence it is constant. This proves algebraic connectedness. -/
theorem generated_connected (x : ℂ ⊗[ℝ] coordinate U) (hx : x * x = x) :
    x = 0 ∨ x = 1 := by
  let c : TauCeti.Comodule ℂ (C₀) (C₀) := inferInstance
  let ε := Bialgebra.counitAlgHom ℂ (C₀)
  have hv (p : generated U) : atPoint (points (generated U) p).ofConv c x = x := by
    refine generated_fixed U (points (generated U)) c x ?_ p
    intro D Z hD hZ t
    obtain ⟨E,he⟩ := tangent_lift hD hZ
    have h : Exponential D t (complexPoint A (exponentialPoint Z t).ofConv) :=
      hZ.expansion t
    have hf := h.restrict (restrict U) (restrict_surjective U) he
      (points_apply (generated U) ⟨_,exponential_mem hD hZ t⟩)
    exact hf.fixed c x (derivative_zero E hx)
  have he (p : generated U) :
      complexPoint (coordinate U) (point (generated U) p) x = ε x := by
    let q := (points (generated U) p).ofConv
    have h := coefficient_component c q.toLinearMap (Coalgebra.counit (R := ℂ)) x
    change q (matrixCoefficient (C := C₀) (Coalgebra.counit (R := ℂ)) x) =
      ε (atPoint (points (generated U) p).ofConv c x) at h
    rw [matrixCoefficient_counit_self,hv] at h
    exact h
  have hid : ε x * ε x = ε x := by rw [← map_mul,hx]
  have hh : ε x = 0 ∨ ε x = 1 :=
    (mul_eq_zero.mp (show ε x * (ε x - 1) = 0 by rw [mul_sub,hid,mul_one,sub_self])).imp_right
      sub_eq_zero.mp
  rcases hh with hz|ho
  · exact .inl (separating (generated U) _ _ fun p ↦ by rw [he,hz,map_zero])
  exact .inr (separating (generated U) _ _ fun p ↦ by rw [he,ho,map_one])

end ClassicalFPP.CompactFactor
