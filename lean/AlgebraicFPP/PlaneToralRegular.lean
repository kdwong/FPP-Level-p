import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneToralSquare

/-! A regular torus in the even orthogonal group. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PlaneRotation
open SectionSeven.Axes
variable {n : ℕ}
local notation "ι" => Fin n × Bool

theorem toral_regular (x : Fin n → ℂ) (hx : Function.Injective fun i ↦ -(x i)^2)
    (Y : Matrix (ι) (ι) ℂ) (hy : Yᵀ = -Y) :
    ∃ a : Fin n → ℂ, ∃ Z : Matrix (ι) (ι) ℂ,
      Zᵀ = -Z ∧ Y = toral a + ⁅Z,toral x⁆ := by
  let μ : Fin n → ℂ := fun i ↦ -(x i)^2
  let a : Fin n → ℂ := fun i ↦ Y (i,true) (i,false)
  let B : Matrix (ι) (ι) ℂ := Matrix.of fun i j ↦ Y i j / (μ j.1 - μ i.1)
  have e (i j : ι) : Y j i = -Y i j := congrFun (congrFun hy i) j
  have hb : Bᵀ = B := by
    ext i j
    change Y j i / _ = Y i j / _
    rw [e i j,←neg_sub (μ j.1),neg_div_neg_eq]
  let D := toral x
  refine ⟨a, B * D + D * B, ?_, ?_⟩
  · rw [transpose_add,transpose_mul,transpose_mul,hb,show Dᵀ = -D from toral_transpose x]
    simp [add_comm]
  rw [Ring.lie_def,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,Matrix.mul_assoc,
    ←Matrix.mul_assoc D D,show D * D = _ from toral_squared x]
  rw [add_comm (_ * (B * D)),add_sub_add_right_eq_sub]
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,toral_apply]
  change _ = _ + (Y (i,b) (j,c) / (μ j - μ i) * μ j -
    μ i * (Y (i,b) (j,c) / (μ j - μ i)))
  rw [mul_comm (μ i),←mul_sub]
  by_cases hij : i = j
  · subst j
    have h (z : ι) : Y z z = 0 := by
      have h' := e z z
      linear_combination h' / 2
    cases b <;> cases c <;> simp [h,a]
    exact e _ _
  · rw [if_neg hij,zero_add,div_mul_cancel₀ _ (sub_ne_zero.mpr (hx.ne (Ne.symm hij)))]

theorem exists_regular (n : ℕ) :
    ∃ x : Fin n → ℂ, Function.Injective fun i ↦ -(x i)^2 := by
  refine ⟨fun i ↦ i.val, ?_⟩
  intro i j e
  apply Fin.ext
  change -((i.val:ℂ)^2) = -((j.val:ℂ)^2) at e
  have e₀ : i.val^2 = j.val^2 := by exact_mod_cast neg_inj.mp e
  nlinarith

#print axioms exists_regular
#print axioms toral_regular
end PlaneRotation
end ClassicalFPP.OrdinaryGrading
