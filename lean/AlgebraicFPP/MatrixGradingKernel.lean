import AlgebraicFPP.NegativeMatrixEntries

/-! The radical acts trivially on a scalar eigenspace stable under a matrix parabolic. -/
noncomputable section
open LieAlgebra CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace NegativeMatrixEntries
open Matrix
variable {ι g : Type} [Fintype ι] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
  (ρ : g ≃ₗ⁅ℂ⁆ Matrix ι ι ℂ) (a : ι → ℝ)

variable {p : LieSubalgebra ℂ g}

/-- A matrix in the positive radical is a commutator with the
grading element in the same parabolic. -/
theorem positive_bracket (hp : ∀ x, x ∈ p ↔ ∀ i j, a i < a j → ρ x i j = 0)
    (z : p) (hz : ρ z.val = diagonal (fun i ↦ (a i : ℂ))) (x : p)
    (hx : ∀ i j, a i = a j → ρ x.val i j = 0) :
    ∃ y : p, ⁅z,y⁆ = x := by
  let M : Matrix ι ι ℂ := Matrix.of fun i j ↦ ρ x.val i j / ((a i : ℂ) - a j)
  have hM : ρ.symm M ∈ p := by
    apply (hp _).mpr
    intro i j hij
    rw [LieEquiv.apply_symm_apply]
    exact (congrArg (fun v : ℂ ↦ v / ((a i : ℂ) - a j))
      ((hp x.val).mp x.property i j hij)).trans (zero_div _)
  refine ⟨⟨ρ.symm M,hM⟩,Subtype.ext (ρ.injective ?_)⟩
  change ρ ⁅z.val,ρ.symm M⁆ = ρ x.val
  rw [ρ.map_lie,hz,LieEquiv.apply_symm_apply,Ring.lie_def]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm _ (M i j),← mul_sub]
  by_cases h : a i = a j
  · rw [h,sub_self,mul_zero,hx i j h]
  change ρ x.val i j / ((a i : ℂ) - a j) * _ = _
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (fun e ↦ h (Complex.ofReal_injective e)))

theorem equal_action_of_grading {V : Type} [AddCommGroup V] [Module ℂ V]
    (hp : ∀ x, x ∈ p ↔ ∀ i j, a i < a j → ρ x i j = 0)
    (z : p) (hz : ρ z.val = diagonal (fun i ↦ (a i : ℂ)))
    (σ : p →ₗ⁅ℂ⁆ Module.End ℂ V) {s : ℂ} (hs : ∀ v, σ z v = s • v)
    (x y : p) (he : ∀ i j, a i = a j → ρ x.val i j = ρ y.val i j) :
    σ x = σ y := by
  obtain ⟨w,hw⟩ := positive_bracket ρ a hp z hz (x-y) (by
    intro i j h
    change ρ (x.val-y.val) i j = 0
    rw [map_sub,Matrix.sub_apply,sub_eq_zero]
    exact he i j h)
  apply sub_eq_zero.mp
  rw [← map_sub,← hw,σ.map_lie,Ring.lie_def]
  ext v
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,hs,hs,
    map_smul,sub_self,LinearMap.zero_apply]

end NegativeMatrixEntries

end ClassicalFPP
