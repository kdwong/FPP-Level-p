import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagMotion
import ClassicalFPP.SectionSixAxisParameters

/-! Normalizations of the functional on the real split centre. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 460000
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder

variable (R : IntegralDatum)

def scalarCoordinates : R.SplitCoordinates (Fin R.blockNumber → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ R.slot

/-- Dimension of the real block on which the scalar acts. -/
def blockDimension (p : Fin R.blockNumber) : ℂ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 2) (R.slot.symm p)

@[simp] theorem line_dimension (i : Fin R.f) : R.blockDimension (R.slot (.inl i)) = 1 := by
  rw [blockDimension, Equiv.symm_apply_apply]; rfl

@[simp] theorem plane_dimension (i : Fin R.r) : R.blockDimension (R.slot (.inr i)) = 2 := by
  rw [blockDimension, Equiv.symm_apply_apply]; rfl

theorem blockDimension_ne_zero (p : Fin R.blockNumber) : R.blockDimension p ≠ 0 := by
  obtain ⟨i|a,rfl⟩ := R.slot.surjective p
  · rw [line_dimension]; exact one_ne_zero
  · rw [plane_dimension]; norm_num

def determinantParameter (z : Fin R.blockNumber → ℝ) : Module.Dual ℂ (Fin R.blockNumber → ℂ) :=
  ∑ p, (R.blockDimension p * (z p : ℂ)) • (LinearMap.proj p)

theorem determinant_apply (z : Fin R.blockNumber → ℝ) (u : Fin R.blockNumber → ℂ) :
    R.determinantParameter z u =
      (∑ i, (z (R.slot (.inl i)) : ℂ) * u (R.slot (.inl i))) +
      ∑ a, 2 * (z (R.slot (.inr a)) : ℂ) * u (R.slot (.inr a)) := by
  simp only [determinantParameter, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rw [← R.slot.sum_comp (fun p ↦ R.blockDimension p * (z p : ℂ) * u p)]
  unfold Blocks
  rw [Fintype.sum_sum_type]
  simp only [line_dimension, plane_dimension, one_mul]

theorem determinant_initial :
    R.determinantParameter R.exponents = R.parameterAt R.scalarCoordinates R.x := by
  apply LinearMap.ext
  intro u
  rw [determinant_apply,parameterAt_apply]
  simp only [exponents_line,exponents_plane]
  rfl

theorem determinant_ray (I : Finset (Fin R.f)) (t : SectionSeven.Ray) :
    R.determinantParameter (SignedOrder.line R.exponents (R.movingBlocks I) t) =
      R.parameterAt R.scalarCoordinates R.x + (t.val : ℂ) • R.lineDirection R.scalarCoordinates I := by
  rw [← parameterAt_lineAt]
  apply LinearMap.ext
  intro u
  rw [determinant_apply, parameterAt_apply]
  simp only [SignedOrder.line,move,moving_line,static_plane,exponents_line,exponents_plane,
    if_false,add_zero]
  rfl

#print axioms determinant_ray
end ClassicalFPP.SectionSix.IntegralDatum
