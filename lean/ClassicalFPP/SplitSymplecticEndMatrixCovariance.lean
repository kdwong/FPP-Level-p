import ClassicalFPP.SplitSymplecticEndTensorEquivariance

/-! Congruence covariance of the explicit symmetric matrices in Lemma 4.8. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem mul_endTargetMatrix_apply
    (g : Matrix I I ℂ) (v : I → ℂ) (a b c : I) :
    (g * endTargetMatrix v a) b c =
      (g b a * v c + if c = a then (g *ᵥ v) b else 0) / 2 := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, endTargetMatrix]
  simp_rw [← mul_div_assoc, mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp

private theorem congruence_endTargetMatrix_apply
    (g : Matrix I I ℂ) (v : I → ℂ) (a b c : I) :
    (g * endTargetMatrix v a * g.transpose) b c =
      (g b a * (g *ᵥ v) c + g c a * (g *ᵥ v) b) / 2 := by
  rw [Matrix.mul_apply]
  simp_rw [mul_endTargetMatrix_apply]
  simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  simp_rw [div_mul_eq_mul_div, add_mul]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

theorem endTargetMatrix_congruence
    (g h : Matrix I I ℂ) (hginv : g * h = 1) (v : I → ℂ) (j : I) :
    (∑ a, h a j •
      (g * endTargetMatrix v a * g.transpose)) =
        endTargetMatrix (g *ᵥ v) j := by
  ext b c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    congruence_endTargetMatrix_apply, endTargetMatrix]
  have hentry (d : I) :
      (∑ a, g d a * h a j) = if d = j then 1 else 0 := by
    have he := congrArg (fun M : Matrix I I ℂ => M d j) hginv
    simpa only [Matrix.mul_apply, Matrix.one_apply] using he
  calc
    (∑ a, h a j *
      ((g b a * (g *ᵥ v) c + g c a * (g *ᵥ v) b) / 2)) =
        ((∑ a, g b a * h a j) * (g *ᵥ v) c +
          (∑ a, g c a * h a j) * (g *ᵥ v) b) / 2 := by
      simp_rw [← mul_div_assoc, mul_add]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_mul, Finset.sum_mul]
      congr 1
      congr 1
      all_goals apply Finset.sum_congr rfl
      all_goals intro a _
      all_goals ring
    _ = _ := by rw [hentry b, hentry c]; split_ifs <;> simp_all

theorem endTargetMatrix_unitary_congruence
    (g : Matrix.unitaryGroup I ℂ) (v : I → ℂ) (j : I) :
    (∑ a, (g⁻¹).val a j • (g.val * endTargetMatrix v a * g.val.transpose)) =
      endTargetMatrix (g.val *ᵥ v) j :=
  endTargetMatrix_congruence g.val (g⁻¹).val
    (by simpa only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val] using
      congrArg Subtype.val (mul_inv_cancel g)) v j
end ClassicalFPP.SplitSymplecticEnd
