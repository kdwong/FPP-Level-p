import SharedGK.Modules.Basic
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Differentiation of the quaternionic multipliers at an end. -/

noncomputable section
open scoped Quaternion

namespace ClassicalFPP.SectionFive

theorem quaternionicNormSq_rpow (q : ℍ) (a : ℝ) :
    Quaternion.normSq q ^ a = ‖q‖ ^ (2 * a) := by
  rw [Real.rpow_mul (norm_nonneg q), Real.rpow_two, pow_two,
    Quaternion.normSq_eq_norm_mul_self]

def quaternionicEndLine (Q : ℍ) (t : ℝ) : ℍ := 1 - t • Q

theorem quaternionicEndLine_hasDerivAt (Q : ℍ) :
    HasDerivAt (quaternionicEndLine Q) (-Q) 0 := by
  simpa [quaternionicEndLine] using!
    (hasDerivAt_const (0 : ℝ) (1 : ℍ)).sub ((hasDerivAt_id 0).smul_const Q)

theorem quaternionicEndLine_normSq_hasDerivAt (Q : ℍ) :
    HasDerivAt (fun t ↦ Quaternion.normSq (quaternionicEndLine Q t)) (-2 * Q.re) 0 := by
  simpa [Quaternion.normSq_eq_norm_mul_self, pow_two, Quaternion.inner_def,
    quaternionicEndLine, neg_mul] using (quaternionicEndLine_hasDerivAt Q).norm_sq

theorem quaternionicEndLine_inv_hasDerivAt (Q : ℍ) :
    HasDerivAt (fun t ↦ (quaternionicEndLine Q t)⁻¹) Q 0 := by
  simpa [quaternionicEndLine] using!
    (hasFDerivAt_inv' (𝕜 := ℝ) (show quaternionicEndLine Q 0 ≠ 0 by simp [quaternionicEndLine])).comp_hasDerivAt
      0 (quaternionicEndLine_hasDerivAt Q)

/-- The weight-one multiplier, written using `Nrd(q)=normSq(q)`. -/
def quaternionicWeightOneMultiplier (x : ℝ) (d : ℕ) (q w : ℍ) : ℍ :=
  Quaternion.normSq q ^ (-x - (d : ℝ)) • (q⁻¹ * w)

theorem quaternionicWeightOneMultiplier_hasDerivAt (x : ℝ) (d : ℕ) (Q w : ℍ) :
    HasDerivAt (fun t ↦ quaternionicWeightOneMultiplier x d (quaternionicEndLine Q t) w)
      ((((x + d + 1) • Q) + (x + d) • star Q) * w) 0 := by
  have hp : HasDerivAt (fun t ↦ Quaternion.normSq (quaternionicEndLine Q t) ^ (-x - (d : ℝ)))
      (2 * (x + d) * Q.re) 0 := by
    convert (quaternionicEndLine_normSq_hasDerivAt Q).rpow_const (p := -x - (d : ℝ))
      (Or.inl (by simp [quaternionicEndLine])) using 1
    simp [quaternionicEndLine]; ring
  have h := hp.smul ((quaternionicEndLine_inv_hasDerivAt Q).mul_const w)
  change HasDerivAt (fun t ↦ Quaternion.normSq (quaternionicEndLine Q t) ^ (-x - (d : ℝ)) •
    ((quaternionicEndLine Q t)⁻¹ * w)) _ 0
  convert! h using 1
  simp only [quaternionicEndLine, zero_smul, sub_zero, map_one, Real.one_rpow,
    inv_one, one_mul, one_smul]
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

def quaternionicSphericalMultiplier (x : ℝ) (m : ℕ) (q : ℍ) : ℝ :=
  Quaternion.normSq q ^ (-x - (m : ℝ) - 3 / 2)

theorem quaternionicSphericalMultiplier_hasDerivAt (x : ℝ) (m : ℕ) (Q : ℍ) :
    HasDerivAt (fun t ↦ quaternionicSphericalMultiplier x m (quaternionicEndLine Q t))
      ((2 * x + 2 * m + 3) * Q.re) 0 := by
  unfold quaternionicSphericalMultiplier
  convert (quaternionicEndLine_normSq_hasDerivAt Q).rpow_const (p := -x - (m : ℝ) - 3 / 2)
    (Or.inl (by simp [quaternionicEndLine])) using 1
  simp [quaternionicEndLine]; ring

end ClassicalFPP.SectionFive
