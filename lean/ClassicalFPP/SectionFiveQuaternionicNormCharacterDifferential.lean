import ClassicalFPP.SectionFiveQuaternionicLineDifferential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Smoothness and the actual differential of the prescribed reduced-norm character. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Quaternion Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The original reduced-norm character is smooth for every real exponent. -/
theorem quaternionicReducedNormPower_smooth (x : ℝ) :
    ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, ℂ) ∞ (quaternionicReducedNormPower x) := by
  have hn : ContMDiff 𝓘(ℝ, ℍ) 𝓘(ℝ, ℝ) ∞ (fun q : ℍˣ ↦ ‖(q : ℍ)‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp Units.contMDiff_val
  intro q
  have hp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : ℝ ↦ t ^ x) (‖(q : ℍ)‖ ^ 2) :=
    (Real.contDiffAt_rpow_const_of_ne
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Units.ne_zero q)))).contMDiffAt
  have h := Complex.ofRealCLM.contMDiffAt.comp q (hp.comp q (hn q))
  convert h using 1
  funext u
  exact quaternionicReducedNormPower_apply x u

/-- The actual manifold differential of Nrd^x is twice x times the
real component of the actual quaternionic tangent. -/
theorem quaternionicReducedNormPower_differential
    (x : ℝ) (Y : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) :
    mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℂ) (quaternionicReducedNormPower x) 1 Y =
      ((2 * x * (LieGroups.unitsLieAlgebraEquiv Y).re : ℝ) : ℂ) := by
  have hd : HasFDerivAt (fun q : ℍ ↦ (‖q‖ ^ 2) ^ x)
      (x • (2 • innerSL ℝ (1 : ℍ))) (1 : ℍ) := by
    simpa only [norm_one, one_pow, Real.one_rpow, mul_one] using
      (hasStrictFDerivAt_norm_sq (1 : ℍ)).hasFDerivAt.rpow_const
        (p := x) (Or.inl (by simp))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp (1 : ℍ) hd
  have he : (quaternionicReducedNormPower x : ℍˣ → ℂ) =
      (Complex.ofRealCLM ∘ (fun q : ℍ ↦ (‖q‖ ^ 2) ^ x)) ∘ (Units.val : ℍˣ → ℍ) := by
    funext q
    exact quaternionicReducedNormPower_apply x q
  rw [he]
  rw [mfderiv_comp_apply (1 : ℍˣ) hc.hasMFDerivAt.mdifferentiableAt
    ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp)),
    Units.val_one, hc.hasMFDerivAt.mfderiv,
    ← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
  change (((x • ((2 : ℕ) • inner ℝ (1 : ℍ)
    (LieGroups.unitsLieAlgebraEquiv Y)) : ℝ) : ℂ)) = _
  simp only [Quaternion.inner_def, one_mul, Quaternion.re_star, nsmul_eq_mul, smul_eq_mul]
  congr 1
  ring

/-- In the original two-dimensional defining coordinates, the same
differential is x times the trace, with no choice of a comparison map. -/
theorem quaternionicReducedNormPower_differential_trace
    (x : ℝ) (Y : GroupLieAlgebra 𝓘(ℝ, ℍ) ℍˣ) :
    mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℂ) (quaternionicReducedNormPower x) 1 Y =
      (x : ℂ) * (quaternionicLineLeftMatrix (LieGroups.unitsLieAlgebraEquiv Y)).trace := by
  rw [quaternionicReducedNormPower_differential]
  simp only [quaternionicLineLeftMatrix, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, quaternionComplexCoordinates_fst] <;> ring

end ClassicalFPP.SectionFive
