import ClassicalFPP.TypeABlockNormalization
import Mathlib.Topology.Instances.Sign

/-! The determinant sign character of the real general linear group. -/

noncomputable section
open Filter Matrix ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator Topology

namespace ClassicalFPP.MatrixNormalization

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign of the determinant, regarded as a complex character. -/
def detSignCharacter : GL n ℝ →* ℂˣ :=
  ((Units.map Complex.ofRealHom).comp (Matrix.GeneralLinearGroup.det : GL n ℝ →* ℝˣ)) *
    parameterCharacter (logAbsDet (n := n))
      ((-1 : ℂ) • Algebra.linearMap ℝ ℂ)

theorem detSignCharacter_apply (g : GL n ℝ) :
    (detSignCharacter (n := n) g : ℂ) =
      (SignType.sign g.val.det : ℂ) := by
  let a := g.val.det
  have ha : a ≠ 0 := g.det_ne_zero
  have habs : |a| > 0 := abs_pos.mpr ha
  change (a : ℂ) * Complex.exp (-1 * (Real.log a : ℂ)) =
    (SignType.sign a : ℂ)
  rw [neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp,
    ← Real.log_abs a, Real.exp_log habs]
  rw [← Complex.ofReal_inv]
  have hs : a / |a| = (SignType.sign a : ℝ) := by
    apply (div_eq_iff (ne_of_gt habs)).2
    simpa [mul_comm] using (sign_mul_abs a).symm
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hs
  cases hsign : SignType.sign a <;> simpa [div_eq_mul_inv, hsign] using hc

theorem detSignCharacter_continuous :
    Continuous (detSignCharacter (n := n)) := by
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  change Continuous (fun g : GL n ℝ => (detSignCharacter g : ℂ))
  simp_rw [detSignCharacter_apply]
  rw [continuous_iff_continuousAt]
  intro g
  have hd : Continuous (fun h : GL n ℝ => h.val.det) :=
    (contDiff_det (𝕜 := ℝ) (n := n)).continuous.comp Units.continuous_val
  have hs : ContinuousAt (fun h : GL n ℝ => SignType.sign h.val.det) g :=
    ContinuousAt.comp (f := fun h : GL n ℝ => h.val.det)
      (continuousAt_sign_of_ne_zero g.det_ne_zero) hd.continuousAt
  exact (continuous_of_discreteTopology (f := fun s : SignType => (s : ℂ))).continuousAt.comp hs

/-- Along a continuous germ through the identity, the determinant sign
character is identically one in a neighborhood of the base point. -/
theorem detSignCharacter_eventually_eq_one {X : Type*} [TopologicalSpace X]
    {x : X} (g : X → GL n ℝ) (hg : ContinuousAt g x) (h₀ : g x = 1) :
    ∀ᶠ y in 𝓝 x, detSignCharacter (g y) = 1 := by
  have hd : ContinuousAt (fun y ↦ (g y).val.det) x :=
    ((contDiff_det (𝕜 := ℝ) (n := n)).continuous.comp Units.continuous_val).continuousAt.comp hg
  have hp : ∀ᶠ y in 𝓝 x, 0 < (g y).val.det :=
    hd.eventually (eventually_gt_nhds (by simpa only [h₀, Units.val_one, Matrix.det_one] using zero_lt_one))
  filter_upwards [hp] with y hy
  apply Units.ext
  rw [detSignCharacter_apply, sign_pos hy]
  rfl

end ClassicalFPP.MatrixNormalization
