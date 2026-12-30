import ClassicalFPP.SectionFourTrivialLocal
import ClassicalFPP.SectionFourSignLocalIntegrals
import ClassicalFPP.SplitSymplecticEndOriginalKnappStein

/-! Regularity of the line and end operators along the moving ray. -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

attribute [local instance] SplitSymplecticEnd.endCompactIndexLinearOrder

/-- The normalized positive-rank end scalar of Lemma 4.8 is regular and
nonzero throughout the nonnegative ray of Proposition 4.10. -/
theorem symplecticEnd_regular_on_trivialLine_ray
    (hEndIntegral : ClassicalFPP.SplitSymplecticEnd.HolomorphicIntertwinerStatement)
    (m : ℕ) (hm : 0 < m)
    {ℓ h x : ℝ} (hgap : ℓ + 1 < h) (hx : h ≤ x) (hbound : (m : ℝ) ≤ ℓ) :
    ∃ a : ℂ → ℂ, ∀ v : ℝ, 0 ≤ v →
      ∃ b : ℂ → ℂ, AnalyticAt ℂ b ((x + v : ℝ) : ℂ) ∧
        b ((x + v : ℝ) : ℂ) ≠ 0 ∧ a =ᶠ[𝓝[≠] ((x + v : ℝ) : ℂ)] b := by
  obtain ⟨D, d, c, hLie, σ, T, j, F, _, _, _, _, _, htransition⟩ :=
    SplitSymplecticEnd.symplectic_end_original_knappStein_transition (hEndIntegral := hEndIntegral) m hm
  letI := D.addCommGroup
  letI := D.module
  letI := c
  letI := hLie
  refine ⟨fun z ↦ -F.scalar z, fun v hv ↦ ?_⟩
  have hpos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hstrict : (m : ℝ) + 1 < x + v := by linarith
  apply transition_germ_regular_nonzero hpos hstrict
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
    htransition ((x + v : ℝ) : ℂ)

/-- In rank zero the inducing line has even parity. The scalar on the
weight-two target has neither a pole nor a zero on the moving ray. -/
theorem rankZeroEnd_weightTwo_regular_on_trivialLine_ray
    {ℓ h x v : ℝ} (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hx : h ≤ x) (hv : 0 ≤ v) :
    AnalyticAt ℂ (fun z : ℂ ↦ (1 - z) / (1 + z)) ((x + v : ℝ) : ℂ) ∧
      (1 - ((x + v : ℝ) : ℂ)) / (1 + ((x + v : ℝ) : ℂ)) ≠ 0 := by
  have hu : 1 < x + v := by linarith
  have hn : (1 : ℂ) - ((x + v : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - (x + v) ≠ 0 by linarith)
  have hd : (1 : ℂ) + ((x + v : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + (x + v) ≠ 0 by linarith)
  exact ⟨(analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) hd,
    div_ne_zero hn hd⟩
/-- The circle moments in the allowed line degrees are nonzero at both
parameters of a moving and a retained line. -/
theorem lineExchange_fourierMoments_ne_zero_on_trivialLine_ray
    {ℓ h x y v : ℝ} (hgap : ℓ + 1 < h) (hx : h ≤ x) (hy : |y| ≤ ℓ) (hv : 0 ≤ v)
    (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 2) :
    realSineKernelFourierMoment (x + v - y) (j : ℝ) ≠ 0 ∧
      realSineKernelFourierMoment (x + v + y) (j : ℝ) ≠ 0 := by
  obtain ⟨hy₀, hy₁⟩ := abs_le.mp hy
  exact ⟨bounded_degree_two_fourier_moment_ne_zero (by linarith) j hj,
    bounded_degree_two_fourier_moment_ne_zero (by linarith) j hj⟩

/-- The circle moments in the allowed degrees are nonzero at the sum of
two moving line parameters. -/
theorem movingLineSum_fourierMoments_ne_zero
    {ℓ h x y v : ℝ} (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hx : h ≤ x) (hy : h ≤ y) (hv : 0 ≤ v)
    (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 2) :
    realSineKernelFourierMoment ((x + v) + (y + v)) (j : ℝ) ≠ 0 :=
  bounded_degree_two_fourier_moment_ne_zero (moving_line_sum_gt_one hℓ hgap hx hy hv) j hj

end ClassicalFPP.SectionFour
