import ClassicalFPP.SectionFourSignPeriodicIntegrals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily

/-! Exact even and odd formulas for the actual compact integral, from
the original periodic differential and endpoint covariance. -/

noncomputable section
open Module Real MeasureTheory Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

/-- The actual integral is linear in the compact source vector. -/
def normalizedCompactIntegralLinear
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r)
    (μ₀ : Representation ℂ K W) (κ : ℝ) {s : ℝ} (hs : 0 < s) (φ : V →ₗ[ℂ] W) : V →ₗ[ℂ] W := by
  letI := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hcoord := (isSmoothFiniteRepresentation_iff_contMDiff hV τ e).mp hτ
  let w (t : ℝ) : ℂ := (Real.sin t ^ (s-1) : ℝ)
  have hi (v : V) : IntervalIntegrable (fun t ↦ w t • φ (τ (r t) v)) volume 0 π := by
    have hc := (φ.comp e.symm.toLinearMap).toContinuousLinearMap.continuous.comp
      ((hcoord v).continuous.comp hr.continuous)
    have hc' : Continuous (fun t ↦ φ (τ (r t) v)) := by
      change Continuous (fun t ↦ φ (e.symm (e (τ (r t) v)))) at hc
      simpa only [LinearEquiv.symm_apply_apply] using hc
    exact (intervalIntegrable_realSineKernel hs).smul_continuousOn hc'.continuousOn
  let J : V →ₗ[ℂ] W :=
    { toFun v := ∫ t in (0 : ℝ)..π, w t • φ (τ (r t) v)
      map_add' v u := by
        simp only [map_add, smul_add]
        exact intervalIntegral.integral_add (hi v) (hi u)
      map_smul' c v := by
        simp only [map_smul]
        simp_rw [smul_comm (w _) c]
        exact intervalIntegral.integral_smul c _ }
  exact ((centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(π/2)))).comp J

theorem normalizedCompactIntegralLinear_apply
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r)
    (μ₀ : Representation ℂ K W) (κ : ℝ) {s : ℝ} (hs : 0 < s)
    (φ : V →ₗ[ℂ] W) (v : V) :
    normalizedCompactIntegralLinear hV τ hτ r hr μ₀ κ hs φ v =
      rankOneMultiplicityIntegral r τ μ₀ κ s φ v := rfl

/-- An identity on the five actual circle weights determines a linear map
on every periodic finite representation with the stated differential bound. -/
theorem periodic_level_two_linearMap_eq
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ a b, r (a+b) = r a * r b) (hperiod : r (2*π) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (L N : V →ₗ[ℂ] W)
    (hw : ∀ (k : ℤ), -2 ≤ k ∧ k ≤ 2 → ∀ v : V,
      (∀ t, τ (r t) v = Complex.exp (((((k : ℝ)*t : ℝ)) : ℂ)*Complex.I) • v) → L v = N v) : L = N := by
  let A := imaginaryFiniteRepresentationDifferential hV τ hτ (rootCompactGenerator r h0)
  let D := finiteRepresentationDifferential hV τ hτ (rootCompactGenerator r h0)
  have hspan : ⨆ z : ℂ, A.eigenspace z = ⊤ := by
    rw [← top_le_iff, ← iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period
      hV τ hτ r hr h0 hadd (2*π) (by positivity) hperiod]
    refine iSup_le fun b ↦ le_trans ?_ (le_iSup A.eigenspace (Complex.I*b))
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    change Complex.I • D v = (Complex.I*b) • v
    rw [Module.End.mem_eigenspace_iff.mp hv, smul_smul]
  have hk : (⨆ z : ℂ, A.eigenspace z) ≤ LinearMap.ker (L-N) := by
    refine iSup_le fun z v hv ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    by_cases hv₀ : v = 0
    · simp [hv₀]
    have hz : A.HasEigenvalue z := Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv₀⟩
    obtain ⟨n, hn⟩ := two_pi_period_imaginary_eigenvalue hV τ hτ r hr h0 hadd hperiod z hz
    have hb := hlevel z hz
    rw [hn, Complex.norm_intCast] at hb
    have hb' : |n| ≤ 2 := by exact_mod_cast hb
    have hAv : A v = (n : ℂ) • v := hn ▸ Module.End.mem_eigenspace_iff.mp hv
    have hDv : D v = (-(n : ℂ)*Complex.I) • v := by
      have hi : Complex.I • D v = (n : ℂ) • v := hAv
      calc
        D v = (-Complex.I) • (Complex.I • D v) := by simp [smul_smul]
        _ = _ := by rw [hi, smul_smul]; congr 1; ring
    apply hw (-n) (by obtain ⟨hl, hu⟩ := abs_le.mp hb'; omega) v
    intro t
    have ht := oneParameter_apply_of_eigenvector hV τ hτ r hr h0 hadd v _ hDv t
    convert ht using 2 <;> push_cast <;> ring
  apply LinearMap.ext
  intro v
  have hv : v ∈ LinearMap.ker (L-N) := hk (by simp [hspan])
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hv

private theorem integral_weight_value (r : ℝ → K) (τ : Representation ℂ K V)
    (μ₀ : Representation ℂ K W) (φ : V →ₗ[ℂ] W) (κ s k : ℝ) (v : V)
    (hv : ∀ t, τ (r t) v = Complex.exp (((k*t : ℝ) : ℂ)*Complex.I) • v) :
    rankOneMultiplicityIntegral r τ μ₀ κ s φ v =
      ((centeredSineKernelMoment s κ)⁻¹ * realSineKernelFourierMoment s k) • μ₀ (r (-(π/2))) (φ v) := by
  unfold rankOneMultiplicityIntegral
  simp_rw [hv, map_smul, smul_smul]
  rw [intervalIntegral.integral_smul_const, map_smul, smul_smul]
  rfl

private theorem quarter_weight_value (r : ℝ → K) (τ : Representation ℂ K V)
    (k : ℤ) (v : V)
    (hv : ∀ t, τ (r t) v = Complex.exp (((((k : ℝ)*t : ℝ)) : ℂ)*Complex.I) • v) :
    τ (r (π/2)) v = Complex.I ^ k • v := by
  have he := hv (π/2)
  rw [show (((((k : ℝ)*(π/2) : ℝ)) : ℂ)*Complex.I) =
    (k : ℂ)*((π : ℂ)/2*Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I] at he
  exact he

private theorem endpoint_weight_value (r : ℝ → K) (τ : Representation ℂ K V)
    (k : ℤ) (v : V)
    (hv : ∀ t, τ (r t) v = Complex.exp (((((k : ℝ)*t : ℝ)) : ℂ)*Complex.I) • v) :
    τ (r π) v = (-1 : ℂ) ^ k • v := by
  have he := hv π
  rw [show (((((k : ℝ)*π : ℝ)) : ℂ)*Complex.I) =
    (k : ℂ)*((π : ℂ)*Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I] at he
  exact he

private theorem zero_of_negative_fixed (w : W) (h : -w = w) : w = 0 := by
  have hz : ((-1 : ℂ)-1) • w = 0 := by
    rw [sub_smul, neg_one_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem normalized_even_moments {s : ℝ} (hs : 0 < s) :
    (centeredSineKernelMoment s 0)⁻¹ * realSineKernelFourierMoment s 0 = 1 ∧
    (centeredSineKernelMoment s 0)⁻¹ * realSineKernelFourierMoment s 2 = (1-(s : ℂ))/(1+(s : ℂ)) ∧
    (centeredSineKernelMoment s 0)⁻¹ * realSineKernelFourierMoment s (-2) = (1-(s : ℂ))/(1+(s : ℂ)) := by
  have h0 := realSineKernelFourierMoment_ne_zero hs (k := 0) (by norm_num)
  have hc : centeredSineKernelMoment s 0 = realSineKernelFourierMoment s 0 := by
    simp [centeredSineKernelMoment_eq]
  have hp := realSineKernelFourierMoment_outward hs (k := 0) (by norm_num) 1
  have hm := realSineKernelFourierMoment_negative_outward hs (k := 0) (by norm_num) 1
  norm_num only [Nat.cast_one, mul_one, zero_add, add_zero, neg_zero, Complex.ofReal_one] at hp hm
  rw [(rankOneScalarProduct_initial_values (s : ℂ)).2.2.1] at hp hm
  refine ⟨by rw [hc, inv_mul_cancel₀ h0], ?_, ?_⟩
  · rw [hc, hp]
    calc
      _ = ((1-(s : ℂ))/(1+(s : ℂ))) * ((realSineKernelFourierMoment s 0)⁻¹ * realSineKernelFourierMoment s 0) := by ring
      _ = _ := by rw [inv_mul_cancel₀ h0, mul_one]
  · rw [hc, hm]
    calc
      _ = ((1-(s : ℂ))/(1+(s : ℂ))) * ((realSineKernelFourierMoment s 0)⁻¹ * realSineKernelFourierMoment s 0) := by ring
      _ = _ := by rw [inv_mul_cancel₀ h0, mul_one]

private theorem normalized_odd_moments {s : ℝ} (hs : 0 < s) :
    (centeredSineKernelMoment s 1)⁻¹ * realSineKernelFourierMoment s 1 = Complex.I ∧
    (centeredSineKernelMoment s 1)⁻¹ * realSineKernelFourierMoment s (-1) = -Complex.I := by
  obtain ⟨h1, hm⟩ := firstOdd_rankOne_fourier_moments hs
  have hc : centeredSineKernelMoment s 1 = (-Complex.I) * realSineKernelFourierMoment s 1 := by
    simp only [centeredSineKernelMoment_eq, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, ← neg_div, Complex.exp_neg_pi_div_two_mul_I]
  have hn : (centeredSineKernelMoment s 1)⁻¹ * realSineKernelFourierMoment s 1 = Complex.I := by
    rw [hc, mul_comm, ← div_eq_mul_inv]
    apply (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h1)).mpr
    simp [← mul_assoc]
  exact ⟨hn, by rw [hm, mul_neg, hn]⟩

/-- The exact rational even formula follows from the original integral,
the actual level-two differential bound, and endpoint equivariance. -/
theorem evenCompactIntegral_scaled_formula
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ a b, r (a+b) = r a * r b) (hperiod : r (2*π) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (μ₀ : Representation ℂ K W) (hμ₀ : ∀ t w, μ₀ (r t) w = w)
    (φ : V →ₗ[ℂ] W) (hφ : ∀ v, φ (τ (r π) v) = φ v)
    {s : ℝ} (hs : 0 < s) (v : V) :
    (1+(s : ℂ)) • rankOneMultiplicityIntegral r τ μ₀ 0 s φ v =
      φ v + (s : ℂ) • φ (τ (r (π/2)) v) := by
  let J := normalizedCompactIntegralLinear hV τ hτ r hr μ₀ 0 hs φ
  have hden : 1+(s : ℂ) ≠ 0 := by exact_mod_cast (show 1+s ≠ 0 by linarith)
  have ha : (1+(s : ℂ))*((1-(s : ℂ))/(1+(s : ℂ))) = 1-(s : ℂ) := by field_simp
  have hn := normalized_even_moments hs
  have he : (1+(s : ℂ)) • J = φ + (s : ℂ) • φ.comp (τ (r (π/2))) := by
    apply periodic_level_two_linearMap_eq hV τ hτ r hr h0 hadd hperiod hlevel
    intro k hk w hw
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      J, normalizedCompactIntegralLinear_apply]
    have hq := congrArg φ (quarter_weight_value r τ k w hw)
    have hp := congrArg φ (endpoint_weight_value r τ k w hw)
    rw [map_smul] at hq hp
    rw [hφ] at hp
    rw [hq, integral_weight_value r τ μ₀ φ 0 s (k : ℝ) w hw, hμ₀]
    obtain ⟨hl, hu⟩ := hk
    interval_cases k
    · norm_num only [Int.cast_neg, Int.cast_ofNat]
      rw [hn.2.2, smul_smul, ha]
      norm_num [zpow_neg, Complex.inv_I, Complex.I_sq, sub_smul, smul_neg, sub_eq_add_neg, add_smul]
    · have hz : φ w = 0 := zero_of_negative_fixed _ (by simpa [zpow_neg] using hp.symm)
      simp [hz]
    · norm_num only [Int.cast_zero]
      rw [hn.1, one_smul]
      simp [add_smul]
    · have hz : φ w = 0 := zero_of_negative_fixed _ (by simpa using hp.symm)
      simp [hz]
    · norm_num only [Int.cast_ofNat]
      rw [hn.2.1, smul_smul, ha]
      norm_num [Complex.I_sq, sub_smul, smul_neg, sub_eq_add_neg, add_smul]
  simpa only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    J, normalizedCompactIntegralLinear_apply] using LinearMap.congr_fun he v

/-- The odd coefficient action is the fixed quarter-rotation conjugation.
The formula does not assert scalar action on a reducible inducing carrier. -/
theorem oddCompactIntegral_formula
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ a b, r (a+b) = r a * r b) (hperiod : r (2*π) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (μ₀ : Representation ℂ K W)
    (φ : V →ₗ[ℂ] W) (hφ : ∀ v, φ (τ (r π) v) = -φ v)
    {s : ℝ} (hs : 0 < s) (v : V) :
    rankOneMultiplicityIntegral r τ μ₀ 1 s φ v =
      μ₀ (r (-(π/2))) (φ (τ (r (π/2)) v)) := by
  let J := normalizedCompactIntegralLinear hV τ hτ r hr μ₀ 1 hs φ
  have hn := normalized_odd_moments hs
  have he : J = (μ₀ (r (-(π/2)))).comp (φ.comp (τ (r (π/2)))) := by
    apply periodic_level_two_linearMap_eq hV τ hτ r hr h0 hadd hperiod hlevel
    intro k hk w hw
    simp only [LinearMap.comp_apply, J, normalizedCompactIntegralLinear_apply]
    have hq := congrArg φ (quarter_weight_value r τ k w hw)
    have hp := congrArg φ (endpoint_weight_value r τ k w hw)
    rw [map_smul] at hq hp
    rw [hφ] at hp
    rw [hq, map_smul, integral_weight_value r τ μ₀ φ 1 s (k : ℝ) w hw]
    obtain ⟨hl, hu⟩ := hk
    interval_cases k
    · have hz : φ w = 0 := zero_of_negative_fixed _ (by simpa [zpow_neg] using hp)
      simp [hz]
    · norm_num only [Int.cast_neg, Int.cast_ofNat]
      rw [hn.2]
      norm_num [zpow_neg, Complex.inv_I]
    · have hz : φ w = 0 := zero_of_negative_fixed _ (by simpa using hp)
      simp [hz]
    · norm_num only [Int.cast_ofNat]
      rw [hn.1]
      simp
    · have hz : φ w = 0 := zero_of_negative_fixed _ (by simpa using hp)
      simp [hz]
  simpa only [LinearMap.comp_apply, J, normalizedCompactIntegralLinear_apply]
    using LinearMap.congr_fun he v

end ClassicalFPP.SectionFour
