import ClassicalFPP.SectionFourPlaneFourier

/-! Recovery of finite projective-line coefficients from their Fourier series. -/

noncomputable section

open MeasureTheory AddCircle
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "T" => AddCircle (1 : ℝ)
local notation "V" => planeBasedEvenFunctions

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem toCircle_half : toCircle ((1 / 2 : ℝ) : T) = -1 := by
  apply Circle.ext
  rw [toCircle_apply_mk, Circle.coe_exp, show (2 * Real.pi / 1 * (1 / 2)) = Real.pi by ring,
    Complex.exp_pi_mul_I]
  rfl

/-- Evenness forces each Fourier coefficient of odd index to vanish. -/
theorem planeProjectiveFourierCoeff_eq_zero_of_odd (f : V) (n : ℤ)
    (hn : Odd n) : planeProjectiveFourierCoeff n f = 0 := by
  let b : T := (1 / 2 : ℝ)
  have h0 : n ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd (0 : ℤ)) hn
  have hr : planeProjectiveFunctionRepresentation (planeMatrixRotation (toCircle b)) f = f := by
    have hi : (toCircle b)⁻¹ = -1 := by rw [toCircle_half]; simp
    apply Subtype.ext
    ext u
    rw [planeProjectiveFunctionRepresentation_apply, ← map_inv, planeProjectiveCircleMap_rotation,
      planeProjectiveCircleMap_rotation, hi, mul_one]
    have hh (v : Circle) : (-1 : Circle) * v = -v := by apply Circle.ext; simp
    have hzero : f.val (-1) = 0 := (f.property.2 1).trans f.property.1
    rw [hh u, f.property.2 u, hzero, sub_zero]
  have hh : fourier (-n) b = -1 := by
    rw [fourier_apply, toCircle_zsmul, Circle.coe_zpow, toCircle_half]
    exact (hn.neg).neg_one_zpow
  have h := fourierCoeff_planeProjective_rotation f b n h0
  rw [hr, hh, neg_one_mul] at h
  exact (CharZero.eq_neg_self_iff.mp h)

/-- Finite Fourier reconstruction in the representatives vanishing
at the base point. The index set may also contain zero coefficients. -/
theorem planeProjective_eq_sum_of_fourier_support (f : V) (s : Finset ℤ)
    (hs : ∀ n ∉ s, planeProjectiveFourierCoeff n f = 0) :
    f = ∑ n ∈ s, planeProjectiveFourierCoeff n f • planeProjectiveMode (n / 2) := by
  classical
  let F := planeCirclePullback f.val
  let c : ℤ → ℂ := fun n ↦ planeProjectiveFourierCoeff n f
  have hfin : (Function.support (fourierCoeff F)).Finite :=
    s.finite_toSet.subset (fun n hn ↦ by
      by_contra h
      exact hn (hs n h))
  have hsumCoeffs : Summable (fourierCoeff F) := summable_of_hasFiniteSupport hfin
  have hsum (x : T) : (∑ n ∈ s, c n * fourier n x) = F x := by
    have h := has_pointwise_sum_fourier_series_of_summable hsumCoeffs x
    simp only [smul_eq_mul] at h
    have hz (n : ℤ) (hn : n ∉ s) : c n * fourier n x = 0 := by
      have hc : c n = 0 := hs n hn
      rw [hc, zero_mul]
    exact (tsum_eq_sum hz).symm.trans h.tsum_eq
  apply Subtype.ext
  ext u
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective u
  rw [AddCircle.homeomorphCircle_apply] at hx
  have h1 : F 0 = 0 := by simpa [F] using f.property.1
  have hcomp : (∑ n ∈ s, c n * fourier n x) - (∑ n ∈ s, c n * fourier n 0) = F x - F 0 :=
    congrArg₂ (· - ·) (hsum x) (hsum 0)
  rw [h1, sub_zero, ← Finset.sum_sub_distrib] at hcomp
  change f.val u = _
  rw [← hx, ← planeCirclePullback_apply, ← hcomp]
  change _ = (ContinuousMap.evalCLM ℂ (toCircle x))
    ((planeBasedEvenFunctions.subtype) (∑ n ∈ s, c n • planeProjectiveMode (n / 2)))
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hnz : c n = 0
  · simp [hnz]
  have hne : Even n := by
    by_contra hOdd
    exact hnz (planeProjectiveFourierCoeff_eq_zero_of_odd f n (Int.not_even_iff_odd.mp hOdd))
  have hn₂ : 2 * (n / 2) = n := by
    obtain ⟨k, hk⟩ := hne
    omega
  rw [fourier_eval_zero]
  simp only [mul_one, map_smul, ContinuousMap.evalCLM_apply,
    Submodule.subtype_apply, smul_eq_mul, planeProjectiveMode_apply, hn₂, fourier_apply,
    toCircle_zsmul, Circle.coe_zpow]
  ring

/-- Finitely supported Fourier coefficients recover the based even function
as a finite linear combination of the even Laurent modes. -/
theorem mem_span_planeProjectiveMode_of_finite_support (f : V)
    (hfin : (Function.support (fun n ↦ planeProjectiveFourierCoeff n f)).Finite) :
    f ∈ Submodule.span ℂ (Set.range planeProjectiveMode) := by
  classical
  have hs (n : ℤ) (hn : n ∉ hfin.toFinset) : planeProjectiveFourierCoeff n f = 0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hn
  rw [planeProjective_eq_sum_of_fourier_support f hfin.toFinset hs]
  exact Submodule.sum_mem _ (fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n / 2, rfl⟩))


/-- Each vector in a finite-dimensional rotation-invariant subspace is a
finite linear combination of the even Laurent modes. -/
theorem mem_span_planeProjectiveMode_of_rotation_finite
    (W : Subrepresentation (planeProjectiveFunctionRepresentation.comp planeMatrixRotation))
    [Module.Finite ℂ W.toSubmodule] (f : W.toSubmodule) :
    f.val ∈ Submodule.span ℂ (Set.range planeProjectiveMode) :=
  mem_span_planeProjectiveMode_of_finite_support f.val
    (finite_support_planeProjectiveFourierCoeff W f)


end ClassicalFPP.SectionFour.RealPlane

