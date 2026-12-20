import ClassicalFPP.SectionFourSignLocalIntegrals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-! Injectivity on the original finite compact representation from the
bound on its actual imaginary orbit differential. -/

noncomputable section
open Module Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

/-- A smooth finite compact representation of rotation period two pi
and level at most two has injective normalized compact integral above
parameter one. The level refers to its actual orbit differential. -/
theorem periodic_level_two_rankOne_integral_injective
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ u t, r (u + t) = r u * r t) (hperiod : r (2 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (μ₀ : Representation ℂ K W) (κ : ℝ) {s : ℝ} (hs : 1 < s)
    (hκ : centeredSineKernelMoment s κ ≠ 0) :
    Function.Injective (fun φ : V →ₗ[ℂ] W ↦ fun v : V ↦
      rankOneMultiplicityIntegral r μ μ₀ κ s φ v) := by
  let A := imaginaryFiniteRepresentationDifferential hV μ hμ (rootCompactGenerator r h0)
  let D := finiteRepresentationDifferential hV μ hμ (rootCompactGenerator r h0)
  have hspan : ⨆ z : ℂ, A.eigenspace z = ⊤ := by
    rw [← top_le_iff, ← iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period
      hV μ hμ r hr h0 hadd (2 * Real.pi) (by positivity) hperiod]
    refine iSup_le fun b ↦ le_trans ?_ (le_iSup A.eigenspace (Complex.I * b))
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    change Complex.I • D v = (Complex.I * b) • v
    rw [Module.End.mem_eigenspace_iff.mp hv, smul_smul]
  intro φ ψ he
  have hker : (⨆ z : ℂ, A.eigenspace z) ≤ LinearMap.ker (φ - ψ) := by
    refine iSup_le fun z v hv ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    by_cases hv₀ : v = 0
    · simp [hv₀]
    have hz : A.HasEigenvalue z := Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv₀⟩
    obtain ⟨n, hn⟩ := two_pi_period_imaginary_eigenvalue hV μ hμ r hr h0 hadd hperiod z hz
    have hb := hlevel z hz
    rw [hn, Complex.norm_intCast] at hb
    have hb' : |n| ≤ 2 := by exact_mod_cast hb
    have hAv : A v = (n : ℂ) • v := hn ▸ Module.End.mem_eigenspace_iff.mp hv
    have hDv : D v = (-(n : ℂ) * Complex.I) • v := by
      have hi : Complex.I • D v = (n : ℂ) • v := hAv
      calc
        D v = (-Complex.I) • (Complex.I • D v) := by simp [smul_smul]
        _ = _ := by rw [hi, smul_smul]; congr 1; ring
    have horbit (t : ℝ) : μ (r t) v =
        Complex.exp (((((-n : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) • v := by
      have ht := oneParameter_apply_of_eigenvector hV μ hμ r hr h0 hadd v _ hDv t
      convert ht using 2 <;> push_cast <;> ring
    exact rankOne_integral_determines_weight r μ μ₀ κ s (-n : ℤ) φ ψ v horbit hκ
      (bounded_degree_two_fourier_moment_ne_zero hs (-n) (by
        obtain ⟨hl, hu⟩ := abs_le.mp hb'
        omega)) (congrFun he v)
  apply LinearMap.ext
  intro v
  have hv : v ∈ LinearMap.ker (φ - ψ) := hker (by simp [hspan])
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hv

end ClassicalFPP.SectionFour
