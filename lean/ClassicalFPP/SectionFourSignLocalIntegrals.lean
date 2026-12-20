import ClassicalFPP.SplitSymplecticRankOne
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneMultiplicityScalars

/-! Injectivity of the actual normalized compact integrals on the two-line
types in Proposition 4.5. The rotation-weight hypotheses refer to the
original compact representation; no scalar-action identity is assumed. -/

noncomputable section
open Module Langlands.RealCoveringGroups Real MeasureTheory

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

private theorem representation_group_element_injective
    (μ₀ : Representation ℂ K W) (g : K) : Function.Injective (μ₀ g) := by
  intro x y h
  have he := congrArg (μ₀ g⁻¹) h
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply] using he

private theorem rankOne_integral_on_weight
    (r : ℝ → K) (μ : Representation ℂ K V) (φ : V →ₗ[ℂ] W)
    (s k : ℝ) (v : V)
    (hv : ∀ t : ℝ, μ (r t) v = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • v) :
    (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • φ (μ (r t) v)) =
      realSineKernelFourierMoment s k • φ v := by
  simp_rw [hv, map_smul, smul_smul]
  rw [intervalIntegral.integral_smul_const]
  rfl

/-- Equality of actual normalized compact integrals determines the value
of the coefficient map on every weight with nonzero Fourier moment. -/
theorem rankOne_integral_determines_weight
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (κ s k : ℝ) (φ ψ : V →ₗ[ℂ] W) (v : V)
    (hv : ∀ t : ℝ, μ (r t) v = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • v)
    (hκ : centeredSineKernelMoment s κ ≠ 0)
    (hk : realSineKernelFourierMoment s k ≠ 0)
    (he : rankOneMultiplicityIntegral r μ μ₀ κ s φ v =
      rankOneMultiplicityIntegral r μ μ₀ κ s ψ v) : φ v = ψ v := by
  unfold rankOneMultiplicityIntegral at he
  rw [rankOne_integral_on_weight r μ φ s k v hv,
    rankOne_integral_on_weight r μ ψ s k v hv, map_smul, map_smul,
    smul_smul, smul_smul] at he
  have hc : (centeredSineKernelMoment s κ)⁻¹ * realSineKernelFourierMoment s k ≠ 0 :=
    mul_ne_zero (inv_ne_zero hκ) hk
  have he' := congrArg (fun w : W ↦
    ((centeredSineKernelMoment s κ)⁻¹ * realSineKernelFourierMoment s k)⁻¹ • w) he
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at he'
  exact representation_group_element_injective μ₀ _ he'

theorem even_low_degree_fourier_moments_ne_zero {s : ℝ} (hs : 1 < s) :
    realSineKernelFourierMoment s 0 ≠ 0 ∧
      realSineKernelFourierMoment s 2 ≠ 0 ∧ realSineKernelFourierMoment s (-2) ≠ 0 := by
  have hs₀ : 0 < s := by linarith
  have hzero := realSineKernelFourierMoment_ne_zero hs₀ (k := 0) (by norm_num)
  have hc := (even_degreeTwo_rankOne_regular_ne_zero (le_of_lt hs₀) (ne_of_gt hs)).2
  have hp := realSineKernelFourierMoment_outward hs₀ (k := 0) (by norm_num) 1
  have hm := realSineKernelFourierMoment_negative_outward hs₀ (k := 0) (by norm_num) 1
  norm_num only [Nat.cast_one, mul_one, zero_add] at hp hm
  exact ⟨hzero, hp ▸ mul_ne_zero hc hzero, hm ▸ mul_ne_zero hc hzero⟩

/-- The equal-parity compact factor is injective on the sum of the
actual circle-weight spaces of weights zero, two and minus two. -/
theorem even_low_degree_rankOne_integral_injective
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (hμ : ∀ v : V, ∃ z p m : V, v = z + p + m ∧
      (∀ t : ℝ, μ (r t) z = z) ∧
      (∀ t : ℝ, μ (r t) p = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) • p) ∧
      (∀ t : ℝ, μ (r t) m = Complex.exp ((((-2) * t : ℝ) : ℂ) * Complex.I) • m))
    {s : ℝ} (hs : 1 < s) :
    Function.Injective (fun φ : V →ₗ[ℂ] W ↦
      fun v : V ↦ rankOneMultiplicityIntegral r μ μ₀ 0 s φ v) := by
  intro φ ψ h
  have hs₀ : 0 < s := by linarith
  have hκ := centeredSineKernelMoment_ne_zero hs₀ (k := 0) (by norm_num)
  obtain ⟨hzero, hp, hm⟩ := even_low_degree_fourier_moments_ne_zero hs
  apply LinearMap.ext
  intro v
  obtain ⟨z, p, m, rfl, hz, hpw, hmw⟩ := hμ v
  have he (w : V) (k : ℝ)
      (hw : ∀ t : ℝ, μ (r t) w = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • w)
      (hk : realSineKernelFourierMoment s k ≠ 0) : φ w = ψ w :=
    rankOne_integral_determines_weight r μ μ₀ 0 s k φ ψ w hw hκ hk (congrFun h w)
  have hez := he z 0 (by simpa only [zero_mul, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul] using hz) hzero
  have hep := he p 2 hpw hp
  have hem := he m (-2) hmw hm
  simp only [map_add, hez, hep, hem]

/-- The opposite-parity compact factor is injective on the actual pair
of circle-weight spaces of weights one and minus one. -/
theorem odd_low_degree_rankOne_integral_injective
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (hμ : ∀ v : V, ∃ p m : V, v = p + m ∧
      (∀ t : ℝ, μ (r t) p = Complex.exp (((t : ℝ) : ℂ) * Complex.I) • p) ∧
      (∀ t : ℝ, μ (r t) m = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) • m))
    {s : ℝ} (hs : 0 < s) :
    Function.Injective (fun φ : V →ₗ[ℂ] W ↦
      fun v : V ↦ rankOneMultiplicityIntegral r μ μ₀ 1 s φ v) := by
  intro φ ψ h
  obtain ⟨hp, hm⟩ := firstOdd_rankOne_fourier_moments hs
  have hκ : centeredSineKernelMoment s 1 ≠ 0 := by
    rw [centeredSineKernelMoment_eq]
    exact mul_ne_zero (Complex.exp_ne_zero _) hp
  have hm₀ : realSineKernelFourierMoment s (-1) ≠ 0 := by rw [hm]; exact neg_ne_zero.mpr hp
  apply LinearMap.ext
  intro v
  obtain ⟨p, m, rfl, hpw, hmw⟩ := hμ v
  have hep := rankOne_integral_determines_weight r μ μ₀ 1 s 1 φ ψ p
    (by simpa only [one_mul] using hpw) hκ hp (congrFun h p)
  have hem := rankOne_integral_determines_weight r μ μ₀ 1 s (-1) φ ψ m
    (by simpa only [neg_one_mul] using hmw) hκ hm₀ (congrFun h m)
  simp only [map_add, hep, hem]

/-- Every integral rotation weight of absolute value at most two has a
nonzero sine-kernel moment when the parameter exceeds one. -/
theorem bounded_degree_two_fourier_moment_ne_zero {s : ℝ} (hs : 1 < s)
    (k : ℤ) (hk : -2 ≤ k ∧ k ≤ 2) :
    realSineKernelFourierMoment s (k : ℝ) ≠ 0 := by
  obtain ⟨hzero, hp₂, hm₂⟩ := even_low_degree_fourier_moments_ne_zero hs
  obtain ⟨hp₁, hm₁⟩ := firstOdd_rankOne_fourier_moments (by linarith : 0 < s)
  have hm₁' : realSineKernelFourierMoment s (-1) ≠ 0 := by
    rw [hm₁]
    exact neg_ne_zero.mpr hp₁
  obtain ⟨hkl, hku⟩ := hk
  interval_cases k <;> norm_num only [Int.cast_neg, Int.cast_ofNat,
    Int.cast_zero] <;> assumption

/-- Injectivity of the actual normalized integral follows from a rotation
eigenbasis with nonzero Fourier moments. -/
theorem rankOne_integral_injective_of_eigenbasis
    {A : Type*} (b : Basis A ℂ V) (m : A → ℝ)
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (κ s : ℝ)
    (hb : ∀ t i, μ (r t) (b i) =
      Complex.exp ((((m i * t : ℝ) : ℂ)) * Complex.I) • b i)
    (hκ : centeredSineKernelMoment s κ ≠ 0)
    (hm : ∀ i, realSineKernelFourierMoment s (m i) ≠ 0) :
    Function.Injective (fun φ : V →ₗ[ℂ] W ↦
      fun v : V ↦ rankOneMultiplicityIntegral r μ μ₀ κ s φ v) := by
  intro φ ψ h
  apply b.ext
  intro i
  exact rankOne_integral_determines_weight r μ μ₀ κ s (m i) φ ψ (b i)
    (fun t ↦ hb t i) hκ (hm i) (congrFun h (b i))

/-- The normalized compact integral is injective on a representation
whose integral rotation weights all lie between minus two and two. -/
theorem bounded_degree_two_rankOne_integral_injective
    {A : Type*} (b : Basis A ℂ V) (m : A → ℤ)
    (r : ℝ → K) (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (κ : ℝ) {s : ℝ} (hs : 1 < s)
    (hb : ∀ t i, μ (r t) (b i) =
      Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i)
    (hm : ∀ i, -2 ≤ m i ∧ m i ≤ 2)
    (hκ : centeredSineKernelMoment s κ ≠ 0) :
    Function.Injective (fun φ : V →ₗ[ℂ] W ↦
      fun v : V ↦ rankOneMultiplicityIntegral r μ μ₀ κ s φ v) := by
  apply rankOne_integral_injective_of_eigenbasis b (fun i ↦ (m i : ℝ)) r μ μ₀ κ s
  · intro t i
    rw [hb]
    congr 2
    push_cast
    ring
  · exact hκ
  · exact fun i ↦ bounded_degree_two_fourier_moment_ne_zero hs (m i) (hm i)

/-- The actual compact integral commutes with precomposition by a
rotation-equivariant linear map. -/
theorem rankOne_integral_precomp
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (r : ℝ → K) (μ : Representation ℂ K V) (ν : Representation ℂ K U)
    (μ₀ : Representation ℂ K W) (κ s : ℝ)
    (q : V →ₗ[ℂ] U)
    (hq : ∀ t v, q (μ (r t) v) = ν (r t) (q v))
    (φ : U →ₗ[ℂ] W) (v : V) :
    rankOneMultiplicityIntegral r μ μ₀ κ s (φ.comp q) v =
      rankOneMultiplicityIntegral r ν μ₀ κ s φ (q v) := by
  unfold rankOneMultiplicityIntegral
  simp only [LinearMap.comp_apply, hq]

/-- Injectivity of the normalized compact integral descends to every
rotation-equivariant quotient of the source representation. -/
theorem rankOne_integral_injective_of_quotient
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (r : ℝ → K) (μ : Representation ℂ K V) (ν : Representation ℂ K U)
    (μ₀ : Representation ℂ K W) (κ s : ℝ)
    (q : V →ₗ[ℂ] U) (hsurj : Function.Surjective q)
    (hq : ∀ t v, q (μ (r t) v) = ν (r t) (q v))
    (hμ : Function.Injective (fun φ : V →ₗ[ℂ] W ↦
      fun v : V ↦ rankOneMultiplicityIntegral r μ μ₀ κ s φ v)) :
    Function.Injective (fun φ : U →ₗ[ℂ] W ↦
      fun u : U ↦ rankOneMultiplicityIntegral r ν μ₀ κ s φ u) := by
  intro φ ψ h
  have he : φ.comp q = ψ.comp q := hμ (funext fun v ↦ by
    change rankOneMultiplicityIntegral r μ μ₀ κ s (φ.comp q) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s (ψ.comp q) v
    rw [rankOne_integral_precomp r μ ν μ₀ κ s q hq φ v,
      rankOne_integral_precomp r μ ν μ₀ κ s q hq ψ v]
    exact congrFun h (q v))
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := hsurj u
  exact LinearMap.congr_fun he v

end ClassicalFPP.SectionFour

