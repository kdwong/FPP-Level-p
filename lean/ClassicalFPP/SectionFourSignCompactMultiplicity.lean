import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSignCompactOperator

/-! Frobenius evaluation and injectivity on the detecting multiplicities
of the actual smooth compact-finite induced representation. -/

noncomputable section
open Module Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
  (C : Subgroup K) (μ₀ : Representation ℂ K W)

local notation "P" => smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K)
  C.subtype (μ₀.comp C.subtype)

/-- Evaluation at the identity of the actual induced compact map. -/
def signCompactCoefficient (μ : Representation ℂ K V)
    (F : μ.IntertwiningMap (P).toRepresentation) : V →ₗ[ℂ] W where
  toFun v := (F v).val.val 1
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

private theorem signCompactCoefficient_orbit (μ : Representation ℂ K V)
    (F : μ.IntertwiningMap (P).toRepresentation) (u : K) (v : V) :
    (F v).val.val u = signCompactCoefficient I C μ₀ μ F (μ u v) := by
  have h := F.isIntertwining μ (P).toRepresentation u v
  have he := congrArg (fun f : (P).toSubmodule ↦ f.val.val 1) h
  change (F (μ u v)).val.val 1 = (F v).val.val (1 * u) at he
  change (F v).val.val u = (F (μ u v)).val.val 1
  simpa only [one_mul] using he.symm

/-- Frobenius evaluation of the actual compact operator is its normalized
integral on coefficient maps, with the original quarter-rotation phase. -/
theorem signCompactIntegral_coefficient_identity (μ : Representation ℂ K V)
    (r : ℝ → K) (κ s : ℝ)
    (T : (P).toRepresentation.IntertwiningMap (P).toRepresentation)
    (hT : ∀ (f : (P).toSubmodule) (u : K), (T f).val.val u =
      (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
        (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
          f.val.val (r t * u)))
    (F : μ.IntertwiningMap (P).toRepresentation) (v : V) :
    signCompactCoefficient I C μ₀ μ (T.comp F) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s (signCompactCoefficient I C μ₀ μ F) v := by
  change (T (F v)).val.val 1 = _
  rw [hT]
  simp only [mul_one]
  simp_rw [signCompactCoefficient_orbit I C μ₀ μ F]
  rfl

/-- Injectivity of the compact integral on coefficient maps gives
injectivity of the actual operator on the full detecting multiplicity space. -/
theorem signCompactIntegral_multiplicity_injective (μ : Representation ℂ K V)
    (r : ℝ → K) (κ s : ℝ)
    (T : (P).toRepresentation.IntertwiningMap (P).toRepresentation)
    (hT : ∀ (f : (P).toSubmodule) (u : K), (T f).val.val u =
      (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
        (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
          f.val.val (r t * u)))
    (hinj : Function.Injective (fun φ : V →ₗ[ℂ] W ↦ fun v : V ↦
      rankOneMultiplicityIntegral r μ μ₀ κ s φ v)) :
    Function.Injective (fun F : μ.IntertwiningMap (P).toRepresentation ↦ T.comp F) := by
  intro F G he
  change T.comp F = T.comp G at he
  have hc : signCompactCoefficient I C μ₀ μ F = signCompactCoefficient I C μ₀ μ G := by
    apply hinj
    funext v
    change rankOneMultiplicityIntegral r μ μ₀ κ s (signCompactCoefficient I C μ₀ μ F) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s (signCompactCoefficient I C μ₀ μ G) v
    rw [← signCompactIntegral_coefficient_identity I C μ₀ μ r κ s T hT F v,
      ← signCompactIntegral_coefficient_identity I C μ₀ μ r κ s T hT G v, he]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  funext u
  change (F v).val.val u = (G v).val.val u
  rw [signCompactCoefficient_orbit I C μ₀ μ F, signCompactCoefficient_orbit I C μ₀ μ G]
  exact LinearMap.congr_fun hc (μ u v)

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The signed rotation identities construct an actual normalized compact
operator whose action on every level-two detecting multiplicity is injective.
The operator and its coefficient identity are conclusions. -/
theorem exists_signCompact_integral_with_injective_multiplicities
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ u t, r (u + t) = r u * r t) (hπ : r Real.pi ∈ C)
    (hconj : ∀ m : C,
      (∀ t : ℝ, r t * (m : K) = (m : K) * r t) ∨
      (∀ t : ℝ, r t * (m : K) = (m : K) * r (-t)))
    (hperiod : r (2 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (κ : ℝ) {s : ℝ} (hs : 1 < s) (hκ : centeredSineKernelMoment s κ ≠ 0)
    (hweights : ∀ v : W, ∃ p m : W, v = p + m ∧
      (∀ t : ℝ, μ₀ (r t) p = Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • p) ∧
      ∀ t : ℝ, μ₀ (r t) m = Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • m) :
    ∃ T : (P).toRepresentation.IntertwiningMap (P).toRepresentation,
      (∀ (f : (P).toSubmodule) (u : K), (T f).val.val u =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val (r t * u))) ∧
      (∀ (f : (P).toSubmodule) (v : W),
        (∀ u : K, f.val.val u = μ₀ u v) → T f = f) ∧
      Function.Injective (fun F : μ.IntertwiningMap (P).toRepresentation ↦ T.comp F) := by
  obtain ⟨T, hT, hnorm⟩ := exists_signCompact_normalized_integral I C r hr.continuous
    h0 hadd hπ hconj μ₀ (by linarith : 0 < s) hκ hweights
  refine ⟨T, hT, hnorm, signCompactIntegral_multiplicity_injective I C μ₀ μ r κ s T hT ?_⟩
  exact periodic_level_two_rankOne_integral_injective hV μ hμ r hr h0 hadd hperiod
    hlevel μ₀ κ hs hκ

end ClassicalFPP.SectionFour
