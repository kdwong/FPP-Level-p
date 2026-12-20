import ClassicalFPP.SectionFourCoefficientReflection
import ClassicalFPP.SectionFourSineFamilyFormula
import Mathlib.Analysis.Meromorphic.NormalForm

/-! Regular normalized families on the full inducing coefficient space,
derived from the actual positive-parameter integrals. -/

noncomputable section
open Module Real Filter Langlands.RealCoveringGroups
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]

private theorem rotation_neg_eq_inv (r : ℝ → K) (h0 : r 0 = 1)
    (hadd : ∀ a b, r (a+b) = r a * r b) (t : ℝ) : r (-t) = (r t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hadd, neg_add_cancel, h0]

/-- The rational even family is the continuation of the actual normalized
integral on the entire coefficient space. -/
theorem evenCoefficientFamily_isNormalized
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ a b, r (a+b) = r a * r b) (hperiod : r (2*π) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (C : Subgroup K) (hπ : r π ∈ C)
    (hq : ∀ c ∈ C, r (π/2) * c * (r (π/2))⁻¹ ∈ C)
    (μ₀ : Representation ℂ K W) (hμ₀ : ∀ t w, μ₀ (r t) w = w) :
    IsNormalizedRankOneMultiplicityFamily C r τ μ₀ 0
      (evenCoefficientFamily C τ μ₀ (r (π/2)) hq) := by
  refine ⟨evenCoefficientFamily_meromorphic C τ μ₀ (r (π/2)) hq, ?_⟩
  intro s hs φ v
  have hφ (w : V) : φ (τ (r π) w) = φ w := by
    calc
      _ = μ₀ (r π) (φ w) :=
        φ.isIntertwining (τ.comp C.subtype) (μ₀.comp C.subtype) ⟨r π, hπ⟩ w
      _ = _ := hμ₀ π _
  have he := evenCompactIntegral_scaled_formula hV τ hτ r hr h0 hadd hperiod
    hlevel μ₀ hμ₀ φ.toLinearMap hφ hs v
  change (1+(s : ℂ)) • rankOneMultiplicityIntegral r τ μ₀ 0 s φ.toLinearMap v =
    φ v + (s : ℂ) • φ (τ (r (π/2)) v) at he
  have hden : 1+(s : ℂ) ≠ 0 := by exact_mod_cast (show 1+s ≠ 0 by linarith)
  rw [evenCoefficientFamily_apply, coefficientReflection_apply,
    ← rotation_neg_eq_inv r h0 hadd, hμ₀, ← he, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- In odd parity the actual normalized integral continues to the constant
quarter-rotation involution. No scalar-action hypothesis is imposed. -/
theorem oddCoefficientFamily_isNormalized
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ a b, r (a+b) = r a * r b) (hperiod : r (2*π) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (C : Subgroup K) (hπ : r π ∈ C)
    (hq : ∀ c ∈ C, r (π/2) * c * (r (π/2))⁻¹ ∈ C)
    (μ₀ : Representation ℂ K W) (hμ₀ : ∀ w, μ₀ (r π) w = -w) :
    IsNormalizedRankOneMultiplicityFamily C r τ μ₀ 1
      (fun _ ↦ coefficientReflection C τ μ₀ (r (π/2)) hq) := by
  refine ⟨fun _ _ ↦ MeromorphicOn.const _, ?_⟩
  intro s hs φ v
  have hφ (w : V) : φ (τ (r π) w) = -φ w := by
    calc
      _ = μ₀ (r π) (φ w) :=
        φ.isIntertwining (τ.comp C.subtype) (μ₀.comp C.subtype) ⟨r π, hπ⟩ w
      _ = _ := hμ₀ _
  rw [coefficientReflection_apply, ← rotation_neg_eq_inv r h0 hadd]
  exact (oddCompactIntegral_formula hV τ hτ r hr h0 hadd hperiod
    hlevel μ₀ φ.toLinearMap hφ hs v).symm

/-- Two normalized families have the same meromorphic germ after evaluation. -/
theorem normalizedCoefficientFamily_eventuallyEq
    (C : Subgroup K) (r : ℝ → K) (τ : Representation ℂ K V)
    (μ₀ : Representation ℂ K W) (κ : ℝ)
    (S A : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (τ.comp C.subtype) (μ₀.comp C.subtype)))
    (hS : IsNormalizedRankOneMultiplicityFamily C r τ μ₀ κ S)
    (hA : IsNormalizedRankOneMultiplicityFamily C r τ μ₀ κ A)
    (φ : Representation.IntertwiningMap (τ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (z : ℂ) : (fun w ↦ S w φ v) =ᶠ[𝓝[≠] z] (fun w ↦ A w φ v) := by
  apply meromorphic_eventuallyEq_of_positive_real (hS.1 φ v) (hA.1 φ v)
  intro s hs
  rw [hS.2 s hs, hA.2 s hs]

/-- Ordinary values are determined when both evaluated families are continuous
at the specified parameter. -/
theorem normalizedCoefficientFamily_ordinary_eq
    (C : Subgroup K) (r : ℝ → K) (τ : Representation ℂ K V)
    (μ₀ : Representation ℂ K W) (κ : ℝ)
    (S A : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (τ.comp C.subtype) (μ₀.comp C.subtype)))
    (hS : IsNormalizedRankOneMultiplicityFamily C r τ μ₀ κ S)
    (hA : IsNormalizedRankOneMultiplicityFamily C r τ μ₀ κ A)
    (z : ℂ) (hScont : ∀ φ v, ContinuousAt (fun w ↦ S w φ v) z)
    (hAcont : ∀ φ v, ContinuousAt (fun w ↦ A w φ v) z) : S z = A z := by
  apply LinearMap.ext
  intro φ
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hScont φ v).tendsto.mono_left nhdsWithin_le_nhds)
    ((hAcont φ v).tendsto.mono_left nhdsWithin_le_nhds)
    (normalizedCoefficientFamily_eventuallyEq C r τ μ₀ κ S A hS hA φ v z)

/-- A normalized family in meromorphic normal form is regular wherever
another representative of the same normalized family is analytic. The
regular value is the value of that representative. -/
theorem normalizedCoefficientFamily_analytic_eq
    (C : Subgroup K) (r : ℝ → K) (τ : Representation ℂ K V)
    (μ₀ : Representation ℂ K W) (κ : ℝ)
    (S A : ℂ → Module.End ℂ
      (Representation.IntertwiningMap (τ.comp C.subtype) (μ₀.comp C.subtype)))
    (hS : IsNormalizedRankOneMultiplicityFamily C r τ μ₀ κ S)
    (hA : IsNormalizedRankOneMultiplicityFamily C r τ μ₀ κ A)
    (z : ℂ) (hnf : ∀ φ v, MeromorphicNFAt (fun w ↦ S w φ v) z)
    (han : ∀ φ v, AnalyticAt ℂ (fun w ↦ A w φ v) z) :
    (∀ φ v, AnalyticAt ℂ (fun w ↦ S w φ v) z) ∧ S z = A z := by
  have hSana (φ : Representation.IntertwiningMap (τ.comp C.subtype) (μ₀.comp C.subtype))
      (v : V) : AnalyticAt ℂ (fun w ↦ S w φ v) z := by
    have h := ((hnf φ v).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (han φ v).meromorphicNFAt).mp
        (normalizedCoefficientFamily_eventuallyEq C r τ μ₀ κ S A hS hA φ v z)
    exact (han φ v).congr h.symm
  exact ⟨hSana, normalizedCoefficientFamily_ordinary_eq C r τ μ₀ κ S A hS hA z
    (fun φ v ↦ (hSana φ v).continuousAt) (fun φ v ↦ (han φ v).continuousAt)⟩

/-- The involution hypothesis follows from the original half-turn covariance. -/
theorem rotation_quarter_square_mem (C : Subgroup K) (r : ℝ → K)
    (hadd : ∀ a b, r (a+b) = r a * r b) (hπ : r π ∈ C) :
    r (π/2) * r (π/2) ∈ C := by
  rw [← hadd, show π/2+π/2 = π by ring]
  exact hπ

/-- The even family is invertible at zero and on the positive complementary
interval. This assertion concerns the full coefficient space. -/
theorem evenCoefficientFamily_bijective_complementary
    (C : Subgroup K) (τ : Representation ℂ K V) (μ₀ : Representation ℂ K W)
    (r : ℝ → K) (hadd : ∀ a b, r (a+b) = r a * r b) (hπ : r π ∈ C)
    (hq : ∀ c ∈ C, r (π/2) * c * (r (π/2))⁻¹ ∈ C)
    (s : ℝ) (hl : 0 ≤ s) (hu : s < 1) :
    Function.Bijective (evenCoefficientFamily C τ μ₀ (r (π/2)) hq (s : ℂ)) := by
  apply evenCoefficientFamily_bijective C τ μ₀ (r (π/2)) hq
    (rotation_quarter_square_mem C r hadd hπ)
  · exact_mod_cast (show 1+s ≠ 0 by linarith)
  · exact_mod_cast (show 1-s ≠ 0 by linarith)

end ClassicalFPP.SectionFour
