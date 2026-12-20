import ClassicalFPP.SectionFourTwoLineMultiplicity
import ClassicalFPP.SectionFourCoefficientFamily

/-! The regular coefficient families for the original real two-line factor.
The compact intersection and quarter-rotation normalizer are the actual
subgroups of GL(2,R). -/

noncomputable section
open Matrix Module Real Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator LieGroup SpecialOrthogonalCayley

set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

local notation "B₂" => typeAUpperTriangularSubgroup (Fin 2)
local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "C₂" => (B₂).comap (K₂).subtype
local notation "O₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ)
local notation "I_K" => 𝓘(ℝ, ↥O₂)
local notation "r" => twoLineCompactRotation

local instance twoLineFamilyOrthogonalAtlas : ChartedSpace ↥O₂ K₂ := typeAOrthogonalChartedSpace 0
local instance twoLineFamilyOrthogonalLieGroup : LieGroup I_K ∞ K₂ := lieGroup_typeAOrthogonal 0

/-- The actual half-turn belongs to the original compact inducing subgroup. -/
theorem twoLineCompactIntersection_halfTurn_mem : r π ∈ C₂ :=
  typeAPlaneRotation_pi_mem_upperTriangular twoLinePlaneIndex

/-- The quarter-turn normalizes the actual diagonal-sign intersection. -/
theorem twoLineQuarter_normalizes_intersection :
    ∀ c ∈ C₂, r (π/2) * c * (r (π/2))⁻¹ ∈ C₂ := by
  intro c hc
  let d : C₂ := ⟨c, hc⟩
  have hneg (t : ℝ) : r (-t) = (r t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← twoLineCompactRotation_geometry.2.2.1, neg_add_cancel,
      twoLineCompactRotation_geometry.2.1]
  have hπ : r (-π) ∈ C₂ := by
    rw [hneg]
    exact (C₂).inv_mem twoLineCompactIntersection_halfTurn_mem
  have hd := typeAPlaneRotation_mul_diagonalSign twoLinePlaneIndex d (π/2)
  change r (π/2) * c = c * r (if d.val.val.val 0 0 = d.val.val.val 1 1 then π/2 else -(π/2)) at hd
  by_cases he : d.val.val.val 0 0 = d.val.val.val 1 1
  · rw [if_pos he] at hd
    rw [hd, mul_assoc, mul_inv_cancel, mul_one]
    exact hc
  · rw [if_neg he] at hd
    rw [hd, ← hneg, mul_assoc, ← twoLineCompactRotation_geometry.2.2.1,
      show -(π/2) + -(π/2) = -π by ring]
    exact (C₂).mul_mem hc hπ

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]
  (τ : Representation ℂ K₂ V) (μ₀ : Representation ℂ K₂ W)

local notation "Q" => coefficientReflection C₂ τ μ₀ (r (π/2)) twoLineQuarter_normalizes_intersection
local notation "A" => evenCoefficientFamily C₂ τ μ₀ (r (π/2)) twoLineQuarter_normalizes_intersection

theorem twoLineQuarter_coefficient_involutive : Function.Involutive Q :=
  coefficientReflection_involutive _ _ _ _ _
    (rotation_quarter_square_mem _ r twoLineCompactRotation_geometry.2.2.1
      twoLineCompactIntersection_halfTurn_mem)

/-- The actual even normalized integral has a meromorphic family on the
full inducing coefficient space. -/
theorem twoLine_even_normalized_family
    (hV : Module.Finite ℂ V) (hτ : IsSmoothFiniteRepresentation (I := I_K) hV τ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator (I := I_K) r twoLineCompactRotation_geometry.2.1)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hμ₀ : ∀ t w, μ₀ (r t) w = w) :
    IsNormalizedRankOneMultiplicityFamily C₂ r τ μ₀ 0 A :=
  evenCoefficientFamily_isNormalized hV τ hτ r twoLineCompactRotation_geometry.1
    twoLineCompactRotation_geometry.2.1 twoLineCompactRotation_geometry.2.2.1
    twoLineCompactRotation_geometry.2.2.2 hlevel C₂
    twoLineCompactIntersection_halfTurn_mem twoLineQuarter_normalizes_intersection μ₀ hμ₀

/-- The actual odd target weights imply the endpoint sign used in the
integral calculation. -/
theorem twoLine_odd_endpoint_of_weights
    (hweights : ∀ w : W, ∃ p n : W, w = p+n ∧
      (∀ t, μ₀ (r t) p = Complex.exp ((t : ℂ)*Complex.I) • p) ∧
      ∀ t, μ₀ (r t) n = Complex.exp ((-(t : ℂ))*Complex.I) • n) :
    ∀ w, μ₀ (r π) w = -w := by
  intro w
  obtain ⟨p, n, hw, hp, hn⟩ := hweights w
  rw [hw, map_add, hp, hn]
  simp [Complex.exp_neg, Complex.exp_pi_mul_I, add_comm]

/-- In odd parity the actual family is the constant coefficient involution. -/
theorem twoLine_odd_normalized_family
    (hV : Module.Finite ℂ V) (hτ : IsSmoothFiniteRepresentation (I := I_K) hV τ)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator (I := I_K) r twoLineCompactRotation_geometry.2.1)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hweights : ∀ w : W, ∃ p n : W, w = p+n ∧
      (∀ t, μ₀ (r t) p = Complex.exp ((t : ℂ)*Complex.I) • p) ∧
      ∀ t, μ₀ (r t) n = Complex.exp ((-(t : ℂ))*Complex.I) • n) :
    IsNormalizedRankOneMultiplicityFamily C₂ r τ μ₀ 1 (fun _ ↦ Q) :=
  oddCoefficientFamily_isNormalized hV τ hτ r twoLineCompactRotation_geometry.1
    twoLineCompactRotation_geometry.2.1 twoLineCompactRotation_geometry.2.2.1
    twoLineCompactRotation_geometry.2.2.2 hlevel C₂
    twoLineCompactIntersection_halfTurn_mem twoLineQuarter_normalizes_intersection μ₀
    (twoLine_odd_endpoint_of_weights μ₀ hweights)

theorem twoLine_even_regular_and_bijective (z : ℂ) (hp : 1+z ≠ 0) (hm : 1-z ≠ 0) :
    (∀ φ v, AnalyticAt ℂ (fun w ↦ A w φ v) z) ∧ Function.Bijective (A z) := by
  refine ⟨evenCoefficientFamily_analytic _ _ _ _ _ z hp, ?_⟩
  exact evenCoefficientFamily_bijective _ _ _ _ _
    (rotation_quarter_square_mem _ r twoLineCompactRotation_geometry.2.2.1
      twoLineCompactIntersection_halfTurn_mem) z hp hm

theorem twoLine_odd_regular_and_bijective (z : ℂ) :
    (∀ φ v, AnalyticAt ℂ (fun _ : ℂ ↦ Q φ v) z) ∧ Function.Bijective Q :=
  ⟨fun _ _ ↦ analyticAt_const, (twoLineQuarter_coefficient_involutive τ μ₀).bijective⟩

end ClassicalFPP.SectionFour
