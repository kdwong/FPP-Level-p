import ClassicalFPP.SectionFourSignLocalIntegrals
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation

/-! The actual coordinate-plane compact integrals on the exterior tensors
occurring in Proposition 4.5. -/

noncomputable section
open Module Set Langlands.RealCoveringGroups
open scoped BigOperators TensorProduct

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I B : Type*} [Fintype I] [LinearOrder I] [Fintype B] [DecidableEq B]

local notation "K" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
local notation "E[" j "," k "]" => ((⋀[ℂ]^j (I → ℂ)) ⊗[ℂ] (⋀[ℂ]^k (I → ℂ)))

/-- The tensor product of the two actual compact exterior-power actions. -/
def signExteriorCompactRepresentation (j k : ℕ) : Representation ℂ K E[j,k] :=
  (compactExteriorPowerRepresentation j).tprod (compactExteriorPowerRepresentation k)

/-- Every coordinate-plane rotation has integral weights between minus two
and two on the tensor product of any two exterior powers. -/
theorem signExteriorCompact_rotation_eigenbasis (j k : ℕ) (e : Fin 2 ⊕ B ≃ I) :
    ∃ (b : Basis (powersetCard I j × powersetCard I k) ℂ E[j,k])
      (m : powersetCard I j × powersetCard I k → ℤ),
      (∀ t S, signExteriorCompactRepresentation j k (typeACompactPlaneRotation e t) (b S) =
        Complex.exp ((m S : ℂ) * Complex.I * (t : ℂ)) • b S) ∧
      (∀ S, -2 ≤ m S ∧ m S ≤ 2) := by
  obtain ⟨a, ha⟩ := typeACompactPlaneRotation_coordinate_weights e
  let w (i : I) : ℤ := (if i = e (.inl 0) then 1 else 0) -
    (if i = e (.inl 1) then 1 else 0)
  let c {d : ℕ} (S : powersetCard I d) : ℤ :=
    ∑ i, w (powersetCard.ofFinEmbEquiv.symm S i)
  let m (S : powersetCard I j × powersetCard I k) := c S.1 + c S.2
  refine ⟨Basis.tensorProduct (a.exteriorPower j) (a.exteriorPower k), m, ?_, ?_⟩
  · intro t S
    exact exteriorTensorOfDegrees_eigenbasis_of_diagonal_curves j k a a
      ((typeACompactPlaneRotation e t).val.map (algebraMap ℝ ℂ)).toLin'
      ((typeACompactPlaneRotation e t).val.map (algebraMap ℝ ℂ)).toLin'
      w w t (ha t) (ha t) S
  · intro S
    have h₁ := subset_planeWeight_bounds (e (.inl 0)) (e (.inl 1)) S.1
    have h₂ := subset_planeWeight_bounds (e (.inl 0)) (e (.inl 1)) S.2
    change -1 ≤ c S.1 ∧ c S.1 ≤ 1 at h₁
    change -1 ≤ c S.2 ∧ c S.2 ≤ 1 at h₂
    change -2 ≤ c S.1 + c S.2 ∧ c S.1 + c S.2 ≤ 2
    omega

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]

/-- The normalized compact integral is injective on the actual exterior
tensor for every parameter greater than one. No branching or scalar-action
identity is assumed. -/
theorem signExteriorCompact_rankOne_integral_injective (j k : ℕ)
    (e : Fin 2 ⊕ B ≃ I) (μ₀ : Representation ℂ K W)
    (κ : ℝ) (hκ : κ = 0 ∨ κ = 1) {s : ℝ} (hs : 1 < s) :
    Function.Injective (fun φ : E[j,k] →ₗ[ℂ] W ↦ fun v : E[j,k] ↦
      rankOneMultiplicityIntegral (typeACompactPlaneRotation e)
        (signExteriorCompactRepresentation j k) μ₀ κ s φ v) := by
  obtain ⟨b, m, hb, hm⟩ := signExteriorCompact_rotation_eigenbasis j k e
  apply bounded_degree_two_rankOne_integral_injective (V := E[j,k]) (W := W) b m
    (typeACompactPlaneRotation e) (signExteriorCompactRepresentation j k) μ₀ κ hs hb hm
  rcases hκ with rfl | rfl
  · exact centeredSineKernelMoment_ne_zero (by linarith) (by norm_num)
  · rw [centeredSineKernelMoment_eq]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (firstOdd_rankOne_fourier_moments (by linarith : 0 < s)).1

end ClassicalFPP.SectionFour
