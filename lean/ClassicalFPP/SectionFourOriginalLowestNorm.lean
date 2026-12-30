import ClassicalFPP.SectionFourOriginalWeightProjection
import Mathlib.Algebra.Order.Ring.Int

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "D" => originalNativeCompactWeightData n
local notation "ω" => originalNativeCompactWeight n

/-- The squared Vogan norm of an original integral compact weight. -/
theorem originalNativeCompact_cost_sites (μ : Fin n → ℤ) :
    (D).cost (ω (fun i ↦ (μ i : ℂ))) = ∑ i : Fin n, (site μ i : ℝ) ^ 2 := by
  let weight : Module.Dual ℂ (D).h := ω (fun i ↦ (μ i : ℂ))
  let shifted : Module.Dual ℂ (originalNativeCompactCartan n) := weight + 2 • (D).rho
  have hcoords : originalNativeCompactWeightCoordinates n shifted =
      fun i ↦ (site μ i : ℂ) := originalNativeCompact_shifted_weight_coordinates n μ
  have hform : (D).cost (ω (fun i ↦ (μ i : ℂ))) =
      (star (originalNativeCompactWeightCoordinates n shifted) ⬝ᵥ
        originalNativeCompactWeightCoordinates n shifted).re :=
    originalNativeCompactWeightForm_apply n shifted shifted
  apply hform.trans
  apply Eq.trans (congrArg (fun v : Fin n → ℂ ↦ (star v ⬝ᵥ v).re) hcoords)
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, pow_two]

private theorem absoluteSites_square_sum (μ : Fin n → ℤ) :
    ((absoluteSites μ).map (fun k : ℕ ↦ (k : ℝ) ^ 2)).sum =
      ∑ i : Fin n, (site μ i : ℝ) ^ 2 := by
  rw [absoluteSites, Multiset.map_map]
  change (∑ i : Fin n, ((site μ i).natAbs : ℝ) ^ 2) = _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Equality of absolute shifted-site multisets preserves the original compact norm. -/
theorem originalNativeCompact_cost_eq_of_absoluteSites (μ ν : Fin n → ℤ)
    (h : absoluteSites μ = absoluteSites ν) :
    (D).cost (ω (fun i ↦ (μ i : ℂ))) = (D).cost (ω (fun i ↦ (ν i : ℂ))) := by
  have he := congrArg (fun s : Multiset ℕ ↦ (s.map (fun k : ℕ ↦ (k : ℝ) ^ 2)).sum) h
  exact (originalNativeCompact_cost_sites n μ).trans
    ((absoluteSites_square_sum n μ).symm.trans
      (he.trans ((absoluteSites_square_sum n ν).trans (originalNativeCompact_cost_sites n ν).symm)))

end ClassicalFPP.SectionFour
