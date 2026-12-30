import ClassicalFPP.MatrixSupportTrace

/-! Unimodularity for a matrix Lie algebra supported on a symmetric relation. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L I : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [Fintype I] [DecidableEq I]

theorem complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have e : (2 : ℂ) * z = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

theorem trace_ad_zero_of_symmetric_support
    (φ : L →ₗ⁅ℂ⁆ Matrix I I ℂ) (hφ : Function.Injective φ)
    (r : I → I → Prop) [DecidableRel r] (hr : ∀ i j, r i j ↔ r j i)
    (hs : ∀ y i j, ¬ r i j → φ y i j = 0)
    (hu : ∀ i j, r i j → ∃ y, φ y = Matrix.single i j 1) (x : L) :
    LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) = 0 := by
  rw [trace_ad_of_matrix_support φ hφ r hs hu x]
  let a (i j : I) := if r i j then φ x i i - φ x j j else 0
  have ha (i j : I) : a i j = - a j i := by
    by_cases h : r i j
    · simp [a,h,(hr i j).mp h]
    simp [a,h,mt (hr i j).mpr h]
  have he : (∑ i, ∑ j, a i j) = -(∑ i, ∑ j, a i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ha i j
  change (∑ i, ∑ j, a i j) = 0
  exact complex_eq_zero_of_eq_neg he

end ClassicalFPP
