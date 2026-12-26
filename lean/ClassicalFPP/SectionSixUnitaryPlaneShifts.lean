import ClassicalFPP.SectionSixUnitaryNilradicalTrace
import ClassicalFPP.SectionSixPlaneShiftCounts

/-! The unitary nilradical shifts and the common orthogonal-to-unitary translation. -/

noncomputable section
open Matrix Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem double_sum_single_first {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R]
    (P : L → R → Prop) [DecidablePred (fun p : L × R ↦ P p.1 p.2)]
    [∀ i j, Decidable (P i j)] (i : L) (z : ℂ) :
    (∑ l : L, ∑ j : R, if P l j then (Pi.single i z : L → ℂ) l else 0) =
      ∑ j : R, if P i j then z else 0 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [Pi.single_apply, hli, eq_comm]
  · simp

theorem unitary_nilradical_first_plane_shift {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (a : I → ℝ) (b : K → ℝ) (i : I) (z : ℂ) :
    LinearMap.trace ℂ (unitaryPositiveNoncompactMatrices a b)
      (unitaryNilradicalCartanAction a b (Pi.single i z) (fun _ ↦ 0)) =
      (((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) -
        ((Finset.univ.filter (fun k ↦ a i < b k)).card : ℂ)) * z := by
  refine (unitaryNilradicalCartanAction_trace a b (Pi.single i z) (fun _ ↦ 0)).trans ?_
  refine (congrArg₂ (· + ·)
    (rectangle_weight_sum_eq_ite a b (Pi.single i z) (fun _ ↦ 0))
    (rectangle_weight_sum_eq_ite b a (fun _ ↦ 0) (Pi.single i z))).trans ?_
  simp only [sub_zero, zero_sub]
  rw [double_sum_single_first, Finset.sum_comm]
  have hneg (l : I) : -((Pi.single i z : I → ℂ) l) = (Pi.single i (-z) : I → ℂ) l := by
    by_cases h : i = l <;> simp [h]
  simp only [hneg]
  rw [double_sum_single_first, complex_sum_indicator, complex_sum_indicator]
  ring

theorem unitary_nilradical_second_plane_shift {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (a : I → ℝ) (b : K → ℝ) (k : K) (z : ℂ) :
    LinearMap.trace ℂ (unitaryPositiveNoncompactMatrices a b)
      (unitaryNilradicalCartanAction a b (fun _ ↦ 0) (Pi.single k z)) =
      (((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) -
        ((Finset.univ.filter (fun i ↦ b k < a i)).card : ℂ)) * z := by
  refine (unitaryNilradicalCartanAction_trace a b (fun _ ↦ 0) (Pi.single k z)).trans ?_
  refine (congrArg₂ (· + ·)
    (rectangle_weight_sum_eq_ite a b (fun _ ↦ 0) (Pi.single k z))
    (rectangle_weight_sum_eq_ite b a (Pi.single k z) (fun _ ↦ 0))).trans ?_
  simp only [sub_zero, zero_sub]
  rw [Finset.sum_comm]
  have hneg (j : K) : -((Pi.single k z : K → ℂ) j) = (Pi.single k (-z) : K → ℂ) j := by
    by_cases h : k = j <;> simp [h]
  simp only [hneg]
  rw [double_sum_single_first, double_sum_single_first,
    complex_sum_indicator, complex_sum_indicator]
  ring

/-- The lower, equal and upper levels partition the opposite row. -/
theorem plane_comparison_card_partition {K : Type*} [Fintype K]
    (b : K → ℝ) (x : ℝ) :
    (Finset.univ.filter (fun k ↦ b k < x)).card +
      (Finset.univ.filter (fun k ↦ b k = x)).card +
      (Finset.univ.filter (fun k ↦ x < b k)).card = Fintype.card K := by
  have h (k : K) : (if b k < x then (1 : ℕ) else 0) +
      (if b k = x then 1 else 0) + (if x < b k then 1 else 0) = 1 := by
    rcases lt_trichotomy (b k) x with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Nat.cast_id] using congrArg (fun f : K → ℕ ↦ ∑ k, f k) (funext h)

/-- The actual unitary trace and orthogonal shift give the required common translation. -/
theorem unitary_orthogonal_first_inducing_translation {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (a : I → ℝ) (b : K → ℝ) (i : I) (α ε δ : ℂ) :
    (α + Fintype.card I - 1 + ε - LinearMap.trace ℂ
      (unitaryPositiveNoncompactMatrices a b)
      (unitaryNilradicalCartanAction a b (Pi.single i 1) (fun _ ↦ 0))) -
      (α - (δ + 2 * ((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) +
        ((Finset.univ.filter (fun k ↦ b k = a i)).card : ℂ))) =
      (Fintype.card I : ℂ) + Fintype.card K - 1 + ε + δ := by
  rw [unitary_nilradical_first_plane_shift, mul_one]
  have h : ((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) +
      ((Finset.univ.filter (fun k ↦ b k = a i)).card : ℂ) +
      ((Finset.univ.filter (fun k ↦ a i < b k)).card : ℂ) = Fintype.card K := by
    exact_mod_cast plane_comparison_card_partition b (a i)
  linear_combination h

theorem unitary_orthogonal_second_inducing_translation {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (a : I → ℝ) (b : K → ℝ) (k : K) (β ε δ : ℂ) :
    (β + Fintype.card K - 1 + δ - LinearMap.trace ℂ
      (unitaryPositiveNoncompactMatrices a b)
      (unitaryNilradicalCartanAction a b (fun _ ↦ 0) (Pi.single k 1))) -
      (β - (ε + 2 * ((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) +
        ((Finset.univ.filter (fun i ↦ a i = b k)).card : ℂ))) =
      (Fintype.card I : ℂ) + Fintype.card K - 1 + ε + δ := by
  rw [unitary_nilradical_second_plane_shift, mul_one]
  have h : ((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) +
      ((Finset.univ.filter (fun i ↦ a i = b k)).card : ℂ) +
      ((Finset.univ.filter (fun i ↦ b k < a i)).card : ℂ) = Fintype.card I := by
    exact_mod_cast plane_comparison_card_partition a (b k)
  linear_combination h

end ClassicalFPP.SectionSix
