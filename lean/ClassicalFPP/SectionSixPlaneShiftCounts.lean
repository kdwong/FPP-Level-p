import ClassicalFPP.SectionSixRectangleTrace
import ClassicalFPP.SectionSixCompactRootCoordinates

/-! Positive-plane coefficients of the noncompact determinant weight. -/

noncomputable section
open Matrix Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem complex_sum_indicator {J : Type*} [Fintype J] (P : J → Prop) (z : ℂ) :
    (∑ j : J, if P j then z else 0) = ((Finset.univ.filter P).card : ℂ) * z := by
  rw [← Finset.sum_filter]
  simp

theorem compactRow_sum_eq {E I : Type*} [Fintype E] [Fintype I]
    (f : CompactRowIndex E I → ℂ) :
    (∑ j, f j) = (∑ e : E, f (.inl e)) +
      ((∑ i : I, f (.inr (.inl i))) + ∑ i : I, f (.inr (.inr i))) := by
  simp only [Fintype.sum_sum_type]

theorem rectangle_sum_single_plane {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]
    (a : I → ℝ) (b : R → ℝ) (i : I) (z : ℂ) :
    (∑ l : I, ∑ j : R, if b j < a l then Pi.single i z l else 0) =
      ∑ j : R, if b j < a i then z else 0 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [Pi.single_apply, hli, hli.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem rectangle_weight_sum_first_plane {E I F K : Type*}
    [Fintype E] [Fintype I] [DecidableEq I] [Fintype F] [Fintype K]
    (a : I → ℝ) (b : K → ℝ) (i : I) (z : ℂ) :
    (∑ p : NoncompactPositiveRectangle (compactRowWeight E I a) (compactRowWeight F K b),
      compactRowCartanWeight (E := E) (Pi.single i z) p.val.1) =
      (∑ j : CompactRowIndex F K, if compactRowWeight F K b j < a i then z else 0) -
        ∑ j : CompactRowIndex F K, if compactRowWeight F K b j < -a i then z else 0 := by
  have hh := rectangle_weight_sum_eq_ite (compactRowWeight E I a) (compactRowWeight F K b)
    (compactRowCartanWeight (E := E) (Pi.single i z)) (fun _ ↦ 0)
  simp only [sub_zero] at hh
  rw [hh, compactRow_sum_eq]
  change (∑ _ : E, ∑ j : CompactRowIndex F K, if compactRowWeight F K b j < 0 then (0 : ℂ) else 0) +
    ((∑ l : I, ∑ j : CompactRowIndex F K, if compactRowWeight F K b j < a l then Pi.single i z l else 0) +
      ∑ l : I, ∑ j : CompactRowIndex F K, if compactRowWeight F K b j < -a l then -Pi.single i z l else 0) = _
  simp only [ite_self, Finset.sum_const_zero, zero_add]
  rw [rectangle_sum_single_plane]
  have hneg (l : I) : -((Pi.single i z : I → ℂ) l) = (Pi.single i (-z) : I → ℂ) l := by
    by_cases h : i = l <;> simp [Pi.single_apply, h]
  simp only [hneg]
  rw [rectangle_sum_single_plane]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem signed_row_sum_below_positive {F K : Type*} [Fintype F] [Fintype K]
    (b : K → ℝ) (hb : ∀ k, 0 ≤ b k) (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (∑ j : CompactRowIndex F K, if compactRowWeight F K b j < x then z else 0) =
      (Fintype.card F : ℂ) * z + ((Finset.univ.filter (fun k ↦ b k < x)).card : ℂ) * z +
        (Fintype.card K : ℂ) * z := by
  have hneg : ∀ k, -b k < x := by intro k; linarith [hb k]
  rw [compactRow_sum_eq]
  simp only [compactRowWeight, if_pos hx]
  simp only [hneg, if_true, complex_sum_indicator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem signed_row_sum_below_negative {F K : Type*} [Fintype F] [Fintype K]
    (b : K → ℝ) (hb : ∀ k, 0 ≤ b k) (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (∑ j : CompactRowIndex F K, if compactRowWeight F K b j < -x then z else 0) =
      ((Finset.univ.filter (fun k ↦ x < b k)).card : ℂ) * z := by
  have hzero : ¬ (0 : ℝ) < -x := by linarith
  have hpos : ∀ k, ¬ b k < -x := by intro k; linarith [hb k]
  rw [compactRow_sum_eq]
  simp only [compactRowWeight, hzero, hpos, if_false, Finset.sum_const_zero, zero_add, neg_lt_neg_iff]
  exact complex_sum_indicator (fun k ↦ x < b k) z

theorem complex_comparison_counts {K : Type*} [Fintype K] (b : K → ℝ) (x : ℝ) :
    ((Finset.univ.filter (fun k ↦ b k < x)).card : ℂ) + (Fintype.card K : ℂ) -
      ((Finset.univ.filter (fun k ↦ x < b k)).card : ℂ) =
        2 * ((Finset.univ.filter (fun k ↦ b k < x)).card : ℂ) +
          ((Finset.univ.filter (fun k ↦ b k = x)).card : ℂ) := by
  have hp (k : K) :
      (if b k < x then (1 : ℂ) else 0) + 1 - (if x < b k then (1 : ℂ) else 0) =
        (if b k < x then (2 : ℂ) else 0) + (if b k = x then (1 : ℂ) else 0) := by
    rcases lt_trichotomy (b k) x with h | h | h
    · norm_num [h, not_lt_of_gt h, ne_of_lt h]
    · norm_num [h]
    · norm_num [h, not_lt_of_gt h, ne_of_gt h]
  have hs := congrArg (fun f : K → ℂ ↦ ∑ k, f k) (funext hp)
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, complex_sum_indicator,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul, mul_comm] using hs

theorem rectangle_positive_plane_coefficient {E I F K : Type*}
    [Fintype E] [Fintype I] [DecidableEq I] [Fintype F] [Fintype K]
    (a : I → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k) (i : I) (hi : 0 < a i) (z : ℂ) :
    (∑ p : NoncompactPositiveRectangle (compactRowWeight E I a) (compactRowWeight F K b),
      compactRowCartanWeight (E := E) (Pi.single i z) p.val.1) =
      ((Fintype.card F : ℂ) + 2 * ((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) +
        ((Finset.univ.filter (fun k ↦ b k = a i)).card : ℂ)) * z := by
  rw [rectangle_weight_sum_first_plane, signed_row_sum_below_positive b hb (a i) hi z,
    signed_row_sum_below_negative b hb (a i) hi z]
  have hc := complex_comparison_counts b (a i)
  linear_combination z * hc

def positiveRectangleSwapEquiv {L R : Type*}
    (oppL : L → L) (hL : Function.Involutive oppL) (oppR : R → R) (hR : Function.Involutive oppR)
    (aL : L → ℝ) (haL : ∀ i, aL (oppL i) = -aL i)
    (aR : R → ℝ) (haR : ∀ j, aR (oppR j) = -aR j) :
    NoncompactPositiveRectangle aL aR ≃ NoncompactPositiveRectangle aR aL where
  toFun p := ⟨(oppR p.val.2, oppL p.val.1), by
    rw [haL, haR]
    exact neg_lt_neg p.property⟩
  invFun q := ⟨(oppL q.val.2, oppR q.val.1), by
    rw [haR, haL]
    exact neg_lt_neg q.property⟩
  left_inv p := Subtype.ext (Prod.ext (hL p.val.1) (hR p.val.2))
  right_inv q := Subtype.ext (Prod.ext (hR q.val.1) (hL q.val.2))

theorem rectangle_weight_sum_swap {L R : Type*} [Fintype L] [Fintype R]
    (oppL : L → L) (hL : Function.Involutive oppL) (oppR : R → R) (hR : Function.Involutive oppR)
    (aL : L → ℝ) (haL : ∀ i, aL (oppL i) = -aL i)
    (aR : R → ℝ) (haR : ∀ j, aR (oppR j) = -aR j)
    (dL : L → ℂ) (hdL : ∀ i, dL (oppL i) = -dL i)
    (dR : R → ℂ) (hdR : ∀ j, dR (oppR j) = -dR j) :
    (∑ p : NoncompactPositiveRectangle aL aR, (dL p.val.1 - dR p.val.2)) =
      ∑ q : NoncompactPositiveRectangle aR aL, (dR q.val.1 - dL q.val.2) := by
  apply Fintype.sum_equiv (positiveRectangleSwapEquiv oppL hL oppR hR aL haL aR haR)
  intro p
  change dL p.val.1 - dR p.val.2 = dR (oppR p.val.2) - dL (oppL p.val.1)
  rw [hdR, hdL]
  ring

theorem rectangle_positive_second_plane_coefficient {E I F K : Type*}
    [Fintype E] [Fintype I] [Fintype F] [Fintype K] [DecidableEq K]
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (b : K → ℝ) (k : K) (hk : 0 < b k) (z : ℂ) :
    (∑ p : NoncompactPositiveRectangle (compactRowWeight E I a) (compactRowWeight F K b),
      -compactRowCartanWeight (E := F) (Pi.single k z) p.val.2) =
      ((Fintype.card E : ℂ) + 2 * ((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) +
        ((Finset.univ.filter (fun i ↦ a i = b k)).card : ℂ)) * z := by
  have hs := rectangle_weight_sum_swap
    (compactRowOpposite E I) (compactRowOpposite_involutive E I)
    (compactRowOpposite F K) (compactRowOpposite_involutive F K)
    (compactRowWeight E I a) (compactRowWeight_opposite E I a)
    (compactRowWeight F K b) (compactRowWeight_opposite F K b)
    (fun _ ↦ 0) (by intro i; simp)
    (compactRowCartanWeight (E := F) (Pi.single k z)) (by
      rintro (f | j | j) <;> simp [compactRowCartanWeight, compactRowOpposite])
  simp only [zero_sub, sub_zero] at hs
  rw [hs]
  exact rectangle_positive_plane_coefficient b a ha k hk z

theorem compactRowWeight_single_complex {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I]
    (i : I) (z : ℝ) (p : CompactRowIndex E I) :
    (compactRowWeight E I (Pi.single i z) p : ℂ) =
      compactRowCartanWeight (E := E) (Pi.single i (z : ℂ)) p := by
  rcases p with e | j | j
  · rfl
  · by_cases h : i = j <;> simp [compactRowWeight, compactRowCartanWeight, Pi.single_apply, h, eq_comm]
  · by_cases h : i = j <;> simp [compactRowWeight, compactRowCartanWeight, Pi.single_apply, h, eq_comm]

theorem compactRowWeight_complex_zero {E I : Type*} [Fintype E] [Fintype I] (p : CompactRowIndex E I) :
    (compactRowWeight E I (fun _ ↦ 0) p : ℂ) = 0 := by
  rcases p with e | i | i <;> simp [compactRowWeight]

theorem rectangle_real_positive_first_plane {E I F K : Type*}
    [Fintype E] [Fintype I] [DecidableEq I] [Fintype F] [Fintype K]
    (a : I → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k) (i : I) (hi : 0 < a i) (z : ℝ) :
    (∑ p : NoncompactPositiveRectangle (compactRowWeight E I a) (compactRowWeight F K b),
      ((compactRowWeight E I (Pi.single i z) p.val.1 : ℂ) -
        (compactRowWeight F K (fun _ ↦ 0) p.val.2 : ℂ))) =
      ((Fintype.card F : ℂ) + 2 * ((Finset.univ.filter (fun k ↦ b k < a i)).card : ℂ) +
        ((Finset.univ.filter (fun k ↦ b k = a i)).card : ℂ)) * (z : ℂ) := by
  simp only [compactRowWeight_single_complex, compactRowWeight_complex_zero, sub_zero]
  exact rectangle_positive_plane_coefficient a b hb i hi (z : ℂ)

theorem rectangle_real_positive_second_plane {E I F K : Type*}
    [Fintype E] [Fintype I] [Fintype F] [Fintype K] [DecidableEq K]
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (b : K → ℝ) (k : K) (hk : 0 < b k) (z : ℝ) :
    (∑ p : NoncompactPositiveRectangle (compactRowWeight E I a) (compactRowWeight F K b),
      ((compactRowWeight E I (fun _ ↦ 0) p.val.1 : ℂ) -
        (compactRowWeight F K (Pi.single k z) p.val.2 : ℂ))) =
      ((Fintype.card E : ℂ) + 2 * ((Finset.univ.filter (fun i ↦ a i < b k)).card : ℂ) +
        ((Finset.univ.filter (fun i ↦ a i = b k)).card : ℂ)) * (z : ℂ) := by
  simp only [compactRowWeight_single_complex, compactRowWeight_complex_zero, zero_sub]
  exact rectangle_positive_second_plane_coefficient a ha b k hk (z : ℂ)

end ClassicalFPP.SectionSix
