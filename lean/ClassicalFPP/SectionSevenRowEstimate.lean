import ClassicalFPP.SectionSevenRowCoroot

/-! The two eigenvalue bounds for a genuine dominant row. -/

noncomputable section
open Module ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

variable {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  {n ε : ℕ} (e : Basis I ℂ (Dual ℂ H)) (r : Fin n → I)

theorem row_estimate (hr : Function.Injective r) (Y : H) (hY : RowCoroot e r ε Y)
    (x y : I → ℝ)
    (hx : Antitone fun i ↦ x (r i)) (hxpos : ∀ i, 0 < x (r i))
    (hy : ∀ i k, i < k → |y (r k)| ≤ y (r i))
    (hypos : ε = 1 → ∀ i, 0 ≤ y (r i)) :
    0 ≤ (realCoordinateWeightMap e y Y).re ∧
    ∃ B : ℝ, 0 ≤ B ∧ B < (realCoordinateWeightMap e x Y).re + 2 ∧
      (∀ j, |(e j Y).re| ≤ B) ∧ (∀ j, (∀ i, r i ≠ j) → e j Y = 0) := by
  rcases hY with ⟨hε,i,he⟩ | ⟨i,k,hik,he | he⟩
  · rw [axis_eval e y Y _ _ he,axis_eval e x Y _ _ he]
    refine ⟨?_,2,by norm_num,?_,?_,fun j h ↦ by rw [he,if_neg (h i)]⟩
    · norm_num [Complex.mul_re]
      linarith [hypos hε i]
    · norm_num [Complex.mul_re]
      linarith [hxpos i]
    · intro j
      rw [he]
      split_ifs <;> norm_num
  · have he' (j) : e j Y = (if r i = j then 1 else 0) + (if r k = j then -1 else 0) := by
      rw [he,sub_eq_add_neg]
      split_ifs <;> simp
    rw [pair_eval e y Y _ _ _ he',pair_eval e x Y _ _ _ he']
    refine ⟨?_,1,by norm_num,?_,?_,fun j h ↦ by rw [he,if_neg (h i),if_neg (h k),sub_zero]⟩
    · simp
      linarith [(abs_le.mp (hy i k hik)).2]
    · simp
      linarith [hx hik.le]
    · intro j
      rw [he]
      split_ifs <;> norm_num
  rw [pair_eval e y Y _ _ 1 he, pair_eval e x Y _ _ 1 he]
  refine ⟨?_,1,by norm_num,?_,?_,fun j h ↦ by rw [he,if_neg (h i),if_neg (h k),add_zero]⟩
  · simp
    linarith [(abs_le.mp (hy i k hik)).1]
  · simp
    linarith [hxpos i,hxpos k]
  · intro j
    rw [he]
    by_cases h : r i = j
    · rw [if_pos h,if_neg (fun h' ↦ hik.ne (hr (h.trans h'.symm)))]
      norm_num
    rw [if_neg h]
    split_ifs <;> norm_num

omit [Fintype I] [DecidableEq I] in
theorem compactRowCartanWeight_bound {E L : Type} (x : L → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i, |(x i).re| ≤ B) (j : CompactRowIndex E L) :
    |(compactRowCartanWeight x j).re| ≤ B := by
  rcases j with j | j | j
  · simpa [compactRowCartanWeight] using hB
  · exact hx j
  simpa [compactRowCartanWeight] using hx j

theorem cross_block_bound {E F L R : Type} (x : L ⊕ R → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, |(x (.inl i)).re| ≤ a) (hy : ∀ k, |(x (.inr k)).re| ≤ b)
    (i j : OrthogonalCompactIndex E L F R)
    (h : orthogonalRowColor E L F R i ≠ orthogonalRowColor E L F R j) :
    (signatureCartanDiagonalCoordinate x i - signatureCartanDiagonalCoordinate x j).re ≤ a + b := by
  have hl := compactRowCartanWeight_bound (E := E) _ ha hx
  have hr := compactRowCartanWeight_bound (E := F) _ hb hy
  rw [Complex.sub_re]
  rcases i with i | i <;> rcases j with j | j
  · exact (h rfl).elim
  · exact sub_le_iff_le_add.mpr (by
      change (compactRowCartanWeight (fun l ↦ x (.inl l)) i).re ≤
        a + b + (compactRowCartanWeight (fun l ↦ x (.inr l)) j).re
      linarith [(abs_le.mp (hl i)).2,(abs_le.mp (hr j)).1])
  · change (compactRowCartanWeight (fun l ↦ x (.inr l)) i).re -
      (compactRowCartanWeight (fun l ↦ x (.inl l)) j).re ≤ a + b
    linarith [(abs_le.mp (hr i)).2,(abs_le.mp (hl j)).1]
  exact (h rfl).elim

end ClassicalFPP.SectionSeven
