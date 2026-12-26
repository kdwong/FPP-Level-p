import ClassicalFPP.SectionSixAxisSigns

/-! The Cartan involution modulo compact conjugation in the residual frame. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}

/-- In the split frame θ acts by minus one on the off-diagonal
rectangle. The two special orthogonal diagonal matrices below give
the compact correction. The remaining factor is trivial unless both
dimensions are odd, in which case it is a single reflection. -/
structure CartanSigns (R : IntegralDatum) (I : Finset (Fin R.f)) where
  large : R.LargeAxis → ℝ
  small : R.Axis → ℝ
  reflection : R.LargeAxis → ℝ
  large_unit : ∀ i, large i * large i = 1
  small_unit : ∀ i, small i * small i = 1
  det_large : (diagonal large).det = 1
  det_small : (diagonal small).det = 1
  plane : ∀ i, reflection (.inl (R.plusAxis i)) = 1 ∧
    reflection (.inl (R.minusAxis i)) = 1
  outer : (R.c + R.d) % 2 = 1 ∧ R.c % 2 = 1 →
    ∃ a, ∀ i, reflection i = if i = a then -1 else 1
  inner : (R.c + R.d) % 2 = 0 ∨ R.c % 2 = 0 → ∀ i, reflection i = 1
  fixes : ∀ t, diagonal reflection * R.splitMatrix (R.lineAt I t) R.y =
    R.splitMatrix (R.lineAt I t) R.y
  corrects : ∀ X : Matrix R.LargeAxis R.Axis ℝ,
    diagonal large * X * diagonal small = -(diagonal reflection * X)

theorem small_axis_card (R : IntegralDatum) : Fintype.card R.Axis = R.c := by
  simp only [Axis, Fintype.card_sum, Fintype.card_fin, c, two_mul]

private theorem neg_det {A : Type} [Fintype A] [DecidableEq A] (h : Fintype.card A % 2 = 0) :
    (diagonal (fun _ : A ↦ (-1 : ℝ))).det = 1 := by
  rw [det_diagonal, Finset.prod_const, Finset.card_univ]
  exact (Nat.even_iff.mpr h).neg_one_pow

theorem Admissible.cartan_signs (h : R.Admissible I) : Nonempty (R.CartanSigns I) := by
  by_cases hs : R.c % 2 = 0
  · refine ⟨fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1, by simp, by simp, by simp,
      neg_det (by rw [small_axis_card, hs]), by simp, fun h ↦ (by omega),
      by simp, by simp, ?_⟩
    intro X
    ext i j
    simp [mul_diagonal, diagonal_mul]
  by_cases hl : (R.c + R.d) % 2 = 0
  · refine ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 1, by simp, by simp,
      neg_det (by rw [axis_card, hl]), by simp, by simp, fun h ↦ (by omega),
      by simp, by simp, ?_⟩
    intro X
    ext i j
    simp [mul_diagonal, diagonal_mul]
  obtain ⟨a, hp, hv⟩ := h.free_axis (Or.inr (by omega))
  let r : R.LargeAxis → ℝ := fun i ↦ if i = a then -1 else 1
  refine ⟨fun i ↦ -r i, fun _ ↦ 1, r, ?_, by simp, ?_, by simp, ?_,
    fun _ ↦ ⟨a, fun _ ↦ rfl⟩, fun he ↦ (by omega), ?_, ?_⟩
  · intro i
    unfold r
    split <;> norm_num
  · have ho : Odd (Fintype.card R.LargeAxis) := by
      rw [axis_card, Nat.odd_iff]
      omega
    rw [det_diagonal]
    simp only [← neg_one_mul (r _), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ho.neg_one_pow]
    simp [r]
  · intro i
    exact ⟨if_neg (hp i).1.symm, if_neg (hp i).2.symm⟩
  · intro t
    ext i j
    rw [diagonal_mul]
    by_cases ha : i = a
    · rw [ha]
      simp [splitMatrix, hv t]
    rw [show r i = 1 from if_neg ha, one_mul]
  · intro X
    ext i j
    simp [mul_diagonal, diagonal_mul]

end ClassicalFPP.SectionSix.IntegralDatum
