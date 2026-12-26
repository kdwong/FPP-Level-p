import ClassicalFPP.SectionFiveDeformation
import ClassicalFPP.SectionThreeSpectral

/-! The spectral choice of moving lines in the conclusion of Section 5. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFive

/-- The absolute spectral coordinates of the residual inducing datum.
Adding zero to the unmatched string does not affect a gap above zero. -/
def residualSpectrum {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) (m : ℕ) : Set ℝ :=
  {z | (∃ j : ℕ, j ≤ m ∧ z = j) ∨
    ∃ i, z = x i + ((k i : ℝ) + 1) / 2 ∨ z = |x i - ((k i : ℝ) + 1) / 2|}

theorem fixed_string_bound {S : Set ℝ} {lo hi : ℝ} (gap : AbsoluteSpectralGap S lo hi)
    (m : ℕ) (hm : ∀ j : ℕ, j ≤ m → (j : ℝ) ∈ S) : (m : ℝ) ≤ lo := by
  have h := SectionThree.zero_chain_contents_le (fun i : Fin (m + 1) ↦ (i.val : ℝ))
    gap.nonneg (by linarith [gap.width]) (by simp)
    (fun i ↦ gap.separates _ (hm i.val (by have := i.isLt; omega)))
    (fun i ↦ by simp)
  simpa only [Fin.val_last] using h (Fin.last m)

/-- After the unitary comparison excludes upper endpoints of content
greater than one, a nonempty set of weight-zero or weight-one lines moves. -/
theorem exists_moving_line {n m : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) {lo hi : ℝ}
    (gap : AbsoluteSpectralGap (residualSpectrum k x m) lo hi)
    (hlarge : ∀ i, 1 < k i → x i + ((k i : ℝ) + 1) / 2 ≤ lo) :
    (m : ℝ) ≤ lo ∧ ∃ i, k i ≤ 1 ∧ hi ≤ x i + ((k i : ℝ) + 1) / 2 := by
  have hm : (m : ℝ) ≤ lo := fixed_string_bound gap m fun j hj ↦ Or.inl ⟨j, hj, rfl⟩
  refine ⟨hm, ?_⟩
  rcases gap.upper_mem with ⟨j, hj, he⟩ | ⟨i, he | he⟩
  · have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith [gap.width]
  · refine ⟨i, ?_, he.le⟩
    by_contra hk
    have h := hlarge i (by omega)
    linarith [gap.width]
  · have hle : |x i - ((k i : ℝ) + 1) / 2| ≤ x i + ((k i : ℝ) + 1) / 2 :=
      abs_le.mpr ⟨by linarith [hx i], by linarith [Nat.cast_nonneg (α := ℝ) (k i)]⟩
    refine ⟨i, ?_, he.le.trans hle⟩
    by_contra hk
    have h := hlarge i (by omega)
    linarith [gap.width]

theorem fixed_line_bound {n m : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ)
    {lo hi : ℝ} (gap : AbsoluteSpectralGap (residualSpectrum k x m) lo hi)
    (hlarge : ∀ i, 1 < k i → x i + ((k i : ℝ) + 1) / 2 ≤ lo)
    (i : Fin n) (hfixed : ¬ (k i ≤ 1 ∧ hi ≤ x i + ((k i : ℝ) + 1) / 2)) :
    x i + ((k i : ℝ) + 1) / 2 ≤ lo := by
  by_cases hk : k i ≤ 1
  · exact (gap.separates _ (Or.inr ⟨i, Or.inl rfl⟩)).resolve_right (fun h ↦ hfixed ⟨hk, h⟩)
  · exact hlarge i (by omega)

/-- The exceptional spectral pairs give precisely the strict hypotheses
in Proposition 5.3. -/
theorem moving_line_bound {n m : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ)
    {lo hi : ℝ} (gap : AbsoluteSpectralGap (residualSpectrum k x m) lo hi)
    (i : Fin n) (hhigh : hi ≤ x i + ((k i : ℝ) + 1) / 2) :
    (k i = 0 → lo + 3 / 2 < x i) ∧ (k i = 1 → max lo (1 / 2) < x i) := by
  have hother : |x i - ((k i : ℝ) + 1) / 2| ∈ residualSpectrum k x m :=
    Or.inr ⟨i, Or.inr rfl⟩
  constructor
  · intro he
    simp only [he, Nat.cast_zero, zero_add] at hhigh hother
    exact gap.quaternionic_weight_zero hhigh hother
  · intro he
    simp only [he, Nat.cast_one] at hhigh hother
    norm_num at hhigh hother
    exact gap.quaternionic_weight_one hhigh hother

end ClassicalFPP.SectionFive
