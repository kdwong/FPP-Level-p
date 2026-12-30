import ClassicalFPP.SectionEightOuter
import ClassicalFPP.SectionEightSigns

/-! The grading obtained by adjoining the longest character interval to the zero block. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight

def contract (d : ℕ) (x : ℝ) : ℝ := if 0 < d ∧ |x| ≤ 1/2 then 0 else x

theorem contract_odd (d : ℕ) (x : ℝ) : contract d (-x) = -contract d x := by
  simp only [contract,abs_neg]
  split <;> simp

theorem contract_mono (d : ℕ) : Monotone (contract d) := by
  intro x y hxy
  unfold contract
  simp only [abs_le]
  split_ifs with ha hb hx
  · exact le_rfl
  · by_contra! h
    exact hb ⟨ha.1,by linarith [ha.2.1],by linarith⟩
  · by_contra! h
    exact ha ⟨hx.1,by linarith,by linarith [hx.2.2]⟩
  exact hxy

theorem contract_sum (d : ℕ) {x y : ℝ} (h : 0 ≤ x+y) :
    0 ≤ contract d x + contract d y := by
  have he := contract_mono d (show -x ≤ y by linarith)
  rw [contract_odd] at he
  linarith

theorem contract_sum_neg (d : ℕ) {x y : ℝ} (h : x+y ≤ 0) :
    contract d x + contract d y ≤ 0 := by
  have he := contract_mono d (show y ≤ -x by linarith)
  rw [contract_odd] at he
  linarith

variable {ι : Type*} [Fintype ι] {S : Sites ι} {d : ℕ} {t : ℤ}

theorem Sites.abs_signed (S : Sites ι) (i : ι) : |S.signedContent i| = S.content i := by
  rw [Sites.signedContent,abs_mul,abs_of_nonneg (S.nonnegative i)]
  rcases S.orientation_sign i with h|h <;> simp [h]

namespace Longest
variable (L : Longest S d t)

theorem contracted_inside (j : Fin d) : contract d (S.signedContent (L.index j)) = 0 := by
  have hc : S.content (L.index j) ≤ 1/2 := by
    by_cases h : S.val (L.index j) = 0
    · rw [(S.content_zero_iff _).mpr h]
      norm_num
    exact (L.content_half j h).le
  rw [contract,S.abs_signed,if_pos ⟨Nat.zero_lt_of_lt j.isLt,hc⟩]

theorem contracted_outside {i : ι} (hi : i ∉ Set.range L.index) :
    contract d (S.signedContent i) = S.signedContent i := by
  rw [contract,S.abs_signed,if_neg]
  exact fun h ↦ (show ¬ (1:ℝ) ≤ 1/2 by norm_num) ((L.outside_content h.1 hi).trans h.2)

theorem contracted_iff (i : ι) :
    contract d (S.signedContent i) = 0 ↔ i ∈ Set.range L.index := by
  constructor
  · intro h
    by_contra hi
    rw [L.contracted_outside hi] at h
    have he := S.abs_signed i
    rw [h,abs_zero] at he
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · exact L.nonzero i ((S.content_zero_iff i).mp he.symm)
    have := L.outside_content hd hi
    linarith
  rintro ⟨j,rfl⟩
  exact L.contracted_inside j

theorem contracted_radius (i : ι) :
    |contract d (S.signedContent i)| = if i ∈ Set.range L.index then 0 else S.content i := by
  by_cases hi : i ∈ Set.range L.index
  · rw [(L.contracted_iff i).mpr hi,abs_zero,if_pos hi]
  rw [L.contracted_outside hi,S.abs_signed,if_neg hi]

end Longest
end ClassicalFPP.SectionEight
