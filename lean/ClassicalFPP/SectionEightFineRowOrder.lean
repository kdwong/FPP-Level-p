import ClassicalFPP.SectionEightFineLabels
import ClassicalFPP.SectionEightRootCounts

/-! The two orders on the signed content spaces and their restrictions to the compact rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionEight
variable {n : ℕ} (S : Sites (Fin n))
open SectionFour SectionFive
local notation "p₁" => Finset.card (contentLevelIndexSet (Sites.orientation S) 1)
local notation "q₁" => Finset.card (contentLevelIndexSet (Sites.orientation S) (-1))
local notation "t₁" => contentLevelIndex (Sites.orientation S) 1
local notation "b₁" => contentNegativeLevelIndex (Sites.orientation S) 1
local notation "I₁" => Fin p₁ ⊕ Fin q₁
namespace Sites
local notation "α₁" => Sites.upperRow S
local notation "β₁" => Sites.lowerRow S
local notation "r₁" => Sites.fineRows S
local notation "c₁" => Rows.labels (α₁) (β₁)

local notation "d₁" => Sites.signedContent S
local notation "s₁" => Sites.orientation S
local notation "u₁" => ((c₁) ∘ Sum.inl)
local notation "v₁" => ((c₁) ∘ Sum.inr)

theorem fine_upper (i : Fin p₁) : (d₁) ((t₁) i) = S.content ((t₁) i) := by
  rw [signedContent,contentLevelIndex_level S.orientation 1 i,one_mul]

theorem fine_lower (i : Fin q₁) : (d₁) ((b₁) i) = -S.content ((b₁) i) := by
  rw [signedContent,contentNegativeLevelIndex_level S.orientation 1 i,neg_one_mul]

theorem different_rows (i : Fin p₁) (j : Fin q₁) : (d₁) ((b₁) j) ≠ (d₁) ((t₁) i) := by
  have hn := lt_of_le_of_ne (S.nonnegative ((b₁) j))
    (Ne.symm (mt (S.content_zero_iff _).mp (S.lower_sign j).ne))
  rw [S.fine_upper,S.fine_lower]
  exact ((neg_neg_of_pos hn).trans_le (S.nonnegative _)).ne

theorem lower_order : StrictAnti (b₁) := by
  intro i j h
  exact (contentLevelIndex S.orientation (-1)).strictMono (Fin.rev_lt_rev.mpr h)

theorem fine_upper_order (ho : StrictAnti S.val) : Antitone (u₁) := by
  intro i j h
  have hm := S.signed_mono (ho.antitone ((t₁).monotone h))
  rw [S.fine_upper,S.fine_upper] at hm
  simp only [Function.comp_apply,S.fine_labels ((t₁) i),fineRows_upper,
    sub_le_sub_iff_right,add_le_add_iff_right]
  exact hm

theorem fine_lower_order (ho : StrictAnti S.val) : Antitone (v₁) := by
  intro i j h
  have hm := S.signed_mono (ho.antitone (S.lower_order.antitone h))
  rw [S.fine_lower,S.fine_lower,neg_le_neg_iff] at hm
  simp only [Function.comp_apply,S.fine_labels ((b₁) i),fineRows_lower,
    sub_le_sub_iff_right,add_le_add_iff_right]
  exact hm

end Sites

end ClassicalFPP.SectionEight
