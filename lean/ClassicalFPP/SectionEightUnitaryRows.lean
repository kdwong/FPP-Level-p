import ClassicalFPP.SectionEightUnitarySites
import ClassicalFPP.SectionEightChainPosition

/-! The two ordered levels exhaust the indices of their signs at distance at most one. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "top₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "bot₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a

namespace Sites
variable (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card) (s : ℝ)


theorem top_positive (ha : 0 < a) (i : Fin p₀) : 0 < S.val ((top₀) i) :=
  (S.grade_sign _).1.mp (ha.trans_eq (contentLevelIndex_level _ _ i).symm)

theorem bottom_negative (ha : 0 < a) (j : Fin q₀) : S.val ((bot₀) j) < 0 :=
  (S.grade_sign _).2.mp ((contentNegativeLevelIndex_level _ _ j).trans_lt (neg_neg_of_pos ha))

/-- The ordering within a row comes from the original compact chamber. -/
def unitaryRows (ha : 0 < a)
    (ht : ∀ i, S.content ((top₀) i) = (B.block (B.topBlock i)).content - s)
    (hb : ∀ j, S.content ((bot₀) j) = (B.block (B.bottomBlock j)).content - s)
    (δ : ℝ)
    (h₁ : ∀ i, (S.radius ((top₀) i) : ℝ) / 2 = unitaryTopSite B.lowestWeight i + δ)
    (h₂ : ∀ j, (S.radius ((bot₀) j) : ℝ) / 2 = unitaryBottomSite B.lowestWeight j + δ) :
    Rows S B s where
  top := top₀
  bottom := bot₀
  plus := S.top_positive a ha
  minus := S.bottom_negative a ha
  shift := δ
  top_site := h₁
  bottom_site := h₂
  top_content := ht
  bottom_content := hb
  maximal_top i k hk h := by
    have hg := S.grade_close (S.top_positive a ha i).ne' hk.ne' h
    rw [contentLevelIndex_level S.unitaryGrade a i,abs_of_pos ha,abs_of_pos ((S.grade_sign _).1.mpr hk)] at hg
    exact (S.top_level a k).mpr hg.symm
  maximal_bottom j k hk h := by
    have hg := S.grade_close (S.bottom_negative a ha j).ne hk.ne h
    rw [contentNegativeLevelIndex_level S.unitaryGrade a j,abs_neg,abs_of_pos ha,
      abs_of_neg ((S.grade_sign _).2.mpr hk)] at hg
    exact (S.bottom_level a k).mpr (by linarith)

end Sites

end ClassicalFPP.SectionEight
