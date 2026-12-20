import ClassicalFPP.SectionFourContentLevelSiteContent
import ClassicalFPP.SectionFourUnitaryBlockContent

/-! The exact block contents for an arbitrary chosen signed pair of fibres. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

private theorem eq_of_eq_max_pos {x y : ℝ} (h : x = max 0 y) (hx : 0 < x) : x = y := by
  have hy : 0 < y := by
    rw [h] at hx
    exact (lt_max_iff.mp hx).resolve_left (lt_irrefl 0)
  exact h.trans (max_eq_right hy.le)

private theorem positive_of_oddMonotone (F : ℝ → ℝ) (hmono : Monotone F)
    (hodd : ∀ x, F (-x) = -F x) {x : ℝ} (hx : 0 < F x) : 0 < x := by
  have hzero : F 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  by_contra hn
  have hm := hmono (le_of_not_gt hn)
  rw [hzero] at hm
  linarith

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card

variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (F ∘ signedContent μ) a).card
    (contentLevelIndexSet (F ∘ signedContent μ) (-a)).card)
  (hd : d.IsValid)
  (hlocal : contentLocalTwistedWeight (F ∘ signedContent μ) a μ = d.lowestWeight)
include hμ hmono hodd ha hd hlocal

/-- Every top-row block content equals the original positive content
plus the central translation including all exterior axes. -/
theorem contentLevelBlockContent_top_eq (i : Fin p) :
    (d.block (d.topBlock i)).content - contentLevelDelta s a =
      c (contentLevelIndex s a i) := by
  have h := contentLevel_top_unitarySiteContent μ hμ F hmono hodd a ha i
  rw [hlocal, unitaryDatum_topSite_content d hd i] at h
  have hp : 0 < c (contentLevelIndex s a i) :=
    positive_of_oddMonotone F hmono hodd
      (by change 0 < s _; rw [contentLevelIndex_level s a i]; exact ha)
  have he := eq_of_eq_max_pos h hp
  unfold contentLevelDelta
  linarith only [he]

/-- Every bottom-row block content has the contragredient original
content and the same central translation. -/
theorem contentLevelBlockContent_bottom_eq (i : Fin q) :
    (d.block (d.bottomBlock i)).content - contentLevelDelta s a =
      -c (contentNegativeLevelIndex s a i) := by
  have h := contentLevel_bottom_unitarySiteContent μ hμ F hmono hodd a ha i
  rw [hlocal, unitaryDatum_bottomSite_content d hd i] at h
  have hp : 0 < -c (contentNegativeLevelIndex s a i) :=
    positive_of_oddMonotone F hmono hodd
      (by rw [hodd]; change 0 < -s _; rw [contentNegativeLevelIndex_level s a i]; linarith)
  have he := eq_of_eq_max_pos h hp
  unfold contentLevelDelta
  linarith only [he]

end ClassicalFPP.SectionFour
