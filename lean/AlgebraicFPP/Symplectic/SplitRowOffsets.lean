import AlgebraicFPP.Symplectic.SplitRowChanges
import ClassicalFPP.SectionFourContentLevelRhoCoefficient

/-! The difference of the two content offsets is the block value of the half-sum of the relative radical. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

open private positive_of_oddMonotone from
  ClassicalFPP.SectionFourContentLevelBlockContents

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "η" => contentLocalTwistedWeight s a μ
local notation "π₁" => contentLevelIndex (s) a
local notation "π₂" => contentNegativeLevelIndex (s) a
local notation "v" => Sum.elim (fun i : Fin p ↦ t ((π₁) i)) (fun i : Fin q ↦ -t ((π₂) i))

include ho ha in
theorem row_pos (j : Fin p ⊕ Fin q) : 0 < (v) j := by
  apply positive_of_oddMonotone (collapse a) (collapse_monotone a) (collapse_odd a)
  have he (k : Fin n) : collapse a (t k) = s k := restore ha ho (c k)
  cases j with
  | inl i =>
    change 0 < collapse a (t ((π₁) i))
    rwa [he,contentLevelIndex_level (s) a i]
  | inr i =>
    change 0 < collapse a (-t ((π₂) i))
    rwa [collapse_odd,he,contentNegativeLevelIndex_level (s) a i,neg_neg]

include hμ hm ho ha in
theorem delta_relative (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight) (j : Fin p ⊕ Fin q) :
    contentLevelDelta (s) a - contentLevelDelta (t) ((v) j) =
      d.rhoRadical (Sum.elim d.topBlock d.bottomBlock j) := by
  have hp := row_pos μ F ho a ha j
  cases j with
  | inl i =>
    have h₁ := contentLevel_radical_half_positive (s) a ha ((π₁) i)
      (contentLevelIndex_level (s) a i)
    have h₂ := contentLevel_radical_half_positive (t) ((v) (.inl i)) hp ((π₁) i) rfl
    obtain ⟨h₃,h₄⟩ := top_changes μ hμ F hm ho a ha d hd hw i
    have h₅ := half_sum_blocks d (d.topBlock i)
    simp only [compactSum,Int.cast_sub,Int.cast_add,Sum.elim_inl] at h₁ h₂ h₃ h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅]
  | inr i =>
    have h₁ := contentLevel_radical_half_negative (s) a ha ((π₂) i)
      (contentNegativeLevelIndex_level (s) a i)
    have h₂ := contentLevel_radical_half_negative (t) ((v) (.inr i)) hp ((π₂) i)
      (by simp)
    obtain ⟨h₃,h₄⟩ := bottom_changes μ hμ F hm ho a ha d hd hw i
    have h₅ := half_sum_blocks d (d.bottomBlock i)
    simp only [compactSum,Int.cast_sub,Int.cast_add,Sum.elim_inr] at h₁ h₂ h₃ h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅]

end ClassicalFPP.SectionFour.LevelRefinement
