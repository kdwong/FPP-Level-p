import AlgebraicFPP.Symplectic.SplitRowOrder
import AlgebraicFPP.Symplectic.SplitRelativeSigns

/-! Variation of the compact and noncompact half-sums on a refined content level. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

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

include hμ hm ho ha in
theorem top_changes (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight) (i : Fin p) :
    ((compactSum (t) ((π₁) i) - compactSum (s) ((π₁) i) : ℤ) : ℝ) =
      d.noncompactShift false (d.topBlock i) ∧
    ((symplecticRadicalWeightCoefficient (t) ((π₁) i) -
      symplecticRadicalWeightCoefficient (s) ((π₁) i) : ℤ) : ℝ) =
      d.noncompactShift true (d.topBlock i) := by
  have he (k : Fin n) : collapse a (t k) = s k := restore ha ho (c k)
  have hi := contentLevelIndex_level (s) a i
  constructor
  · rw [compact_change (s) (t) _ (collapse_monotone a) he,hi,sum_top]
    exact top_contribution μ hμ F hm ho a ha d hd hw (.inl i)
  rw [noncompact_change (s) (t) _ (collapse_monotone a) (collapse_odd a) he ((π₁) i)
    (by rw [hi]; exact ha.ne'),hi,sum_bottom]
  simpa only [Sum.elim_inl,sub_neg_eq_add] using
    bottom_contribution μ hμ F hm ho a ha d hd hw (.inl i)

private theorem flip_difference (x y : ℝ) :
    (gradingSign (x - y) : ℝ) = -(gradingSign (-x - -y) : ℝ) := by
  rw [← Int.cast_neg,← reverse_sign,show -(-x - -y) = x - y by ring]

private theorem flip_sum (x y : ℝ) :
    (gradingSign (x + y) : ℝ) = -(gradingSign (-x - y) : ℝ) := by
  rw [← Int.cast_neg,← reverse_sign,show -(-x - y) = x + y by ring]

include hμ hm ho ha in
theorem bottom_changes (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight) (i : Fin q) :
    ((compactSum (t) ((π₂) i) - compactSum (s) ((π₂) i) : ℤ) : ℝ) =
      -d.noncompactShift true (d.bottomBlock i) ∧
    ((symplecticRadicalWeightCoefficient (t) ((π₂) i) -
      symplecticRadicalWeightCoefficient (s) ((π₂) i) : ℤ) : ℝ) =
      -d.noncompactShift false (d.bottomBlock i) := by
  have he (k : Fin n) : collapse a (t k) = s k := restore ha ho (c k)
  have hi := contentNegativeLevelIndex_level (s) a i
  constructor
  · rw [compact_change (s) (t) _ (collapse_monotone a) he,hi,sum_bottom]
    refine Eq.trans ?_ (congrArg Neg.neg (bottom_contribution μ hμ F hm ho a ha d hd hw (.inr i)))
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ flip_difference _ _
  rw [noncompact_change (s) (t) _ (collapse_monotone a) (collapse_odd a) he ((π₂) i)
    (by rw [hi]; exact neg_ne_zero.mpr ha.ne'),hi,neg_neg,sum_top]
  refine Eq.trans ?_ (congrArg Neg.neg (top_contribution μ hμ F hm ho a ha d hd hw (.inr i)))
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ flip_sum _ _

end ClassicalFPP.SectionFour.LevelRefinement
