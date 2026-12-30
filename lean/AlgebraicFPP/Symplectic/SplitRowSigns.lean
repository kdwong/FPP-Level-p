import AlgebraicFPP.Symplectic.SplitRowOffsets
import AlgebraicFPP.UnitaryAngularWeight

/-! Signs of the restricted real parameter and of the inducing compact weight. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

open RealFineSupport
open private positive_of_oddMonotone from
  ClassicalFPP.SectionFourContentLevelBlockContents

private theorem left_sign (p q : ℕ) (i : Fin p) :
    compactFactorSigns p q (finSumFinEquiv (.inl i : Fin p ⊕ Fin q)) = 1 := by
  simp [compactFactorSigns,compactFactorSignedLevel]

private theorem right_sign (p q : ℕ) (i : Fin q) :
    compactFactorSigns p q (finSumFinEquiv (.inr i : Fin p ⊕ Fin q)) = -1 := by
  simp [compactFactorSigns,compactFactorSignedLevel]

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
local notation "ε" => fun j : Fin p ⊕ Fin q ↦ compactFactorSigns p q (finSumFinEquiv j)
local notation "σ" => signedLevelIndex (s) a ha

include hm ho in
theorem signed_scalar (w : Fin n → ℝ) (j : Fin p ⊕ Fin q) :
    (ε) j * w ((σ) j) = (signedPair (c) w ((σ) j)).2 := by
  cases j with
  | inl i =>
    have hp : 0 < c ((π₁) i) := positive_of_oddMonotone F hm ho
      (lt_of_lt_of_eq ha (contentLevelIndex_level (s) a i).symm)
    simp only [signedLevelIndex_left,left_sign,signedPair,if_pos hp,one_mul]
  | inr i =>
    have hp : 0 < -c ((π₂) i) := positive_of_oddMonotone F hm ho
      (by rw [ho]
          exact neg_pos.mpr (lt_of_eq_of_lt (contentNegativeLevelIndex_level (s) a i)
            (neg_lt_zero.mpr ha)))
    simp only [signedLevelIndex_right,right_sign,signedPair,
      if_neg (neg_pos.mp hp).not_gt,neg_one_mul]

include ho in
theorem row_grade (j : Fin p ⊕ Fin q) :
    |t ((σ) j)| = (v) j ∧ (ε) j * (gradingSign (t ((σ) j)) : ℝ) = 1 := by
  have hp := row_pos μ F ho a ha j
  cases j with
  | inl i =>
    change 0 < t ((π₁) i) at hp
    constructor <;> simp only [signedLevelIndex_left,left_sign,Sum.elim_inl,abs_of_pos hp,
      gradingSign_of_pos hp,Int.cast_one,one_mul]
  | inr i =>
    change 0 < -t ((π₂) i) at hp
    constructor <;> simp only [signedLevelIndex_right,right_sign,Sum.elim_inr,abs_of_neg (neg_pos.mp hp),
      gradingSign_of_neg (neg_pos.mp hp),Int.cast_neg,Int.cast_one,neg_mul_neg,one_mul]

include hμ hm ho in
theorem angular_row (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight) (j : Fin p ⊕ Fin q) :
    (ε) j * ((μ ((σ) j) : ℝ) - (symplecticRadicalWeightCoefficient (t) ((σ) j) : ℝ)) =
      d.angularWeight j - ((n + 1 : ℕ) : ℝ) := by
  cases j with
  | inl i =>
    have hs := (top_changes μ hμ F hm ho a ha d hd hw i).2
    have hh := d.angularWeight_top i
    rw [← hw] at hh
    simp only [signedLevelIndex_left,left_sign,one_mul,contentLocalTwistedWeight,
      Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one]
      at hs hh ⊢
    linarith only [hs,hh]
  | inr i =>
    have hs := (bottom_changes μ hμ F hm ho a ha d hd hw i).2
    have hh := d.angularWeight_bottom i
    rw [← hw] at hh
    simp only [signedLevelIndex_right,right_sign,neg_one_mul,contentLocalTwistedWeight,
      Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_one,
      Nat.cast_add,Nat.cast_one] at hs hh ⊢
    linarith only [hs,hh]

end ClassicalFPP.SectionFour.LevelRefinement
