import AlgebraicFPP.Symplectic.SplitIntervalGrade
import AlgebraicFPP.Symplectic.SplitBlockDatum
import ClassicalFPP.SectionFourContentLevelProductAxes
import ClassicalFPP.SectionFourOriginalEigenCoordinates
import ClassicalFPP.UnitaryBlockInduction

/-! On the chosen two rows, the refined adjoint grading orders the
coordinates exactly as the labelled unitary blocks. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 630000

namespace ClassicalFPP.SectionFour.LevelRefinement

open private positive_of_oddMonotone from
  ClassicalFPP.SectionFourContentLevelBlockContents

private theorem oriented {F : ℝ → ℝ} {a x ε : ℝ}
    (hm : Monotone F) (ho : ∀ z, F (-z) = -F z) (ha : 0 < a)
    (he : ε * ε = 1) (hx : F x = a * ε) :
    F |x| = a ∧ ε * refineLevel F a x = refineLevel F a |x| := by
  rcases mul_eq_zero.mp (show (ε-1)*(ε+1) = 0 by nlinarith) with h | h
  · rw [sub_eq_zero.mp h, mul_one] at hx
    have hp := positive_of_oddMonotone F hm ho (by rw [hx]; exact ha : 0 < F x)
    rw [abs_of_pos hp,sub_eq_zero.mp h,one_mul]
    exact ⟨hx,rfl⟩
  have he' : ε = -1 := by linarith
  have hn : F (-x) = a := by rw [ho,hx,he']; ring
  have hp := positive_of_oddMonotone F hm ho (by rw [hn]; exact ha : 0 < F (-x))
  rw [abs_of_neg (neg_pos.mp hp),he',neg_one_mul,odd ho]
  exact ⟨hn,rfl⟩

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "e" => contentLocalProductAxes s a ha
local notation "ι" => fun i : Fin m ↦ (e).symm (.inl i)
local notation "u" => fun i : Fin m ↦ compactFactorSigns p q i * t ((ι) i)
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a

include hm ho in
theorem level_orientation (i : Fin m) :
    F |c ((ι) i)| = a ∧ (u) i = refineLevel F a |c ((ι) i)| := by
  apply oriented hm ho ha (compactFactorSigns_square p q i)
  exact (congrFun (contentLocalProductAxes_factor_grading (s) a ha) i).trans
    (compactFactorSignedLevel_eq_mul_sign p q a i)

include hμ hm ho in
theorem block_content (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (h : (η) = d.lowestWeight) (i : Fin m) :
    (d.block (d.coordinateBlock i)).content = |c ((ι) i)| + (t₀) := by
  have he : signedLevelIndex (s) a ha (finSumFinEquiv.symm i) = (ι) i := by
    rw [show (ι) i = (contentLocalFactorAxes (s) a ha i).val from
      contentLocalProductAxes_inl (s) a ha i]
    change (contentLocalFactorAxes (s) a ha (finSumFinEquiv (finSumFinEquiv.symm i))).val = _
    rw [Equiv.apply_symm_apply]
  have hh := signed_level_content μ hμ F hm ho a ha d hd h (finSumFinEquiv.symm i)
  rw [he] at hh
  exact hh

include hμ hm ho in
theorem block_lt (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (h : (η) = d.lowestWeight) (i k : Fin m) :
    (u) i < (u) k ↔ d.coordinateBlock i < d.coordinateBlock k := by
  have hi := level_orientation μ F hm ho a ha i
  have hk := level_orientation μ F hm ho a ha k
  rw [hi.2,hk.2,strict_on_level ha hm ho hi.1 hk.1,← hd.2.1.lt_iff_lt]
  change _ ↔ (d.block (d.coordinateBlock i)).content < (d.block (d.coordinateBlock k)).content
  rw [block_content μ hμ F hm ho a ha d hd h,block_content μ hμ F hm ho a ha d hd h]
  constructor <;> intro hh <;> linarith

end ClassicalFPP.SectionFour.LevelRefinement
