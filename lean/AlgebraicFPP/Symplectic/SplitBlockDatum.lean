import AlgebraicFPP.Symplectic.SplitSignedRestriction
import AlgebraicFPP.Symplectic.TranslatedBlockRows
import ClassicalFPP.SectionFourContentLevelBlockContents
import ClassicalFPP.SectionFourContentLevelUnitaryRealization

/-! The labelled unitary datum of a positive coarsened level.
The original signed axis of every split slot is retained. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000

namespace ClassicalFPP.SectionFour
open SectionSix RealFineSupport

open private positive_of_oddMonotone from
  ClassicalFPP.SectionFourContentLevelBlockContents

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "e" => signedLevelIndex s a ha
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a

include hμ hm ho in
theorem signed_level_content (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (h : (η) = d.lowestWeight) (i : Fin p ⊕ Fin q) :
    d.rowContent i = |c ((e) i)| + (t₀) := by
  cases i with
  | inl i =>
    rw [signedLevelIndex_left]
    have hp : 0 < c (contentLevelIndex s a i) := positive_of_oddMonotone F hm ho
      (lt_of_lt_of_eq ha (contentLevelIndex_level (s) a i).symm)
    rw [abs_of_pos hp]
    exact sub_eq_iff_eq_add.mp
      (contentLevelBlockContent_top_eq μ hμ F hm ho a ha d hd h i)
  | inr i =>
    rw [signedLevelIndex_right]
    have hp : 0 < -c (contentNegativeLevelIndex s a i) := positive_of_oddMonotone F hm ho
      (by rw [ho]
          exact neg_pos.mpr (lt_of_eq_of_lt (contentNegativeLevelIndex_level (s) a i)
            (neg_lt_zero.mpr ha)))
    rw [abs_of_neg (neg_pos.mp hp)]
    exact sub_eq_iff_eq_add.mp
      (contentLevelBlockContent_bottom_eq μ hμ F hm ho a ha d hd h i)

include hμ hm ho in
theorem signed_level_datum (v : Fin n → ℝ)
    (hs : SymmetricDifferences (fun i ↦ |c i|) (signedExcess c v)) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ (η) = d.lowestWeight ∧
      d.LabelledCharacter (fun j ↦ (signedPair c v ((e) j)).2 + (t₀)) :=
  UnitaryWeight.labelled_of_translated_rows (η)
    (contentLocalTwistedWeight_dominantIntegral s a ha μ hμ)
    (fun j ↦ |c ((e) j)|) (fun j ↦ (signedPair c v ((e) j)).2) (t₀)
    (fun j ↦ (signed_level_positive c F hm ho a ha j).ne')
    (signed_level_content μ hμ F hm ho a ha) (signed_level_symmetry c F hm ho a ha v hs)

end ClassicalFPP.SectionFour
