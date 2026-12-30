import AlgebraicFPP.Symplectic.SplitLevelOrder
import AlgebraicFPP.Symplectic.SplitRowSums

/-! The order of the two rows gives the signed multiplicity of each unitary block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "e" => contentLocalProductAxes s a ha
local notation "ι" => fun i : Fin m ↦ (e).symm (.inl i)
local notation "u" => fun i : Fin m ↦ compactFactorSigns p q i * t ((ι) i)
local notation "η" => contentLocalTwistedWeight s a μ
local notation "π₁" => contentLevelIndex (s) a
local notation "π₂" => contentNegativeLevelIndex (s) a
local notation "v" => Sum.elim (fun i : Fin p ↦ t ((π₁) i)) (fun i : Fin q ↦ -t ((π₂) i))

theorem oriented_row (j : Fin p ⊕ Fin q) :
    (u) (finSumFinEquiv j) = (v) j := by
  have he : (ι) (finSumFinEquiv j) = signedLevelIndex (s) a ha j :=
    contentLocalProductAxes_inl (s) a ha _
  change compactFactorSigns p q (finSumFinEquiv j) *
    t ((ι) (finSumFinEquiv j)) = _
  rw [he]
  cases j <;> simp [compactFactorSigns,compactFactorSignedLevel,
    signedLevelIndex_left,signedLevelIndex_right]

include hμ hm ho ha in
theorem row_lt (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight) (j k : Fin p ⊕ Fin q) :
    (v) j < (v) k ↔ Sum.elim d.topBlock d.bottomBlock j <
      Sum.elim d.topBlock d.bottomBlock k := by
  rw [← oriented_row μ F a ha,← oriented_row μ F a ha,
    block_lt μ hμ F hm ho a ha d hd hw]
  simp only [UnitaryBlockDatum.coordinateBlock,Equiv.symm_apply_apply]

include hμ hm ho ha in
theorem top_contribution (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight) (j : Fin p ⊕ Fin q) :
    (∑ i, (gradingSign ((v) j - t ((π₁) i)) : ℝ)) =
      d.noncompactShift false (Sum.elim d.topBlock d.bottomBlock j) :=
  sum_top_blocks d hd _ ((v) j) (fun i ↦ t ((π₁) i))
    (fun i ↦ row_lt μ hμ F hm ho a ha d hd hw (.inl i) j)
    (fun i ↦ row_lt μ hμ F hm ho a ha d hd hw j (.inl i))

include hμ hm ho ha in
theorem bottom_contribution (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight) (j : Fin p ⊕ Fin q) :
    (∑ i, (gradingSign ((v) j - -t ((π₂) i)) : ℝ)) =
      d.noncompactShift true (Sum.elim d.topBlock d.bottomBlock j) :=
  sum_bottom_blocks d hd _ ((v) j) (fun i ↦ -t ((π₂) i))
    (fun i ↦ row_lt μ hμ F hm ho a ha d hd hw (.inr i) j)
    (fun i ↦ row_lt μ hμ F hm ho a ha d hd hw j (.inr i))

end ClassicalFPP.SectionFour.LevelRefinement
