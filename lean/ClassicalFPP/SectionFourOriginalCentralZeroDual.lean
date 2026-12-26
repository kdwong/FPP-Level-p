import ClassicalFPP.SectionFourCentralDuality
import ClassicalFPP.SectionFourOriginalCentralZeroPositions
import ClassicalFPP.SectionFourZeroFibreDuality

/-! The dual orientation of the original central zero-content weight. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- The central zero-content row of the dual original weight has the
same canonical sign-line form as in the displayed orientation. -/
theorem original_dual_central_zero_fibre_canonical_line_weight {n s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = centralRank μ) (hmove : 0 < j + b)
    (hform : ∀ i, dualWeight (centralWeight μ) i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    let r := (contentLevelIndexSet (signedContent (dualWeight μ)) 0).card
    j ≤ r ∧ zeroContentFibreWeight (dualWeight μ) = centralLineWeight r j := by
  have hlen' : 2 * s + j + b = centralRank (dualWeight μ) := by
    rw [dualWeight_centralRank]
    exact hlen
  exact original_central_zero_fibre_canonical_line_weight
    (dualWeight μ) (dualWeight_antitone μ hμ) hlen' hmove
      (dualWeight_original_central_normal_form μ hform)

/-- In the second orientation, the zero-content row of the prescribed
original weight is the dual sign-line row `(0^b,(-1)^j)`. -/
theorem original_central_zero_fibre_dual_line_weight {n s j b : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = centralRank μ) (hmove : 0 < j + b)
    (hform : ∀ i, dualWeight (centralWeight μ) i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    let r := (contentLevelIndexSet (signedContent μ) 0).card
    r = j + b ∧ ∀ i : Fin r,
      zeroContentFibreWeight μ i = if i.val < b then 0 else -1 := by
  dsimp only
  let r := (contentLevelIndexSet (signedContent μ) 0).card
  let rd := (contentLevelIndexSet (signedContent (dualWeight μ)) 0).card
  have hr : rd = r := dualWeight_zeroContentRank μ
  have hlen' : 2 * s + j + b = centralRank (dualWeight μ) := by
    rw [dualWeight_centralRank]
    exact hlen
  have hform' := dualWeight_original_central_normal_form μ hform
  have hcardd := (original_central_zero_content_counts
    (dualWeight μ) (dualWeight_antitone μ hμ) hlen' hmove hform').2.2
  have hcard : r = j + b := by omega
  have hrow := (original_dual_central_zero_fibre_canonical_line_weight
    μ hμ hlen hmove hform).2
  refine ⟨hcard, fun i ↦ ?_⟩
  let k : Fin rd := Fin.cast hr.symm i.rev
  have hkv : k.val = r - (i.val + 1) := by
    simp only [k, Fin.val_cast, Fin.val_rev]
  have hki : Fin.cast hr k.rev = i := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_rev]
    have hiv := i.isLt
    omega
  have hdual := dualWeight_zeroContentFibreWeight μ hμ k
  rw [hki] at hdual
  have hline := congrFun hrow k
  rw [hline] at hdual
  change (if k.val < j then (1 : ℤ) else 0) = -zeroContentFibreWeight μ i at hdual
  split_ifs <;> omega

end ClassicalFPP.SectionFour
