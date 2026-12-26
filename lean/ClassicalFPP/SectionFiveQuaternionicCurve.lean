import ClassicalFPP.SectionFiveQuaternionicMultiplier

/-! The multiplier derivative for an arbitrary curve through the identity. -/

noncomputable section
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

theorem quaternionicWeightOneMultiplier_differentiableAt_one (x : ℝ) (d : ℕ) (w : ℍ) :
    DifferentiableAt ℝ (fun a ↦ quaternionicWeightOneMultiplier x d a w) 1 := by
  have hn : DifferentiableAt ℝ (Quaternion.normSq : ℍ → ℝ) 1 := by
    change DifferentiableAt ℝ (fun a : ℍ ↦ Quaternion.normSq a) 1
    simpa only [Quaternion.normSq_eq_norm_mul_self, pow_two, id_eq] using!
      (differentiableAt_id (𝕜 := ℝ) (x := (1 : ℍ))).norm_sq (𝕜 := ℝ)
  exact
    (hn.rpow_const (p := -x - (d : ℝ)) (Or.inl (by simp))).smul
      ((hasFDerivAt_inv' (𝕜 := ℝ) (show (1 : ℍ) ≠ 0 from one_ne_zero)).differentiableAt.mul_const w)

theorem quaternionicWeightOneMultiplier_curve (x : ℝ) (d : ℕ) (Q w : ℍ)
    {q : ℝ → ℍ} (hq : HasDerivAt q (-Q) 0) (h0 : q 0 = 1) :
    HasDerivAt (fun t ↦ quaternionicWeightOneMultiplier x d (q t) w)
      ((((x + d + 1) • Q) + (x + d) • star Q) * w) 0 := by
  let f : ℍ → ℍ := fun a ↦ quaternionicWeightOneMultiplier x d a w
  have hf : DifferentiableAt ℝ f 1 := quaternionicWeightOneMultiplier_differentiableAt_one x d w
  have hl : HasDerivAt (fun t ↦ f (quaternionicEndLine Q t))
      (fderiv ℝ f 1 (-Q)) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f 1) (quaternionicEndLine Q 0) := by
      simpa [quaternionicEndLine] using! hf.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 (quaternionicEndLine_hasDerivAt Q)
  have hd := hl.unique (quaternionicWeightOneMultiplier_hasDerivAt x d Q w)
  have hf0 : HasFDerivAt f (fderiv ℝ f 1) (q 0) := by rw [h0]; exact hf.hasFDerivAt
  simpa only [hd] using! hf0.comp_hasDerivAt 0 hq

end ClassicalFPP.SectionFive
