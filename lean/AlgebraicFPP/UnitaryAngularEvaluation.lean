import AlgebraicFPP.UnitaryBlockWeights

/-! Identification of the compact weight of the angular character. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- In the defining order, the diagonal restriction of the angular
differential has the two constant rows specified on each block. -/
theorem angular_eval (hd : d.IsValid) (x : Fin (p+q) → ℂ) :
    d.angularTrace 0 (Matrix.diagonal x) = d.blockWeightEval hd d.angularRow x := by
  let f (i : Fin (p+q)) := (d.angularWeight (finSumFinEquiv.symm i) : ℂ) * x i
  let U (i : Fin p) := f (finSumFinEquiv (.inl i))
  let V (j : Fin q) := f (finSumFinEquiv (.inr j))
  have he : d.angularTrace 0 (Matrix.diagonal x) = ∑ i, f i := by
    simp [angularTrace,PolarRestriction.weightedTrace,Matrix.diagonal_apply_eq,f]
  rw [he,← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)) f,
    Fintype.sum_sum_type,blockWeightEval,Finset.sum_add_distrib]
  change (∑ i, U i) + (∑ j, V j) = _
  rw [← sum_rowAxis d.topBlock (fun k ↦ (d.block k).topSize) hd.2.2.1 U,
    ← sum_rowAxis d.bottomBlock (fun k ↦ (d.block k).bottomSize) hd.2.2.2.1 V]
  simp only [U,V,f,Equiv.symm_apply_apply,angularWeight,Sum.elim_inl,Sum.elim_inr,
    rowAxis_block,angularRow]

end UnitaryBlockDatum

end ClassicalFPP
