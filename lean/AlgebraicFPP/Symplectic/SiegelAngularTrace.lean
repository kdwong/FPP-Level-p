import AlgebraicFPP.Symplectic.SiegelAngularWeight

/-! The differential of the inducing character in the two matrix indexings. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.SiegelBlocks
open SectionFour

variable {p q : ℕ} {α : Weight p} {β : Weight q} {d : UnitaryBlockDatum p q} 
  (hd : d.IsValid) (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) (-((p+q+1 : ℕ) : ℤ)))


open Rows SymplecticSum PolarRestriction



local notation "Idx" => Fin p ⊕ Fin q

theorem supported_on_rows (A : Matrix Idx Idx ℂ)
    (a : Matrix (Fin p) (Fin p) ℂ) (b : Matrix (Fin q) (Fin q) ℂ)
    (h : A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      unitaryBlockDiagonal a b) :
    ∀ i j, Rows.side i ≠ Rows.side j → A i j = 0 := by
  have he : A = Matrix.fromBlocks a 0 0 b := by
    ext i j
    have h' := congrArg (fun M ↦ M (finSumFinEquiv i) (finSumFinEquiv j)) h
    simpa only [unitaryBlockDiagonal,Matrix.submatrix_apply,Equiv.symm_apply_apply] using h'
  rw [he]
  rintro (i|i) (j|j) hn
  · exact (hn rfl).elim
  · rfl
  · rfl
  · exact (hn rfl).elim

include hd hw in
theorem angular_trace (A : Matrix Idx Idx ℂ) :
    d.angularTrace 0 (A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      weightedTrace (Rows.compactWeight α β) A := by
  change (∑ i : Fin (p+q), ((d.angularWeight (finSumFinEquiv.symm i) : ℂ) - ((0 : ℝ) : ℂ)) *
      A (finSumFinEquiv.symm i) (finSumFinEquiv.symm i)) =
    ∑ j, Rows.compactWeight α β j * A j j
  simp only [Complex.ofReal_zero,sub_zero,angular_weight hd hw]
  exact Equiv.sum_comp (finSumFinEquiv : (Idx) ≃ Fin (p+q)).symm
    (fun i ↦ (d.angularWeight i : ℂ) * A i i)

end ClassicalFPP.SectionFive.SiegelBlocks
