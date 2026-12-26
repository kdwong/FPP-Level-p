import ClassicalFPP.SymplecticCutoffAssembly
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin

/-! The coordinate partition belonging to a zero-one grading. -/

noncomputable section

namespace ClassicalFPP

/-- The zero and nonzero coordinate sets give the prescribed partition
for every finite zero-one grading, including the empty sets. -/
theorem exists_zeroOneCoordinatePartition {I : Type*} [Fintype I]
    (a : I → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    ∃ z n : ℕ, ∃ e : I ≃ Fin z ⊕ Fin n, symplecticCutoffUnsignedCoordinates e = a := by
  classical
  let e : I ≃ Fin (Fintype.card {i // a i = 0}) ⊕ Fin (Fintype.card {i // a i ≠ 0}) :=
    (Equiv.sumCompl (fun i ↦ a i = 0)).symm.trans
      (Equiv.sumCongr (Fintype.equivFin {i // a i = 0}) (Fintype.equivFin {i // a i ≠ 0}))
  refine ⟨_, _, e, ?_⟩
  funext i
  by_cases hi : a i = 0
  · simp [symplecticCutoffUnsignedCoordinates, e, Equiv.sumCompl_symm_apply_of_pos hi, hi]
  · have hi' := (ha i).resolve_left hi
    simp [symplecticCutoffUnsignedCoordinates, e, Equiv.sumCompl_symm_apply_of_neg hi, hi']

end ClassicalFPP
