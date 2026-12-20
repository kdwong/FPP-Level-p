import ClassicalFPP.SectionFourCentralOrdinaryCompactAxisBlocks

/-! A matrix supported on the fibers of a map is block diagonal. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {I B R : Type*} [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Zero R]

/-- Reindexing by the fibers of `f` realizes every matrix supported on
those fibers as the block diagonal matrix of its restrictions. -/
theorem matrix_reindex_eq_blockDiagonal_of_fiber_support
    (f : I → B) (X : Matrix I I R)
    (hX : ∀ i j, f i ≠ f j → X i j = 0) :
    let e := (Equiv.sigmaFiberEquiv f).symm
    Matrix.reindex e e X =
      Matrix.blockDiagonal' (Matrix.blockDiag' (Matrix.reindex e e X)) := by
  let e := (Equiv.sigmaFiberEquiv f).symm
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases hbc : b = c
  · subst c
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hbc]
    rw [Matrix.reindex_apply]
    apply hX
    change f i.val ≠ f j.val
    simpa only [i.property, j.property] using hbc

end ClassicalFPP.SectionFour
