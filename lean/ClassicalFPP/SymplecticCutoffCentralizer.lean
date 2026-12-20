import ClassicalFPP.SymplecticProductEmbedding
import ClassicalFPP.SymplecticBlockDiagonal
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! The zero symplectic factor and the general-linear factor of a cutoff centralizer. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {Z N S : Type*} [Fintype Z] [DecidableEq Z] [Fintype N] [DecidableEq N]
  [CommRing S] [Algebra ℝ S]

local notation "E" => SectionFive.quaternionicCompactBlockCoordinatesRing Z N S
local notation "Idx" => (Z ⊕ N) ⊕ (Z ⊕ N)

/-- The real signed coordinates of the grading zero on the retained
symplectic axes and one on the exterior positive axes. -/
def symplecticCutoffCoordinates : Idx → ℝ :=
  Sum.elim (Sum.elim (fun _ : Z ↦ 0) (fun _ : N ↦ 1))
    (Sum.elim (fun _ : Z ↦ 0) (fun _ : N ↦ -1))

/-- Over every real algebra, the centralizer of the cutoff in the
symplectic group consists exactly of an arbitrary zero-block symplectic
matrix and a general-linear matrix on the exterior positive axes. -/
theorem symplectic_cutoff_centralizer_decomposition
    (M : Matrix Idx Idx S) (hM : M ∈ Matrix.symplecticGroup (Z ⊕ N) S)
    (hcomm : Commute M (Matrix.diagonal (fun i ↦
      algebraMap ℝ S (symplecticCutoffCoordinates (Z := Z) (N := N) i)))) :
    ∃ A : Matrix.symplecticGroup Z S, ∃ g : Matrix.GeneralLinearGroup N S,
      M = (E).symm (Matrix.fromBlocks A.val 0 0
        (Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose)) := by
  have hs := (SectionFour.commute_realDiagonal_iff_support
    (symplecticCutoffCoordinates (Z := Z) (N := N)) M).mp hcomm
  have h₁₂ : (E M).toBlocks₁₂ = 0 := by
    ext (i | i) (j | j) <;>
      exact hs _ _ (by norm_num [symplecticCutoffCoordinates])
  have h₂₁ : (E M).toBlocks₂₁ = 0 := by
    ext (i | i) (j | j) <;>
      exact hs _ _ (by norm_num [symplecticCutoffCoordinates])
  have hb : E M = Matrix.fromBlocks (E M).toBlocks₁₁ 0 0 (E M).toBlocks₂₂ := by
    rw [← h₁₂, ← h₂₁, Matrix.fromBlocks_toBlocks]
  have hparts : (E M).toBlocks₁₁ ∈ Matrix.symplecticGroup Z S ∧
      (E M).toBlocks₂₂ ∈ Matrix.symplecticGroup N S := by
    apply (symplectic_directSum_mem_iff _ _).mp
    rw [← hb, (E).symm_apply_apply]
    exact hM
  let B := (E M).toBlocks₂₂
  have hB₁₂ : B.toBlocks₁₂ = 0 := by
    ext i j
    exact hs _ _ (by norm_num [symplecticCutoffCoordinates])
  have hB₂₁ : B.toBlocks₂₁ = 0 := by
    ext i j
    exact hs _ _ (by norm_num [symplecticCutoffCoordinates])
  have hB : B = Matrix.fromBlocks B.toBlocks₁₁ 0 0 B.toBlocks₂₂ := by
    exact (Matrix.fromBlocks_toBlocks B).symm.trans (by rw [hB₁₂, hB₂₁])
  let g := Matrix.GeneralLinearGroup.mk'' B.toBlocks₁₁
    ((Matrix.isUnit_iff_isUnit_det _).mp (symplectic_block_upper_isUnit B hparts.2 hB))
  have hBg : B = Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose := by
    calc
      B = Matrix.fromBlocks B.toBlocks₁₁ 0 0 B.toBlocks₂₂ := hB
      _ = _ := by
        rw [symplectic_block_lower_eq_inverse_transpose B hparts.2 hB]
        rfl
  refine ⟨⟨(E M).toBlocks₁₁, hparts.1⟩, g, ?_⟩
  apply (E).injective
  rw [(E).apply_symm_apply]
  change E M = Matrix.fromBlocks (E M).toBlocks₁₁ 0 0 _
  exact hb.trans (congrArg (fun C ↦ Matrix.fromBlocks (E M).toBlocks₁₁ 0 0 C) hBg)

end ClassicalFPP
