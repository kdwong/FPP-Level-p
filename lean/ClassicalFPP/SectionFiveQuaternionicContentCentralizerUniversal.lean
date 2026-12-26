import ClassicalFPP.SectionFiveQuaternionicContentCentralizerBlocks
import ClassicalFPP.SectionFourCompactLeviLevelPolynomial
import ClassicalFPP.SymplecticBlockDiagonal

/-! The universal matrix of the actual compact content centralizer. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "K" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)

/-- The defining matrix after restriction to the compact content-centralizer quotient. -/
def quaternionicContentLeviUniversalMatrix
    (α : Weight p) (β : Weight q) :
    Matrix Idx Idx (quaternionicContentCompactLeviCoordinateAlgebra α β) :=
  (quaternionicCompactProductMatrix p q).map
    (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom

theorem quaternionicContentLeviUniversalMatrix_symplectic
    (α : Weight p) (β : Weight q) :
    quaternionicContentLeviUniversalMatrix α β ∈
      Matrix.symplecticGroup (Fin p ⊕ Fin q)
        (quaternionicContentCompactLeviCoordinateAlgebra α β) :=
  quaternionicCompactProductMatrix_symplectic p q
    (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom

private theorem contentLeviRestriction_zero_of_mem
    (α : Weight p) (β : Weight q) {x : K}
    (hx : x ∈ (quaternionicContentCentralizerHopfIdeal α β).toIdeal) :
    (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom x = 0 := by
  have hker : RingHom.ker
      (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom.toRingHom =
      (quaternionicContentCentralizerHopfIdeal α β).toIdeal :=
    CommHopfAlgCat.mkQuotient_ker (CommHopfAlgCat.of ℂ K)
      (quaternionicContentCentralizerHopfIdeal α β)
  rw [← hker] at hx
  exact hx

theorem quaternionicContentLeviUniversalMatrix_off_eigenspace
    (α : Weight p) (β : Weight q) (i j : Idx)
    (hij : SectionFour.nativeSignedDiagonal
      (fun k : Fin p ⊕ Fin q ↦ (quaternionicContentCoordinates α β k : ℂ)) i ≠
      SectionFour.nativeSignedDiagonal
        (fun k : Fin p ⊕ Fin q ↦ (quaternionicContentCoordinates α β k : ℂ)) j) :
    quaternionicContentLeviUniversalMatrix α β i j = 0 := by
  change (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom
    ((quaternionicCompactProductMatrix p q) i j) = 0
  exact contentLeviRestriction_zero_of_mem α β
    (quaternionicContentCentralizer_mem_entry_of_ne α β i j hij)

theorem quaternionicContentLeviUniversalMatrix_cross_halves
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i j : Fin p ⊕ Fin q) :
    quaternionicContentLeviUniversalMatrix α β (.inl i) (.inr j) = 0 := by
  change (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom
    ((quaternionicCompactProductMatrix p q) (.inl i) (.inr j)) = 0
  exact contentLeviRestriction_zero_of_mem α β
    (quaternionicContentCentralizer_mem_cross_halves α β hα hβ i j)

theorem quaternionicContentLeviUniversalMatrix_cross_halves_reverse
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i j : Fin p ⊕ Fin q) :
    quaternionicContentLeviUniversalMatrix α β (.inr i) (.inl j) = 0 := by
  change (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom
    ((quaternionicCompactProductMatrix p q) (.inr i) (.inl j)) = 0
  exact contentLeviRestriction_zero_of_mem α β
    (quaternionicContentCentralizer_mem_cross_halves_reverse α β hα hβ i j)

theorem quaternionicContentLeviUniversalMatrix_block_diagonal
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    quaternionicContentLeviUniversalMatrix α β =
      Matrix.fromBlocks
        (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁ 0 0
        (quaternionicContentLeviUniversalMatrix α β).toBlocks₂₂ := by
  let U := quaternionicContentLeviUniversalMatrix α β
  have h₁₂ : U.toBlocks₁₂ = 0 := by
    ext i j
    exact quaternionicContentLeviUniversalMatrix_cross_halves α β hα hβ i j
  have h₂₁ : U.toBlocks₂₁ = 0 := by
    ext i j
    exact quaternionicContentLeviUniversalMatrix_cross_halves_reverse α β hα hβ i j
  calc
    U = Matrix.fromBlocks U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₁ U.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks U).symm
    _ = Matrix.fromBlocks U.toBlocks₁₁ 0 0 U.toBlocks₂₂ := by rw [h₁₂, h₂₁]

/-- The upper symplectic half of the universal content-centralizer matrix is invertible. -/
theorem quaternionicContentLeviUniversalUpper_isUnit
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    IsUnit (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁ :=
  symplectic_block_upper_isUnit (quaternionicContentLeviUniversalMatrix α β)
    (quaternionicContentLeviUniversalMatrix_symplectic α β)
    (quaternionicContentLeviUniversalMatrix_block_diagonal α β hα hβ)

/-- Symplecticity identifies the lower block with the inverse transpose of the upper block. -/
theorem quaternionicContentLeviUniversalLower_eq_inverse_transpose
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    (quaternionicContentLeviUniversalMatrix α β).toBlocks₂₂ =
      ((quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁⁻¹).transpose :=
  symplectic_block_lower_eq_inverse_transpose (quaternionicContentLeviUniversalMatrix α β)
    (quaternionicContentLeviUniversalMatrix_symplectic α β)
    (quaternionicContentLeviUniversalMatrix_block_diagonal α β hα hβ)

/-- The upper half of the universal matrix as an invertible matrix. -/
def quaternionicContentLeviUniversalGL
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    Matrix.GeneralLinearGroup (Fin p ⊕ Fin q)
      (quaternionicContentCompactLeviCoordinateAlgebra α β) :=
  Matrix.GeneralLinearGroup.mk''
    (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (quaternionicContentLeviUniversalUpper_isUnit α β hα hβ))

/-- The actual universal matrix is the symplectic Levi matrix determined by its upper half. -/
theorem quaternionicContentLeviUniversalMatrix_eq_scalarLevi
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    quaternionicContentLeviUniversalMatrix α β =
      Matrix.fromBlocks (quaternionicContentLeviUniversalGL α β hα hβ).val 0 0
        ((quaternionicContentLeviUniversalGL α β hα hβ)⁻¹).val.transpose := by
  rw [quaternionicContentLeviUniversalMatrix_block_diagonal α β hα hβ,
    Matrix.GeneralLinearGroup.coe_inv,
    quaternionicContentLeviUniversalLower_eq_inverse_transpose α β hα hβ]
  rfl

/-- The original two compact symplectic factors remain separate in the upper block. -/
theorem quaternionicContentLeviUniversalMatrix_cross_factors
    (α : Weight p) (β : Weight q) (i : Fin p) (j : Fin q) :
    quaternionicContentLeviUniversalMatrix α β (.inl (.inl i)) (.inl (.inr j)) = 0 := by
  change (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom
    ((quaternionicCompactProductMatrix p q) (.inl (.inl i)) (.inl (.inr j))) = 0
  rfl

theorem quaternionicContentLeviUniversalMatrix_cross_factors_reverse
    (α : Weight p) (β : Weight q) (i : Fin q) (j : Fin p) :
    quaternionicContentLeviUniversalMatrix α β (.inl (.inr i)) (.inl (.inl j)) = 0 := by
  change (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom
    ((quaternionicCompactProductMatrix p q) (.inl (.inr i)) (.inl (.inl j))) = 0
  rfl

/-- The invertible upper half is itself block diagonal with respect to the two compact factors. -/
theorem quaternionicContentLeviUniversalUpper_factor_blocks
    (α : Weight p) (β : Weight q) :
    (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁ =
      Matrix.fromBlocks
        (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁.toBlocks₁₁ 0 0
        (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁.toBlocks₂₂ := by
  let A := (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁
  have h₁₂ : A.toBlocks₁₂ = 0 := by
    ext i j
    exact quaternionicContentLeviUniversalMatrix_cross_factors α β i j
  have h₂₁ : A.toBlocks₂₁ = 0 := by
    ext i j
    exact quaternionicContentLeviUniversalMatrix_cross_factors_reverse α β i j
  calc
    A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks A).symm
    _ = Matrix.fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂ := by rw [h₁₂, h₂₁]

theorem quaternionicContentLeviUniversal_factor_isUnit
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    IsUnit (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁.toBlocks₁₁ ∧
      IsUnit (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁.toBlocks₂₂ := by
  have h := quaternionicContentLeviUniversalUpper_isUnit α β hα hβ
  rw [quaternionicContentLeviUniversalUpper_factor_blocks α β] at h
  exact Matrix.isUnit_fromBlocks_zero₂₁.mp h

/-- The upper matrix preserves every content eigenspace. -/
theorem quaternionicContentLeviUniversalUpper_commutes_content
    (α : Weight p) (β : Weight q) :
    Commute (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁
      (Matrix.diagonal (fun i : Fin p ⊕ Fin q ↦
        algebraMap ℝ (quaternionicContentCompactLeviCoordinateAlgebra α β)
          (quaternionicContentCoordinates α β i))) := by
  apply (matrix_commute_real_diagonal_iff
    (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁
    (quaternionicContentCoordinates α β)).mpr
  intro i j hij
  exact quaternionicContentLeviUniversalMatrix_off_eigenspace α β (.inl i) (.inl j)
    (by change (quaternionicContentCoordinates α β i : ℂ) ≠
      (quaternionicContentCoordinates α β j : ℂ)
        exact_mod_cast hij)

/-- Content levels with opposite signs on the two original compact factors. -/
def quaternionicContentSignedLevels (α : Weight p) (β : Weight q) :
    Fin p ⊕ Fin q → ℝ :=
  Sum.elim (fun i ↦ quaternionicContentCoordinates α β (.inl i))
    (fun j ↦ -quaternionicContentCoordinates α β (.inr j))

theorem quaternionicContentLeviUniversalUpper_off_signed_levels
    (α : Weight p) (β : Weight q) (i j : Fin p ⊕ Fin q)
    (hij : quaternionicContentSignedLevels α β i ≠
      quaternionicContentSignedLevels α β j) :
    (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁ i j = 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply quaternionicContentLeviUniversalMatrix_off_eigenspace α β
        (.inl (.inl i)) (.inl (.inl j))
      change (quaternionicContentCoordinates α β (.inl i) : ℂ) ≠
        (quaternionicContentCoordinates α β (.inl j) : ℂ)
      exact_mod_cast hij
    | inr j =>
      exact quaternionicContentLeviUniversalMatrix_cross_factors α β i j
  | inr i =>
    cases j with
    | inl j =>
      exact quaternionicContentLeviUniversalMatrix_cross_factors_reverse α β i j
    | inr j =>
      apply quaternionicContentLeviUniversalMatrix_off_eigenspace α β
        (.inl (.inr i)) (.inl (.inr j))
      change (quaternionicContentCoordinates α β (.inr i) : ℂ) ≠
        (quaternionicContentCoordinates α β (.inr j) : ℂ)
      have h : quaternionicContentCoordinates α β (.inr i) ≠
          quaternionicContentCoordinates α β (.inr j) := by
        intro he
        exact hij (by simp [quaternionicContentSignedLevels, he])
      exact_mod_cast h

theorem quaternionicContentLeviUniversalUpper_commutes_signed_levels
    (α : Weight p) (β : Weight q) :
    Commute (quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁
      (Matrix.diagonal (fun i : Fin p ⊕ Fin q ↦
        algebraMap ℝ (quaternionicContentCompactLeviCoordinateAlgebra α β)
          (quaternionicContentSignedLevels α β i))) := by
  exact (matrix_commute_real_diagonal_iff _
    (quaternionicContentSignedLevels α β)).mpr
      (quaternionicContentLeviUniversalUpper_off_signed_levels α β)

end ClassicalFPP.SectionFive
