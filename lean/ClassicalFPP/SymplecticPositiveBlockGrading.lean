import ClassicalFPP.SectionFourSymplecticNoncompact
import ClassicalFPP.SectionFourSymplecticCartan

noncomputable section

open Matrix

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ
local notation "H" => symplecticLevi (1 : Matrix I I ℂ)

theorem symplecticUpperSpace_mem_iff_blocks (X : sp) :
    X ∈ symplecticUpperSpace I ↔ X.val.toBlocks₁₁ = 0 ∧ X.val.toBlocks₂₁ = 0 := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hA, hC⟩
    have hD : X.val.toBlocks₂₂ = 0 := by
      rw [symplectic_diagonal_blocks, hA, Matrix.transpose_zero, neg_zero]
    refine ⟨⟨X.val.toBlocks₁₂, (symplectic_offDiagonal_blocks_symmetric X).1⟩, ?_⟩
    apply Subtype.ext
    change Matrix.fromBlocks 0 X.val.toBlocks₁₂ 0 0 = X.val
    rw [← Matrix.fromBlocks_toBlocks X.val, hA, hC, hD]
    rfl

/-- A positive adjoint eigenvector of the constant Siegel grading is an upper nilpotent matrix. -/
theorem symplectic_positive_eigen_mem_upper (z : ℂ) (hz : 0 < z.re)
    (X : sp) (hX : ⁅H, X⁆ = z • X) : X ∈ symplecticUpperSpace I := by
  have hd : symplecticLeviMatrix (1 : Matrix I I ℂ) =
      Matrix.diagonal (Sum.elim (fun _ : I ↦ (1 : ℂ)) (fun _ : I ↦ -1)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [symplecticLeviMatrix, Matrix.one_apply, Matrix.diagonal_apply, hij]
  have he (a b : I ⊕ I) :
      (Sum.elim (fun _ : I ↦ (1 : ℂ)) (fun _ : I ↦ -1) a -
        Sum.elim (fun _ : I ↦ (1 : ℂ)) (fun _ : I ↦ -1) b - z) * X.val a b = 0 := by
    have h := congrArg (fun Y : sp ↦ Y.val a b) hX
    change (symplecticLeviMatrix (1 : Matrix I I ℂ) * X.val -
      X.val * symplecticLeviMatrix (1 : Matrix I I ℂ)) a b =
      z * X.val a b at h
    rw [hd] at h
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    linear_combination h
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hn : (-1 - 1 - z : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  apply (symplecticUpperSpace_mem_iff_blocks X).mpr
  constructor
  · ext i j
    have h := he (.inl i) (.inl j)
    simp only [Sum.elim_inl, sub_self, zero_sub] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hz0)
  · ext i j
    have h := he (.inr i) (.inl j)
    simp only [Sum.elim_inr, Sum.elim_inl] at h
    exact (mul_eq_zero.mp h).resolve_left hn

theorem symplectic_upper_grading_lie (X : sp) (hX : X ∈ symplecticUpperSpace I) :
    ⁅H, X⁆ = (2 : ℂ) • X := by
  obtain ⟨B, rfl⟩ := hX
  rw [symplecticUpper_lie, ← map_smul]
  congr 1
  apply Subtype.ext
  simp [symmetricMatrixAction_val, two_smul]

end ClassicalFPP.SectionFour
