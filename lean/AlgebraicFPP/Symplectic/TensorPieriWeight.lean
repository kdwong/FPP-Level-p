import ClassicalFPP.SectionFourMatrixTensorOccurrence

/-! Existence of a highest vector without prescribing its simple constituent. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri

attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

theorem tensor_highest {U W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ U) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    (μ ν : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (hρ : MatrixActionIrreducible ρ) (hρweight : MatrixActionHasHighestWeight ρ μ)
    (w : W) (hw : MatrixWeightRootConditions σ μ ν w) :
    MatrixActionHasHighestWeight (matrixTensorLieHom ρ σ) ν := by
  letI : LieRingModule M U := LieRingModule.compLieHom U ρ
  letI : LieModule ℂ M U := LieModule.compLieHom U ρ
  letI : LieRingModule M W := LieRingModule.compLieHom W σ
  letI : LieModule ℂ M W := LieModule.compLieHom W σ
  letI : LieModule.IsIrreducible ℂ M U :=
    matrixActionIrreducible_lie ρ hρ
  obtain ⟨u, hu, huD, huE⟩ := hρweight
  have huD' (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), u⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • u := by
    have h := huD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  have hσ : toEnd ℂ M W = σ := by
    ext X x
    rfl
  obtain ⟨t, ht⟩ := exists_matrix_tensor_highest_of_rootconditions μ ν hμ u hu huD' huE w
    (hσ.symm ▸ hw)
  have htD (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), t⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • t :=
    (LieModule.mem_weightSpace _ _).mp ht.2.1 H
  have htE (i j : Fin (n + 1)) (hij : i < j) :
      ⁅Matrix.single i j (1 : ℂ), t⁆ = 0 := by
    apply ht.2.2
    rw [← matrixUpperStrictBasis_single (n + 1) ⟨(j, i), hij⟩]
    exact (matrixUpperStrictBasis (n + 1) ⟨(j, i), hij⟩).property
  refine ⟨t,ht.1,?_,htE⟩
  intro a
  have he := htD ⟨diagonal a, isDiag_diagonal a⟩
  change matrixTensorLieHom ρ σ (diagonal a) t =
    (∑ i, (ν i : ℂ) * (diagonal a) i i) • t at he
  simpa only [diagonal_apply_eq] using he

end ClassicalFPP.UnitaryPieri
