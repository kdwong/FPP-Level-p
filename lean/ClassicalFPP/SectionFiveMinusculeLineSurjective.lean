import ClassicalFPP.SectionFiveMinusculeIndependentLines

/-! The prescribed long-root triple exhausts the rank-one symplectic Lie algebra. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- In rank one the prescribed long-root inclusion is surjective. -/
theorem minusculeLineLieHom_rank_one_surjective :
    Function.Surjective (minusculeLineLieHom (0 : Fin 1)) := by
  intro X
  have hX := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 1) ℂ) at hX
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hX
  change X.val.transpose * Matrix.J (Fin 1) ℂ = Matrix.J (Fin 1) ℂ * (-X.val) at hX
  have hd := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ ↦
    M (.inl 0) (.inr 0)) hX
  simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type] at hd
  refine ⟨(X.val (.inl 0) (.inr 0) / 2) • TauCeti.slFinTwoBasis ℂ 0 +
    (2 * X.val (.inr 0) (.inl 0)) • TauCeti.slFinTwoBasis ℂ 1 +
    X.val (.inl 0) (.inl 0) • TauCeti.slFinTwoBasis ℂ 2, ?_⟩
  simp only [map_add, map_smul, minusculeLineLieHom_basis]
  apply Subtype.ext
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [minusculeLongRoot, minusculeNegativeLongRoot, minusculeDiagonal,
      SectionFour.symplecticUpper, SectionFour.symmetricRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      Matrix.single_apply, hd] <;> ring

end ClassicalFPP.SectionFive
