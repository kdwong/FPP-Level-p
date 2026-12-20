import ClassicalFPP.SectionFourPlaneOriginalKnappStein

/-! The inverse-transpose automorphism on the derived plane algebra.
It fixes the compact Cartan and negates the two noncompact root vectors. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

def planeInverseTransposeLieEquiv : planeLie ≃ₗ⁅ℂ⁆ planeLie where
  toFun X := ⟨-X.val.transpose, by
    change Matrix.trace (-X.val.transpose) = 0
    have ht : Matrix.trace X.val = 0 := X.property
    simp [ht]⟩
  invFun X := ⟨-X.val.transpose, by
    change Matrix.trace (-X.val.transpose) = 0
    have ht : Matrix.trace X.val = 0 := X.property
    simp [ht]⟩
  left_inv X := by apply Subtype.ext; simp
  right_inv X := by apply Subtype.ext; simp
  map_add' X Y := by apply Subtype.ext; simp [add_comm]
  map_smul' c X := by apply Subtype.ext; simp
  map_lie' {X Y} := by
    apply Subtype.ext
    exact (negativeTransposeLieEquiv 2).map_lie X.val Y.val

@[simp] theorem planeInverseTransposeLieEquiv_val (X : planeLie) :
    (planeInverseTransposeLieEquiv X).val = -X.val.transpose := rfl

@[simp] theorem planeInverseTransposeLieEquiv_H :
    planeInverseTransposeLieEquiv planeH = planeH := by
  apply Subtype.ext
  rw [planeInverseTransposeLieEquiv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeH]

@[simp] theorem planeInverseTransposeLieEquiv_E :
    planeInverseTransposeLieEquiv planeE = -planeE := by
  apply Subtype.ext
  rw [planeInverseTransposeLieEquiv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [planeE]

@[simp] theorem planeInverseTransposeLieEquiv_F :
    planeInverseTransposeLieEquiv planeF = -planeF := by
  apply Subtype.ext
  rw [planeInverseTransposeLieEquiv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [planeF]

/-- The traceless extension commutes with inverse transpose. -/
theorem planeTracelessProjection_inverseTranspose
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    planeTracelessProjection (negativeTransposeLieEquiv 2 X) =
      planeInverseTransposeLieEquiv (planeTracelessProjection X) := by
  apply Subtype.ext
  rw [planeInverseTransposeLieEquiv_val]
  simp only [negativeTransposeLieEquiv_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTracelessProjection] <;> ring

/-- Twisting the full plane action by inverse transpose leaves the algebra
generated jointly with the compact action unchanged. -/
theorem plane_jointActionAlgebra_inverseTranspose
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) :
    jointActionAlgebra ρ ((σ.comp (negativeTransposeLieEquiv 2).toLieHom).comp
      (ClassicalFPP.MatrixNormalization.generalLinearMatrixLieEquiv
        (I := Fin 2)).toLieHom) =
    jointActionAlgebra ρ (σ.comp
      (ClassicalFPP.MatrixNormalization.generalLinearMatrixLieEquiv
        (I := Fin 2)).toLieHom) := by
  unfold jointActionAlgebra
  have h₁ : Set.range ((σ.comp (negativeTransposeLieEquiv 2).toLieHom).comp
      (ClassicalFPP.MatrixNormalization.generalLinearMatrixLieEquiv
        (I := Fin 2)).toLieHom) = Set.range (σ.comp (negativeTransposeLieEquiv 2).toLieHom) :=
    by simpa only [LieHom.coe_comp] using
      (ClassicalFPP.MatrixNormalization.generalLinearMatrixLieEquiv
        (I := Fin 2)).surjective.range_comp (σ.comp (negativeTransposeLieEquiv 2).toLieHom)
  have h₂ : Set.range (σ.comp (negativeTransposeLieEquiv 2).toLieHom) = Set.range σ :=
    by simpa only [LieHom.coe_comp] using
      (negativeTransposeLieEquiv 2).surjective.range_comp σ
  have h₃ : Set.range (σ.comp
      (ClassicalFPP.MatrixNormalization.generalLinearMatrixLieEquiv
        (I := Fin 2)).toLieHom) = Set.range σ :=
    by simpa only [LieHom.coe_comp] using
      (ClassicalFPP.MatrixNormalization.generalLinearMatrixLieEquiv
        (I := Fin 2)).surjective.range_comp σ
  rw [h₁, h₂, h₃]

end ClassicalFPP.SectionFour.RealPlane
