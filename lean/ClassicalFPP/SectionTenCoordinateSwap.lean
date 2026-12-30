import ClassicalFPP.ProductCoordinateBialgebra

/-! Interchange of the compact factors in the product argument. -/
noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen

variable (A B : Type) [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
local notation "S" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "T" => ℂ ⊗[ℝ] (B ⊗[ℝ] A)

/-- Transpose the two factors of the compact product. -/
def coordinateSwap : S ≃ₐc[ℂ] T :=
  (productCoordinateTensorBialgEquiv A B).symm.trans
    ((Bialgebra.TensorProduct.comm ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] B)).trans
      (productCoordinateTensorBialgEquiv B A))

theorem coordinateSwap_tmul (x : ℂ ⊗[ℝ] A) (y : ℂ ⊗[ℝ] B) :
    coordinateSwap A B (productCoordinateTensorEquiv A B (x ⊗ₜ[ℂ] y)) =
      productCoordinateTensorEquiv B A (y ⊗ₜ[ℂ] x) := by
  change (productCoordinateTensorBialgEquiv B A)
    (Bialgebra.TensorProduct.comm ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] B)
      ((productCoordinateTensorBialgEquiv A B).symm
        (productCoordinateTensorBialgEquiv A B (x ⊗ₜ[ℂ] y)))) = _
  rw [BialgEquiv.symm_apply_apply]
  rfl

theorem coordinateSwap_left :
    (coordinateSwap A B).toBialgHom.comp (productCoordinateInl A B) =
      productCoordinateInr B A := by
  apply DFunLike.ext
  intro x
  change coordinateSwap A B (productCoordinateInl A B x) = _
  rw [← productCoordinateTensorEquiv_inl,coordinateSwap_tmul,productCoordinateTensorEquiv_inr]

theorem coordinateSwap_right :
    (coordinateSwap A B).toBialgHom.comp (productCoordinateInr A B) =
      productCoordinateInl B A := by
  apply DFunLike.ext
  intro y
  change coordinateSwap A B (productCoordinateInr A B y) = _
  rw [← productCoordinateTensorEquiv_inr,coordinateSwap_tmul,productCoordinateTensorEquiv_inl]

end ClassicalFPP.SectionTen
