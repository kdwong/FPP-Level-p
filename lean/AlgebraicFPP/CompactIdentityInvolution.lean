import SharedGK.Modules.Basic
import AlgebraicFPP.CartanLieIsomorphism
import ClassicalFPP.CartanEigenspaces

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.CartanPair
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]

/-- When the identity is a Cartan involution, every Cartan pair
has the full complex Lie algebra as its compact subalgebra. -/
theorem full_compact_of_identity (P : CartanPair A g)
    (h : IsCartanInvolution (LieEquiv.refl : g ≃ₗ⁅ℝ⁆ g)) : P.k = ⊤ := by
  obtain ⟨S,he⟩ := conjugate_cartan_involutions (LieEquiv.refl : g ≃ₗ⁅ℝ⁆ g) P.theta h P.isCartan
  have hθ (x : g) : P.theta x = x := S.injective (he x)
  apply eq_top_iff.mpr
  intro X _
  apply (SectionSix.cartan_compact_iff_complexTheta_fixed P X).mpr
  induction X using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add,ha (by simp),hb (by simp)]
  | tmul z x => rw [complexificationLieEquiv_tmul,hθ]

end ClassicalFPP.CartanPair
