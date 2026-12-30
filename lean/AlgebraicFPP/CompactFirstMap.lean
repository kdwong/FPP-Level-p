import AlgebraicFPP.ProductPresentation
import ClassicalFPP.ProductCoordinateBialgebra
import Mathlib.RingTheory.Flat.Basic

/-! Functoriality of the compact coordinate algebra in one factor. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CompactFactor
open RationalComodule SectionFour
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (E : Type) [CommRing E] [HopfAlgebra ℝ E]
  (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B))

local notation "J" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)

/-- Change the first compact group, leaving the second fixed. -/
def onFirst : (J) →ₐc[ℂ] (K) :=
  productCoordinateLift A E (B := K)
    ((productCoordinateInl B E).comp r) (productCoordinateInr B E)

theorem onFirst_tmul (x : ℂ ⊗[ℝ] A) (y : ℂ ⊗[ℝ] E) :
    onFirst E r (productCoordinateTensorEquiv A E (x ⊗ₜ[ℂ] y)) =
      productCoordinateTensorEquiv B E (r x ⊗ₜ[ℂ] y) := by
  unfold onFirst
  rw [productCoordinateLift_tmul,productCoordinateTensorEquiv_tmul]
  rfl

theorem onFirst_tensor (z : (ℂ ⊗[ℝ] A) ⊗[ℂ] (ℂ ⊗[ℝ] E)) :
    onFirst E r (productCoordinateTensorEquiv A E z) =
      productCoordinateTensorEquiv B E (r.toCoalgHom.toLinearMap.rTensor (ℂ ⊗[ℝ] E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y => exact onFirst_tmul E r x y

theorem onFirst_injective (hi : Function.Injective r) : Function.Injective (onFirst E r) := by
  intro x y he
  obtain ⟨u,rfl⟩ := (productCoordinateTensorEquiv A E).surjective x
  obtain ⟨v,rfl⟩ := (productCoordinateTensorEquiv A E).surjective y
  rw [onFirst_tensor,onFirst_tensor] at he
  have hi' : Function.Injective (r.toCoalgHom.toLinearMap.rTensor (ℂ ⊗[ℝ] E)) :=
    Module.Flat.rTensor_preserves_injective_linearMap r.toCoalgHom.toLinearMap hi
  exact congrArg _ (hi' ((productCoordinateTensorEquiv B E).injective he))

theorem onFirst_surjective (hs : Function.Surjective r) : Function.Surjective (onFirst E r) := by
  intro x
  obtain ⟨z,rfl⟩ := (productCoordinateTensorEquiv B E).surjective x
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,(map_zero _).trans (map_zero _).symm⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
  | tmul x y =>
    obtain ⟨u,rfl⟩ := hs x
    exact ⟨_,onFirst_tmul E r u y⟩

end CompactFactor

end ClassicalFPP
