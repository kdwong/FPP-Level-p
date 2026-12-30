import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.RationalPointSeparation

/-! Separation by complex points on products of compact groups. -/
noncomputable section
open WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen
open RationalComodule
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]

theorem separates_tensor {U V : Type}
    [CommRing U] [HopfAlgebra ℂ U] [CommRing V] [HopfAlgebra ℂ V]
    (hu : AlgebraicPointsSeparate U) (hv : AlgebraicPointsSeparate V) :
    AlgebraicPointsSeparate (U ⊗[ℂ] V) := by
  have he (f : U →ₐ[ℂ] ℂ) (t : V →ₐ[ℂ] ℂ) (z : U ⊗[ℂ] V) :
      f (LinearMap.tensorComponent t.toLinearMap z) =
        Algebra.TensorProduct.lift f t (fun _ _ ↦ Commute.all _ _) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [LinearMap.tensorComponent_tmul, mul_comm]
  intro x y h
  apply tensor_eq_of_algebraicPoints (V := U) (B := V) hv
  intro t
  apply hu
  intro f
  rw [he, he]
  exact h _


theorem separates_product (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B)) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) := by
  let q := productCoordinateTensorEquiv A B
  intro x y he
  apply q.symm.injective
  apply separates_tensor hA hB
  intro p
  exact he (p.comp q.symm.toAlgHom)

end ClassicalFPP.SectionTen
