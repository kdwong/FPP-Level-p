import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicRationalNormalization

/-! Compact coactions for normalized parabolic induction in stages. -/
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.RationalComodule
universe a v

/-- The two determinant twists multiply on the coordinate algebra. -/
theorem shift_twice {B : Type a} [CommRing B] [HopfAlgebra ℂ B]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {b c d : B} (hd : d = b*c)
    (w : V ⊗[ℂ] B) :
    shift V b (shift V c w) =
      TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) (LinearMap.id : B →ₗ[ℂ] B) (shift V d w) := by
  rw [hd,TensorProduct.map_id, LinearMap.id_apply]
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul y a =>
    change y ⊗ₜ[ℂ] ((a * c) * b) = y ⊗ₜ[ℂ] (a * (b * c))
    rw [mul_assoc,mul_comm c b]

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

variable [Q.ambientPair.Presentation]
open Representations RationalComodule

/-- The compact coaction of the inflated coefficient has the same
determinant twist as the normalized Levi representation. -/
theorem normalizedParabolic_coact (Z : Representations.{v} Q.leviPair) :
    (Q.normalizedParabolic Z).coact = (shift Z.V Q.determinantCharacter).comp Z.coact :=
  (inflate_coact Q.projection Q.parabolic_projection_inclusion Q.projection_rational
    (Q.normalizedLevi Z)).trans (Q.normalizedLevi_coact Z)

end ClassicalFPP.ProperThetaStableParabolic
