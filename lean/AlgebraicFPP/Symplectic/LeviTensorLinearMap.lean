import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourLeviTensorFactors

/-! The underlying linear map and its two Lie actions in a Hermitian Levi decomposition. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing


variable {A A₁ A₂ g g₁ g₂ : Type}
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂]

variable
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
    {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
    {Γ : PairConjugation P} {Γ₁ : PairConjugation P₁} {Γ₂ : PairConjugation P₂}
    {φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
    {j : g₁ × g₂ →ₗ⁅ℂ⁆ g} {M : Representations.{0} P}
    (S : HermitianLeviTensorFactors P P₁ P₂ Γ Γ₁ Γ₂ φ j M)


namespace HermitianLeviTensorFactors

/-- The linear map underlying the isomorphism of the two compact modules. -/
def tensorLinearMap : S.Y.V ⊗[ℂ] S.W.V →ₗ[ℂ] M.V := by
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule (U := M.V)
    (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ M.coaction
  exact S.E.toLinearMap

theorem tensorLinearMap_bijective : Function.Bijective S.tensorLinearMap :=
  S.E_bijective

theorem tensorLinearMap_form (y y' : S.Y.V) (w w' : S.W.V) :
    S.b.toForm (S.tensorLinearMap (y ⊗ₜ[ℂ] w)) (S.tensorLinearMap (y' ⊗ₜ[ℂ] w')) =
      S.HY.toForm y y' * S.HW.toForm w w' :=
  S.E_form y y' w w'

theorem tensorLinearMap_lie (z : g₁) (t : g₂) (y : S.Y.V) (w : S.W.V) :
    S.tensorLinearMap (S.Y.action z y ⊗ₜ[ℂ] w + y ⊗ₜ[ℂ] S.W.action t w) =
      M.action (j (z,t)) (S.tensorLinearMap (y ⊗ₜ[ℂ] w)) :=
  S.E_lie z t y w

theorem tensorLinearMap_left (z : g₁) (y : S.Y.V) (w : S.W.V) :
    S.tensorLinearMap (S.Y.action z y ⊗ₜ[ℂ] w) =
      M.action (j (z,0)) (S.tensorLinearMap (y ⊗ₜ[ℂ] w)) := by
  simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using
    S.tensorLinearMap_lie z 0 y w

theorem tensorLinearMap_right (t : g₂) (y : S.Y.V) (w : S.W.V) :
    S.tensorLinearMap (y ⊗ₜ[ℂ] S.W.action t w) =
      M.action (j (0,t)) (S.tensorLinearMap (y ⊗ₜ[ℂ] w)) := by
  simpa only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add] using
    S.tensorLinearMap_lie 0 t y w

end HermitianLeviTensorFactors
end ClassicalFPP.SectionFour
