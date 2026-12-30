import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCartanPair
import ClassicalFPP.ParabolicCoordinateConjugation
import AlgebraicFPP.CompactIntegration

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CartanPair
variable {g h : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  (e : g ≃ₗ⁅ℝ⁆ h)

local notation "E" => complexificationLieEquiv e

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (Q : CartanPair A h)
open TauCeti.Comodule

open RationalComodule ABPTV.InvariantDifferentials

theorem inRealCoordinates_integrates (hi : IntegratesFinite Q) :
    IntegratesFinite (inRealCoordinates e Q) := by
  intro V _ _ _ d
  exact hi V (d.comp (E).symm.toLieHom)

theorem realLieConjugation_natural (x : ℂ ⊗[ℝ] g) :
    E (realLieConjugation g x) = realLieConjugation h (E x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z x => rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

local notation "γ" => (CoordinateConjugation.complexification A).equiv
local notation "R" => (E).toLinearEquiv.rTensor (ℂ ⊗[ℝ] A)

private theorem conjugate_tensor (z : (ℂ ⊗[ℝ] g) ⊗[ℂ] (ℂ ⊗[ℝ] A)) :
    R (TensorProduct.congr (realLieConjugation g) γ z) =
      TensorProduct.congr (realLieConjugation h) γ (R z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.rTensor_tmul]
    exact congrArg (fun t ↦ t ⊗ₜ[ℂ] γ y) (realLieConjugation_natural e x)

theorem inRealCoordinates_coact (x : ℂ ⊗[ℝ] g) :
    R ((inRealCoordinates e Q).adjoint.coact x) = Q.adjoint.coact (E x) :=
  letI := Q.adjoint
  letI := (inRealCoordinates e Q).adjoint
  (transportHom Q.adjoint (E).toLinearEquiv).map_coact_apply x

theorem inRealCoordinates_real (hr : Q.AdjointDefinedOverReal) :
    (inRealCoordinates e Q).AdjointDefinedOverReal := by
  intro x
  apply (R).injective
  rw [inRealCoordinates_coact, realLieConjugation_natural, hr, conjugate_tensor,
    inRealCoordinates_coact]

end CartanPair
end ClassicalFPP
