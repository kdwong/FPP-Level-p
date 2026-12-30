import SharedGK.Modules.Basic
import ClassicalFPP.ProductAdjointAction
import AlgebraicFPP.TransportCartanInvolution

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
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
open TauCeti.Comodule RationalComodule

open private ClassicalFPP.transport_bracket_hom ClassicalFPP.transport_differential
  from ClassicalFPP.ProductAdjointAction

theorem transported_range :
    ((E).symm.toLieHom.comp Q.inclusion).range =
      complexifiedLieSubalgebra (fixedLieSubalgebra (conjugateTheta e Q.theta)) := by
  ext x
  rw [conjugateTheta_k, ← Q.range_eq_fixed]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,((E).apply_symm_apply _).symm⟩
  · rintro ⟨t,ht⟩
    exact ⟨t, (congrArg (E).symm ht).trans ((E).symm_apply_apply x)⟩

/-- Change of the real Lie algebra coordinates, leaving the compact
algebraic group unchanged. -/
def inRealCoordinates : CartanPair A g where
  theta := conjugateTheta e Q.theta
  isCartan := conjugateTheta_cartan e Q.theta Q.isCartan
  inclusion := (E).symm.toLieHom.comp Q.inclusion
  injective_inclusion := (E).symm.injective.comp Q.injective_inclusion
  range_eq_fixed := transported_range e Q
  adjoint := transport Q.adjoint (E).toLinearEquiv
  adjoint_bracket := ClassicalFPP.transport_bracket_hom (C := ℂ ⊗[ℝ] A) Q.adjoint Q.adjoint_bracket E
  adjoint_differential :=
    ClassicalFPP.transport_differential (C := ℂ ⊗[ℝ] A) Q.pairCoordinates Q.adjoint_differential E

theorem inRealCoordinates_theta (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : ∀ x, e (θ x) = Q.theta (e x)) :
    (inRealCoordinates e Q).theta = θ := by
  ext x
  exact e.injective ((conjugateTheta_apply e Q.theta x).trans (hθ x).symm)

theorem inRealCoordinates_inclusion (t : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    E ((inRealCoordinates e Q).inclusion t) = Q.inclusion t :=
  (E).apply_symm_apply _

end CartanPair
end ClassicalFPP
