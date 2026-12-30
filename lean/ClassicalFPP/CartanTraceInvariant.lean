import ClassicalFPP.RationalConnectedBilinearForm
import ClassicalFPP.RationalCompactGKModule
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The trace of a product in any finite-dimensional Lie representation
is invariant under the compact adjoint group. -/
noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.CartanPair
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g ι : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (P : CartanPair A g) [Fintype ι] [DecidableEq ι]
local notation "𝔤" => ℂ ⊗[ℝ] g

/-- Invariance does not require that the given matrix representation
descend to the compact group. -/
theorem trace_invariant (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (L : (𝔤) →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (x y : 𝔤) :
    (L (atPoint p P.adjoint x) * L (atPoint p P.adjoint y)).trace = (L x * L y).trace := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let b : (𝔤) →ₗ[ℂ] (𝔤) →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun X Y ↦ (L X * L Y).trace)
    (by intros; rw [map_add,Matrix.add_mul,trace_add])
    (by intros; rw [map_smul,Matrix.smul_mul,trace_smul])
    (by intros; rw [map_add,Matrix.mul_add,trace_add])
    (by intros; rw [map_smul,Matrix.mul_smul,trace_smul])
  refine bilinear_invariant_of_connected hA hK P.adjoint P.adjoint b ?_ p x y
  intro D X Y
  have hd (V : 𝔤) : LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D)
      (P.adjoint.coact V) = ⁅P.inclusion D,V⁆ := P.adjoint_differential D V
  rw [hd,hd]
  change (L ⁅P.inclusion D,X⁆ * L Y).trace + (L X * L ⁅P.inclusion D,Y⁆).trace = 0
  rw [LieHom.map_lie,LieHom.map_lie,Ring.lie_def,Ring.lie_def,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle (L X) (L Y)]
  abel

end ClassicalFPP.CartanPair
