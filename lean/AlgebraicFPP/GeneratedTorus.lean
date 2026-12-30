import AlgebraicFPP.ConnectedImageRestriction
import AlgebraicFPP.GeneratedTangentSpan
import AlgebraicFPP.LaurentTangentBasis
import AlgebraicFPP.IntegralCircle

/-! A Laurent torus with its coordinate directions in the prescribed
compact subalgebra factors through the corresponding generated group. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open ABPTV.InvariantDifferentials

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "T" => DiagonalLaurentCoordinate I

theorem diagonal_tangent_sum (D : AlgebraicGroupLieAlgebra ℂ (T)) :
    D = ∑ i : I, torusCoordinates D i • diagonalLaurentTangent i := by
  apply torusCoordinates_injective
  funext k
  rw [map_sum,Finset.sum_apply]
  simp [map_smul,Pi.smul_apply,torusCoordinates_tangent]

private theorem laurent_connected (x : T) (hx : x*x = x) : x = 0 ∨ x = 1 := by
  have hh : x * (x - 1) = 0 := by rw [mul_sub,hx,mul_one,sub_self]
  exact (mul_eq_zero.mp hh).imp_right sub_eq_zero.mp

variable {W : Type} [CommRing W] [HopfAlgebra ℝ W]
  (U : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] W)))
local notation "S" => (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] W)))

theorem generated_torus
    (hr : ∀ D ∈ U, (CoordinateConjugation.complexification W).tangent D ∈ U)
    (s : (ℂ ⊗[ℝ] W) →ₐc[ℂ] DiagonalLaurentCoordinate I)
    (ht : ∀ i, coordinateTangentMap s (diagonalLaurentTangent i) ∈ U) :
    ∃ u : (ℂ ⊗[ℝ] coordinate (A := W) (S)) →ₐc[ℂ] (T),
      u.comp (restrict (A := W) (S)) = s := by
  letI := torus_tangent_finite (I := I)
  refine factor_of_tangent_image _ (restrict_surjective (A := W) (S)) s
    WeightLattice.laurent_separates laurent_connected ?_
  intro D
  have hh : coordinateTangentMap s D ∈ U := by
    rw [diagonal_tangent_sum D,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact U.smul_mem _ (ht i)
  exact generated_lift (A := W) U (S) (fun _ h ↦ h) _ hh (hr _ hh)

end ClassicalFPP.CompactFactor
