import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableLieModules

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)


/-- Change of matrix indices transports the whole algebraic action
and its differential by the same coordinate permutation. -/
theorem reindex_differential {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : I ≃ J)
    (c : TauCeti.Comodule ℂ B (I → ℂ)) (X : AlgebraicGroupLieAlgebra ℂ B)
    (M : Matrix I I ℂ) (h : letI := c; M.toLin' = lieAction (I → ℂ) X) :
    letI := transport c (LinearEquiv.funCongrLeft ℂ ℂ p)
    (Matrix.reindex p p M).toLin' = lieAction (J → ℂ) X := by
  let e := LinearEquiv.funCongrLeft ℂ ℂ p
  letI := c
  letI := transport c e
  apply LinearMap.ext
  intro y
  have hv : (Matrix.reindex p p M).toLin' y = e.symm (M.toLin' (e y)) :=
    LinearMap.congr_fun (Matrix.mulVecLin_reindex p p M) y
  rw [hv,h]
  apply e.injective
  rw [e.apply_symm_apply]
  exact differential_natural X (transportHom c e) y

end InvariantDifferentials
end ABPTV
end ClassicalFPP
