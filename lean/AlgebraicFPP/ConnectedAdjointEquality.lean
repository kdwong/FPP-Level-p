import SharedGK.Modules.Basic
import ClassicalFPP.RationalConnectedIntertwiners
import AlgebraicFPP.CompactRealization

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

open LieAlgebra
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (P : CartanPair A g)

/-- On the same compact group and real Lie algebra, a Cartan pair with
connected compact group is determined by the involution and inclusion. -/
theorem eq_of_same_inclusion (R : CartanPair A g) (K : CompactRealization A)
    (hc : ∀ e : ℂ ⊗[ℝ] A, e * e = e → e = 0 ∨ e = 1)
    (he : P.theta = R.theta) (hi : ∀ D, P.inclusion D = R.inclusion D) :
    P = R := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have had : P.adjoint = R.adjoint := by
    apply TauCeti.Comodule.ext
    have ht := @colinear_of_lieIntertwining_of_connected (ℂ ⊗[ℝ] A) _ _ _
      K.algebraicPoints hc (ℂ ⊗[ℝ] g) (ℂ ⊗[ℝ] g) _ _ _ _ P.adjoint R.adjoint
      LinearMap.id (by
        intro D v
        exact (P.adjoint_differential D v).trans
          ((congrArg (fun y ↦ ⁅y,v⁆) (hi D)).trans (R.adjoint_differential D v).symm))
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun ht v
    simp only [LinearMap.comp_apply,LinearMap.id_apply,LinearMap.rTensor_def,
      TensorProduct.map_id,LinearMap.id_apply] at h
    exact h
  have hi' : P.inclusion = R.inclusion := DFunLike.ext _ _ hi
  cases P
  cases R
  simp only at he hi' had
  subst_vars
  rfl

end InvariantDifferentials
end ABPTV
end ClassicalFPP
