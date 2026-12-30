import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicPairConjugation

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

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "κ" => realLieConjugation g
local notation "δ" => CoordinateConjugation.complexification A

/-- Reality of the adjoint action implies reality of the compact Lie
inclusion, since the ambient Lie algebra has zero centre. -/
theorem inclusion_real (hP : P.AdjointDefinedOverReal) (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    κ (P.inclusion D) = P.inclusion ((δ).tangent D) := by
  apply LieDerivation.injective_ad_of_center_eq_bot (R := ℂ)
    (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤))
  ext x
  have he := congrArg (LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D))
    (hP x)
  rw [(δ).tensorComponent_congr, (δ).functional_tangent] at he
  change LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D)
      (P.adjoint.coact (κ x)) =
    κ (LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) ((δ).tangent D))
      (P.adjoint.coact x)) at he
  have hinv (x : 𝔤) : κ (κ x) = x := complexificationConjugation_involutive g x
  have h (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (z : 𝔤) :
      LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) Y) (P.adjoint.coact z) =
        ⁅P.inclusion Y,z⁆ := P.adjoint_differential Y z
  rw [h,h] at he
  have had (a : 𝔤) : LieDerivation.ad ℂ 𝔤 a x = ⁅a, x⁆ :=
    (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℂ) a) x).trans
      (LieAlgebra.ad_apply ℂ 𝔤 a x)
  have hl (x y : 𝔤) : κ ⁅x, y⁆ = ⁅κ x, κ y⁆ :=
    (complexificationConjugation g).map_lie x y
  calc
    _ = ⁅κ (P.inclusion D), x⁆ := had _
    _ = ⁅P.inclusion ((δ).tangent D), x⁆ := by
      apply (κ).injective
      rw [hl, hinv, he]
    _ = _ := (had _).symm

end InvariantDifferentials
end ABPTV
end ClassicalFPP
