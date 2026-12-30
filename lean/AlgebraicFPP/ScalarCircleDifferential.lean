import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleRational
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.ProductCoordinateTangent

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups
local notation "L₁" => DiagonalLaurentCoordinate (Fin 1)
variable {K J : Type} [Group K] [Group J] (G : ComplexAffineGroup K)
  (F : ComplexAffineGroup J) (q : K × ℂˣ →* J)
  (s : F.Coord →ₐc[ℂ] L₁)

/-- The image of the standard logarithmic tangent of the scalar torus. -/
def axis : F.Lie := coordinateTangentMap s (diagonalLaurentTangent 0)

/-- On the restriction of a matrix coefficient of scalar weight a to
the scalar torus, differentiation at one multiplies its value by a. -/
theorem tangent_axis
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      F.point (q (1,z 0)) b)
    (a : ℕ) (b : F.Coord) (w : ℂ)
    (hb : ∀ t : ℂˣ, F.point (q (1,t)) b = (t : ℂ) ^ a * w) :
    F.tangent (axis F s) b = (a : ℂ) * w := by
  let β : Fin 1 → ℤ := fun _ ↦ a
  have he : s b = w • diagonalLaurentMonomial β := by
    apply diagonalLaurentEvaluation_separating 1
    intro z
    rw [hs,hb,map_smul,SectionFour.diagonalLaurentEvaluation_monomial,
      Fin.prod_univ_one,smul_eq_mul]
    simp only [β,zpow_natCast,Units.val_pow_eq_pow_val,mul_comm]
  change tangentFunctional F.Coord (coordinateTangentMap s (diagonalLaurentTangent 0)) b = _
  rw [coordinateTangentMap_functional,LinearMap.comp_apply,
    diagonalLaurentTangent_functional]
  change diagonalLaurentExponent 0 (s b) = _
  rw [he,map_smul,diagonalLaurentExponent_monomial,smul_eq_mul]
  simp only [β,Int.cast_natCast,mul_comm]

theorem tangent_restrict (r : F.Coord →ₐc[ℂ] G.Coord)
    (hr : ∀ k b, G.point k (r b) = F.point (q (k,1)) b)
    (b : F.Coord) (c : G.Coord) (a : ℕ)
    (hb : ∀ k t, F.point (q (k,t)) b = (t : ℂ) ^ a * G.point k c)
    (X : G.Lie) : F.tangent (coordinateTangentMap r X) b = G.tangent X c := by
  have he : r b = c := G.separates fun k ↦ by rw [hr,hb,Units.val_one,one_pow,one_mul]
  change tangentFunctional F.Coord (coordinateTangentMap r X) b = _
  rw [coordinateTangentMap_functional,LinearMap.comp_apply]
  exact congrArg (G.tangent X) he

end ABPTV.ScalarCircle
end ClassicalFPP
