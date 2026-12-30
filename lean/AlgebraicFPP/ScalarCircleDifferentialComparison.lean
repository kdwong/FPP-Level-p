import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleDifferential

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

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K J g l V : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V] [Module ℂ V]
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  {ρ : Representation ℂ K V} {τ : Representation ℂ J V}
  {μ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : l →ₗ⁅ℂ⁆ Module.End ℂ V}
  (hρ : IsGKModule H ρ μ) (hτ : IsGKModule Q τ ν)
  (q : K × ℂˣ →* J) (hq : ∀ k t, τ (q (k,t)) = (t : ℂ) • ρ k)

include hρ in
theorem conjugate_differential (k : K) (x : g) :
    μ (H.adjoint k x) = ρ k * μ x * ρ (k⁻¹) := by
  have h : ρ k * μ x = μ (H.adjoint k x) * ρ k :=
    LinearMap.ext (fun v ↦ hρ.2.1 k x v)
  rw [h,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

include hτ hq in
theorem identity_on_scalar
    (s : Q.group.Coord →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1))
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      Q.group.point (q (1,z 0)) b) :
    ν (Q.embedding (axis Q.group s)) = 1 := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨b,hb,hd⟩ := hτ.2.2 (axis Q.group s) v f
  have he (t : ℂˣ) : Q.group.point (q (1,t)) b = (t : ℂ) ^ 1 * f v := by
    rw [hb,hq,map_one,LinearMap.smul_apply,Module.End.one_apply,map_smul,smul_eq_mul,pow_one]
  rw [map_sub,← hd,tangent_axis Q.group q s hs 1 b _ he,Nat.cast_one,one_mul,
    Module.End.one_apply,sub_self]

include hρ hτ hq in
theorem differential_of_restriction
    (r : Q.group.Coord →ₐc[ℂ] H.group.Coord)
    (hr : ∀ k b, H.group.point k (r b) = Q.group.point (q (k,1)) b)
    (X : H.group.Lie) :
    ν (Q.embedding (coordinateTangentMap r X)) = μ (H.embedding X) := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨b,hb,hb'⟩ := hτ.2.2 (coordinateTangentMap r X) v f
  obtain ⟨c,hc,hc'⟩ := hρ.2.2 X v f
  have he (k : K) (t : ℂˣ) :
      Q.group.point (q (k,t)) b = (t : ℂ) ^ 1 * H.group.point k c := by
    rw [hb,hq,LinearMap.smul_apply,map_smul,smul_eq_mul,pow_one,hc]
  rw [map_sub,← hb',← hc',tangent_restrict H.group Q.group q r hr b c 1 he,sub_self]

end ABPTV.ScalarCircle
end ClassicalFPP
