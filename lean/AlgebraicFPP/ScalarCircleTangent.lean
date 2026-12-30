import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleDifferential
import AlgebraicFPP.ScalarCircleTangentDecomposition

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
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "L₁" => DiagonalLaurentCoordinate (Fin 1)

variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  (H : HarishChandraPair K g) (Q : HarishChandraPair J l)
  (q : K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ g) (d : l →ₗ⁅ℂ⁆ ℂ)

/-- The determinant-one equation and the scalar torus give the
differential identity for arbitrary scalar-homogeneous coefficients. -/
theorem tangents_of_determinant (r : Q.group.Coord →ₐc[ℂ] H.group.Coord)
    (hr : Function.Surjective r)
    (hri : ∀ k b, H.group.point k (r b) = Q.group.point (q (k,1)) b)
    (s : Q.group.Coord →ₐc[ℂ] L₁)
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      Q.group.point (q (1,z 0)) b)
    (δ : Q.group.Coord) {n : ℕ} [NeZero n]
    (hδ : ∀ t : ℂˣ, Q.group.point (q (1,t)) δ = (t : ℂ) ^ n)
    (hker : ∀ x, r x = 0 → ∃ b, x = (δ - 1) * b)
    (hp : ∀ X, p (Q.embedding (coordinateTangentMap r X)) = H.embedding X)
    (hd : ∀ X, d (Q.embedding (coordinateTangentMap r X)) = 0)
    (hps : p (Q.embedding (axis Q.group s)) = 0)
    (hds : d (Q.embedding (axis Q.group s)) = 1) :
    Tangents H Q q p d := by
  intro Y
  let U := axis Q.group s
  have hu : Q.group.tangent U δ ≠ 0 := by
    have he := tangent_axis Q.group q s hs n δ 1 (fun t ↦ by rw [hδ,mul_one])
    unfold U
    rw [he,mul_one]
    exact Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hδ₀ : Q.group.point 1 δ = 1 := by
    have hq : q (1,1) = 1 := map_one q
    simpa only [hq,Units.val_one,one_pow] using hδ 1
  obtain ⟨X,c,hc⟩ := tangent_decomposition Q.group H.group r hr δ hδ₀ hker U hu Y
  have hy : Y = coordinateTangentMap r X + c • U := (eq_sub_iff_add_eq.mp hc).symm
  have hp' : p (Q.embedding Y) = H.embedding X := by
    rw [hy,map_add,map_smul,map_add,map_smul,hp,show p (Q.embedding U) = 0 from hps,
      smul_zero,add_zero]
  have hd' : d (Q.embedding Y) = c := by
    rw [hy,map_add,map_smul,map_add,map_smul,hd,show d (Q.embedding U) = 1 from hds,
      zero_add,smul_eq_mul,mul_one]
  refine ⟨X,hp',?_⟩
  intro a x b hb
  have hu' : Q.group.tangent U b = (a : ℂ) * H.group.point 1 x :=
    tangent_axis Q.group q s hs a b _ (hb 1)
  have he := tangent_sub Q.group Y U c b
  rw [← hc,tangent_restrict H.group Q.group q r hri b x a hb X,hu'] at he
  rw [hd',mul_comm (a : ℂ),mul_assoc]
  exact (eq_sub_iff_add_eq.mp he).symm

end ABPTV.ScalarCircle
end ClassicalFPP
