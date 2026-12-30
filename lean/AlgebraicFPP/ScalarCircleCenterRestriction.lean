import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleSplitting
import AlgebraicFPP.ScalarCircleCenter

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle.Splitting
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra ℂ
variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {p : l →ₗ⁅ℂ⁆ g} {d : l →ₗ⁅ℂ⁆ ℂ} {Z : l} (S : Splitting p d Z)

def envelopingInclusion : U g →ₐ[ℂ] U l :=
  lift ℂ ((ι ℂ).comp S.inclusion)

theorem envelopingInclusion_ι (x : g) :
    S.envelopingInclusion (ι ℂ x) = ι ℂ (S.inclusion x) :=
  lift_ι_apply ℂ _ _

private theorem center_of_generators (b : U l)
    (h : ∀ X : l, ι ℂ X * b = b * ι ℂ X) :
    b ∈ Subalgebra.center ℂ (U l) := by
  apply Subalgebra.mem_center_iff.mpr
  intro w
  induction w using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X => exact h X
  | algebraMap c => exact Algebra.commutes c _
  | add x y hx hy => rw [add_mul,mul_add,hx,hy]
  | mul x y hx hy => rw [mul_assoc,hy,← mul_assoc,hx,mul_assoc]

include S in
theorem scalar_central : ι ℂ Z ∈ Subalgebra.center ℂ (U l) := by
  apply center_of_generators
  intro x
  symm
  apply sub_eq_zero.mp
  rw [← LieRing.of_associative_ring_bracket,← (ι ℂ : l →ₗ⁅ℂ⁆ U l).map_lie,
    S.central x,map_zero]

/-- The center of the determinant-one enveloping algebra embeds into
the center of the enveloping algebra with the extra scalar direction. -/
def centerInclusion : Subalgebra.center ℂ (U g) →ₐ[ℂ] Subalgebra.center ℂ (U l) := by
  refine (S.envelopingInclusion.comp (Subalgebra.center ℂ (U g)).val).codRestrict _ ?_
  intro z
  apply center_of_generators
  intro x
  change ι ℂ x * S.envelopingInclusion z.val = S.envelopingInclusion z.val * ι ℂ x
  have h₀ := congrArg S.envelopingInclusion
    ((Subalgebra.mem_center_iff.mp z.property) (ι ℂ (p x)))
  rw [map_mul,map_mul,S.envelopingInclusion_ι] at h₀
  have h₁ := (Subalgebra.mem_center_iff.mp S.scalar_central (S.envelopingInclusion z.val)).symm
  have he : ι ℂ x = ι ℂ (S.inclusion (p x)) + d x • ι ℂ Z := by
    rw [← map_smul,← map_add,S.sum x]
  rw [he,add_mul,mul_add,h₀,smul_mul_assoc,mul_smul_comm,h₁]

theorem left_inverse (a : ℕ) (b : U g) :
    envelopingProjection p d a (S.envelopingInclusion b) = b := by
  induction b using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x => rw [S.envelopingInclusion_ι,envelopingProjection_ι,S.scalar_inclusion,
      S.project_inclusion,mul_zero,map_zero,add_zero]
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]

theorem center_left_inverse (a : ℕ) (z : Subalgebra.center ℂ (U g)) :
    centerProjection p d a S.onto (S.centerInclusion z) = z :=
  Subtype.ext (S.left_inverse a z.val)

end ABPTV.ScalarCircle.Splitting
end ClassicalFPP
