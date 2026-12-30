import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleLie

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
open UniversalEnvelopingAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  (p : l →ₗ⁅ℂ⁆ g) (d : l →ₗ⁅ℂ⁆ ℂ) (a : ℕ)

/-- The map of Lie algebras induced by the projection onto the derived
part and the differential of the character on the scalar factor. -/
def shiftedProjection : l →ₗ⁅ℂ⁆ U g where
  toLinearMap := ((ι ℂ : g →ₗ⁅ℂ⁆ U g).comp p).toLinearMap +
    (Algebra.linearMap ℂ (U g)).comp ((a : ℂ) • d.toLinearMap)
  map_lie' := by
    intro x y
    have hd : d ⁅x,y⁆ = 0 := by rw [d.map_lie,Ring.lie_def,mul_comm,sub_self]
    let c := algebraMap ℂ (U g)
    change ι ℂ (p ⁅x,y⁆) + c ((a : ℂ) * d ⁅x,y⁆) =
      ⁅ι ℂ (p x) + c ((a : ℂ) * d x),ι ℂ (p y) + c ((a : ℂ) * d y)⁆
    rw [hd,mul_zero,map_zero,add_zero,p.map_lie,(ι ℂ).map_lie]
    have hc (z : ℂ) (u : U g) : ⁅c z,u⁆ = 0 := by
      rw [Ring.lie_def,Algebra.commutes z u,sub_self]
    have hc' (z : ℂ) (u : U g) : ⁅u,c z⁆ = 0 := by
      rw [← lie_skew,hc,neg_zero]
    rw [add_lie,lie_add,hc,hc',add_zero,add_zero]

def envelopingProjection : U l →ₐ[ℂ] U g :=
  lift ℂ (shiftedProjection p d a)

theorem envelopingProjection_ι (x : l) :
    envelopingProjection p d a (ι ℂ x) =
      ι ℂ (p x) + algebraMap ℂ (U g) ((a : ℂ) * d x) := by
  rw [envelopingProjection,lift_ι_apply]
  rfl

theorem envelopingProjection_surjective (hp : Function.Surjective p) :
    Function.Surjective (envelopingProjection p d a) := by
  intro y
  induction y using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X =>
    obtain ⟨x,rfl⟩ := hp X
    refine ⟨ι ℂ x - algebraMap ℂ (U l) ((a : ℂ) * d x),?_⟩
    rw [map_sub,AlgHom.commutes,envelopingProjection_ι,add_sub_cancel_right]
  | algebraMap c => exact ⟨algebraMap ℂ (U l) c,AlgHom.commutes _ _⟩
  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u + v,map_add _ _ _⟩
  | mul x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u * v,map_mul _ _ _⟩

/-- Restriction to the center at the specified scalar character. -/
def centerProjection (hp : Function.Surjective p) :
    Subalgebra.center ℂ (U l) →ₐ[ℂ] Subalgebra.center ℂ (U g) := by
  let F := envelopingProjection p d a
  refine (F.comp (Subalgebra.center ℂ (U l)).val).codRestrict _ ?_
  intro z
  apply Subalgebra.mem_center_iff.mpr
  intro y
  obtain ⟨x,rfl⟩ := envelopingProjection_surjective p d a hp y
  exact (map_mul F x z.val).symm.trans
    ((congrArg F ((Subalgebra.mem_center_iff.mp z.property) x)).trans (map_mul F z.val x))

end ABPTV.ScalarCircle
end ClassicalFPP
