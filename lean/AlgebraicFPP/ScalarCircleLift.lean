import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleSplitting

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]


namespace ScalarCircle

namespace Splitting
variable {p : l →ₗ⁅ℂ⁆ g} {d : l →ₗ⁅ℂ⁆ ℂ} {Z : l} (S : Splitting p d Z)
  {b : Type} [LieRing b] [LieAlgebra ℂ b] (f : b →ₗ⁅ℂ⁆ g) (u : b →ₗ⁅ℂ⁆ ℂ)

private theorem first (x : b) : p (S.inclusion (f x) + u x • Z) = f x := by
  rw [map_add,map_smul,S.projected,smul_zero,add_zero,S.project_inclusion]

private theorem second (x : b) : d (S.inclusion (f x) + u x • Z) = u x := by
  rw [map_add,map_smul,S.scalar_inclusion,zero_add,S.normalized,smul_eq_mul,mul_one]

/-- A Lie homomorphism with prescribed projections to both summands. -/
def liftMap : b →ₗ⁅ℂ⁆ l where
  toFun x := S.inclusion (f x) + u x • Z
  map_add' x y := by rw [map_add,map_add,map_add,add_smul,add_add_add_comm]
  map_smul' t x := by
    simp only [RingHom.id_apply,map_smul,smul_add,smul_assoc]
  map_lie' {x y} := by
    apply S.separate
    · rw [S.first,p.map_lie,S.first,S.first,f.map_lie]
    · rw [S.second,d.map_lie,S.second,S.second,u.map_lie]

theorem project_lift (x : b) : p (S.liftMap f u x) = f x := S.first f u x
theorem scalar_lift (x : b) : d (S.liftMap f u x) = u x := S.second f u x

end Splitting

end ScalarCircle
end ABPTV
end ClassicalFPP
