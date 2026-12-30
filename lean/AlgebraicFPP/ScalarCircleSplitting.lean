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

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

namespace ScalarCircle
variable (p : l →ₗ⁅ℂ⁆ g) (d : l →ₗ⁅ℂ⁆ ℂ)

/-- The scalar tangent complements the determinant-one Lie algebra. -/
structure Splitting (Z : l) : Prop where
  onto : Function.Surjective p
  separate : ∀ x y, p x = p y → d x = d y → x = y
  projected : p Z = 0
  normalized : d Z = 1

namespace Splitting
variable {p d} {Z : l} (S : Splitting p d Z)

include S in
theorem section_exists (x : g) : ∃ y, p y = x ∧ d y = 0 := by
  obtain ⟨y,rfl⟩ := S.onto x
  refine ⟨y - d y • Z,?_,?_⟩
  · rw [map_sub,map_smul,S.projected,smul_zero,sub_zero]
  · rw [map_sub,map_smul,S.normalized,smul_eq_mul,mul_one,sub_self]

/-- The unique lifting of a Lie algebra element with vanishing scalar component. -/
def inclusion : g →ₗ⁅ℂ⁆ l where
  toFun x := (S.section_exists x).choose
  map_add' x y := by
    apply S.separate
    · rw [map_add,(S.section_exists _).choose_spec.1,(S.section_exists x).choose_spec.1,
        (S.section_exists y).choose_spec.1]
    · rw [map_add,(S.section_exists _).choose_spec.2,(S.section_exists x).choose_spec.2,
        (S.section_exists y).choose_spec.2,zero_add]
  map_smul' c x := by
    apply S.separate
    · rw [map_smul,(S.section_exists _).choose_spec.1,(S.section_exists x).choose_spec.1]
      rfl
    · rw [map_smul,(S.section_exists _).choose_spec.2,(S.section_exists x).choose_spec.2,
        smul_zero]
  map_lie' {x y} := by
    apply S.separate
    · rw [p.map_lie,(S.section_exists _).choose_spec.1,(S.section_exists x).choose_spec.1,
        (S.section_exists y).choose_spec.1]
    · rw [d.map_lie,(S.section_exists _).choose_spec.2,(S.section_exists x).choose_spec.2,zero_lie]

theorem project_inclusion (x : g) : p (S.inclusion x) = x :=
  (S.section_exists x).choose_spec.1

theorem scalar_inclusion (x : g) : d (S.inclusion x) = 0 :=
  (S.section_exists x).choose_spec.2

theorem sum (x : l) : S.inclusion (p x) + d x • Z = x := by
  apply S.separate
  · rw [map_add,map_smul,S.projected,smul_zero,add_zero,S.project_inclusion]
  · rw [map_add,map_smul,S.normalized,smul_eq_mul,mul_one,S.scalar_inclusion,zero_add]

include S in
theorem central (x : l) : ⁅Z,x⁆ = 0 := by
  apply S.separate
  · rw [p.map_lie,map_zero,S.projected,zero_lie]
  · rw [d.map_lie,map_zero]
    exact sub_eq_zero.mpr (mul_comm _ _)

end Splitting

end ScalarCircle
end ABPTV
end ClassicalFPP
