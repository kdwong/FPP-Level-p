import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicLeviRetraction
import Mathlib.Topology.Algebra.ContinuousMonoidHom

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)
local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "C[" m "]" => ↥(P[m] ⊓ K)
local notation "M[" m "]" => ↥((K).comap (L[m]).subtype)

private theorem compact_mem_levi (m : J → ℤ) (c : C[m]) : c.val ∈ L[m] := by
  have hc : c.val ∈ L[m] ⊓ K := by
    rw [← typeAParabolic_inf_orthogonal_eq_levi_inf m]
    exact c.property
  exact hc.1

/-- The original parabolic compact intersection and compact Levi are
topologically isomorphic by the identity on their ambient matrices. -/
def parabolicCompactLeviEquiv (m : J → ℤ) : C[m] ≃ₜ* M[m] where
  toFun c := ⟨⟨c.val, compact_mem_levi m c⟩, c.property.2⟩
  invFun x := ⟨x.val.val, ⟨x.val.property.1, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The actual Levi retraction restricts to the original compact Levi inclusion. -/
theorem parabolicCompactLeviEquiv_retraction (m : J → ℤ) :
    (typeAParabolicLeviRetraction m).comp
      (Subgroup.inclusion (show P[m] ⊓ K ≤ P[m] from inf_le_left)) =
    ((K).comap (L[m]).subtype).subtype.comp
      (parabolicCompactLeviEquiv m).toMulEquiv.toMonoidHom := by
  apply MonoidHom.ext
  intro c
  exact DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m)
    (parabolicCompactLeviEquiv m c).val

/-- The compact Levi identification retains the original compact inclusion. -/
theorem parabolicCompactLeviEquiv_compact (m : J → ℤ) :
    ((L[m]).subtype.subgroupComap K).comp
      (parabolicCompactLeviEquiv m).toMulEquiv.toMonoidHom =
      Subgroup.inclusion (show P[m] ⊓ K ≤ K from inf_le_right) := by
  apply MonoidHom.ext
  intro c
  rfl

end ClassicalFPP.MatrixNormalization
