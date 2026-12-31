import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeRadical
import ClassicalFPP.ConjugateCartanGrading

/-! The nilradical of an exchange, in either order. -/
noncomputable section
open Module Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing


def level (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1

theorem split_diagonal : M = Matrix.diagonal (fun i ↦ (level i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M,E,single_apply,level,diagonal_apply,Fin.ext_iff]

theorem split_action (x : Mat) (i j : Fin 4) :
    ⁅M,x⁆ i j = (↑(level i - level j) : ℂ) * x i j := by
  rw [Ring.lie_def,split_diagonal,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
  ring

abbrev Square := Matrix (Fin 2) (Fin 2) ℂ
def corner : Square →ₗ[ℂ] Mat where
  toFun a := Matrix.of fun i j ↦
    if h : i.val < 2 ∧ 2 ≤ j.val then a ⟨i.val,h.1⟩ ⟨j.val-2,by omega⟩ else 0
  map_add' a b := by ext i j; simp; split <;> simp
  map_smul' c a := by ext i j; simp

theorem corner_injective : Function.Injective corner := by
  intro a b h
  ext i j
  have he := congrArg (fun T : Mat ↦ T ⟨i.val,by omega⟩ ⟨j.val+2,by omega⟩) h
  simpa [corner,show i.val ≤ 1 by omega] using he

theorem corner_grading (a : Square) : ⁅M,corner a⁆ = (2:ℂ) • corner a := by
  ext i j
  rw [split_action,Matrix.smul_apply,smul_eq_mul]
  by_cases h : i.val < 2 ∧ 2 ≤ j.val
  · norm_num [level,h.1,not_lt.mpr h.2]
  · simp only [corner,LinearMap.coe_mk,AddHom.coe_mk,of_apply,dif_neg h,mul_zero]

theorem corner_surj {z : ℂ} (hz : 0 < z.re) (x : Mat) (he : ⁅M,x⁆ = z • x) :
    x ∈ LinearMap.range corner := by
  refine ⟨Matrix.of (fun i j : Fin 2 ↦ x ⟨i.val,by omega⟩ ⟨j.val+2,by omega⟩),?_⟩
  ext i j
  by_cases h : i.val < 2 ∧ 2 ≤ j.val
  · simp only [corner,LinearMap.coe_mk,AddHom.coe_mk,of_apply,dif_pos h,Nat.sub_add_cancel h.2]
  have hu : level i - level j ≤ 0 := by
    unfold level
    split_ifs <;> first | norm_num1; done | omega
  have hne : (↑(level i - level j) : ℂ) ≠ z :=
    fun e ↦ (not_lt.mpr hu) (by simpa using (show 0 < (↑(level i - level j) : ℂ).re by rw [e]; exact hz))
  have he' := congrArg (fun a : Mat ↦ a i j) he
  change ⁅M,x⁆ i j = (z • x) i j at he'
  rw [split_action,Matrix.smul_apply,smul_eq_mul] at he'
  have hx : x i j = 0 := by
    by_contra hc
    exact hne (mul_right_cancel₀ hc he')
  simp only [corner,LinearMap.coe_mk,AddHom.coe_mk,of_apply,dif_neg h,hx]

#print axioms corner_surj
end ClassicalFPP.SectionSeven.PlaneExchange
