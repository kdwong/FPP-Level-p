import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeBasis
import AlgebraicFPP.SpinRealFrame

/-! The four compact circle eigenvectors with prescribed orientations. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing
open Axes
variable {s t : ℂ} (hs : s*s = -1) (ht : t*t = -1)

def basis (s t : ℂ) : Mat :=
  of fun i j ↦
    if i = 0 then if j = 0 ∨ j = 1 then 1 else 0
    else if i = 1 then if j = 0 then s else if j = 1 then -s else 0
    else if i = 2 then if j = 2 ∨ j = 3 then 1 else 0
    else if j = 2 then t else if j = 3 then -t else 0

def duality : Mat := E 0 1 + E 1 0 + E 2 3 + E 3 2

theorem duality_square : duality * duality = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Matrix.mul_apply,Fin.sum_univ_four,duality,E,Matrix.single_apply,Matrix.one_apply]

include hs ht in
theorem gram : (basis s t)ᵀ * basis s t = (2:ℂ) • duality := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Matrix.mul_apply,Fin.sum_univ_four,duality,E,Matrix.single_apply,basis,hs,ht] <;> norm_num [hs,ht]

include hs ht in
theorem unit_basis : IsUnit (basis s t) := by
  let B := (1/2:ℂ) • (duality * (basis s t)ᵀ)
  have h : B * basis s t = 1 := by
    unfold B
    rw [Matrix.smul_mul,Matrix.mul_assoc,gram hs ht,
      Matrix.mul_smul,duality_square,smul_smul]
    norm_num
  exact ⟨⟨_,B,mul_eq_one_comm.mp h,h⟩,rfl⟩

def J₁ : Mat := skewUnit 1 0
def J₂ : Mat := skewUnit 3 2

include hs in
theorem first_axis (t : ℂ) : basis s t * h₁ = (s • J₁) * basis s t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Matrix.mul_apply,Fin.sum_univ_four,h₁,J₁,E,skewUnit,Matrix.single_apply,basis,hs]

include ht in
theorem second_axis (s : ℂ) : basis s t * h₂ = (t • J₂) * basis s t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Matrix.mul_apply,Fin.sum_univ_four,h₂,J₂,E,skewUnit,Matrix.single_apply,basis,ht]

theorem grading (s t : ℂ) : basis s t * M = M * basis s t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Matrix.mul_apply,Fin.sum_univ_four,M,E,Matrix.single_apply,basis]

#print axioms unit_basis
end ClassicalFPP.SectionSeven.PlaneExchange
