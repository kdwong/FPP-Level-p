import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveFrame

/-! A regular torus in the even orthogonal group. -/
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

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PlaneRotation
open SectionSeven.Axes
variable {n : ℕ}
local notation "ι" => Fin n × Bool

def toral (x : Fin n → ℂ) : Matrix (ι) (ι) ℂ :=
  ∑ i, x i • skewUnit (i,true) (i,false)

theorem toral_transpose (x : Fin n → ℂ) : (toral x)ᵀ = -toral x := by
  simp [toral,transpose_sum,skewUnit_transpose,Finset.sum_neg_distrib]

theorem toral_apply (x : Fin n → ℂ) (i j : Fin n) (a b : Bool) :
    toral x (i,a) (j,b) = if i = j then
      (if a = b then 0 else if a then x i else -x i) else 0 := by
  rw [toral,Matrix.sum_apply,Finset.sum_eq_single i]
  · cases a <;> cases b <;> simp [skewUnit,single_apply,eq_comm] <;> split <;> simp_all
  · intro k _ hk
    simp [skewUnit,hk]
  · simp

theorem toral_squared (x : Fin n → ℂ) :
    toral x * toral x = Matrix.diagonal fun i : Fin n × Bool ↦ -(x i.1)^2 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      cases a <;> cases b <;> simp [toral_apply,pow_two]
    · simp [toral_apply,h]
  · intro k _ hk
    simp [toral_apply,Ne.symm hk]
  · simp

end PlaneRotation
end ClassicalFPP.OrdinaryGrading
