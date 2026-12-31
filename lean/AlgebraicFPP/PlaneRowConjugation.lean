import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalLift

/-! Conjugation of the linear factor by an arbitrary compact component. -/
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

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q ι)


theorem conjugate (X : Matrix J J ℂ) (M : Matrix ι ι ℂ) (he : X * P.E = P.E * M)
    (ht : X * P.T = P.T * M) (D : Matrix ι ι ℂ) :
    X * P.frame.gl D * Xᵀ = P.frame.gl (M * D * Mᵀ) := by
  have h (A : Matrix J ι ℂ) (ha : X * A = A * M) (U : Matrix ι ι ℂ) :
      X * (A * U * Aᵀ) * Xᵀ = A * (M * U * Mᵀ) * Aᵀ := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,ha,Matrix.mul_assoc _ Aᵀ Xᵀ,←transpose_mul,ha,
      transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [P.formula,P.formula,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    h (P.E+P.T) (by rw [Matrix.mul_add,he,ht,Matrix.add_mul]),
    h (P.E-P.T) (by rw [Matrix.mul_sub,he,ht,Matrix.sub_mul])]
  simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem comm_iff (X : Matrix J J ℂ) (M : Matrix ι ι ℂ) (he : X * P.E = P.E * M)
    (ht : X * P.T = P.T * M) (ho : Xᵀ * X = 1) (hm : Mᵀ * M = 1) (D : Matrix ι ι ℂ) :
    ⁅P.frame.gl D,X⁆ = 0 ↔ ⁅D,M⁆ = 0 := by
  rw [Ring.lie_def,Ring.lie_def,sub_eq_zero,sub_eq_zero]
  constructor
  · intro hc
    have hh := P.conjugate X M he ht D
    rw [←hc,Matrix.mul_assoc,mul_eq_one_comm.mp ho,Matrix.mul_one] at hh
    simpa only [Matrix.mul_assoc,hm,Matrix.mul_one] using
      congrArg (fun U ↦ U * M) (P.frame.inj hh)
  intro hc
  have hh := P.conjugate X M he ht D
  rw [←hc,Matrix.mul_assoc D,mul_eq_one_comm.mp hm,Matrix.mul_one] at hh
  simpa only [Matrix.mul_assoc,ho,Matrix.mul_one] using
    congrArg (fun U ↦ U * X) hh.symm

theorem along_comm {M : Matrix ι ι ℂ} (hm : Mᵀ * M = 1) (D : Matrix ι ι ℂ) :
    ⁅P.frame.gl D,P.along M⁆ = 0 ↔ ⁅D,M⁆ = 0 :=
  P.comm_iff _ _ (P.alongE M) (P.alongT M) (P.along_orthogonal hm) hm D

theorem restricted_comm (X : Matrix J J ℂ) (hx : ⁅P.frame.gl 1,X⁆ = 0)
    (hq : Q * X = X * Q) (ho : Xᵀ * X = 1) (D : Matrix ι ι ℂ) :
    ⁅P.frame.gl D,X⁆ = 0 ↔ ⁅D,P.frame.restrict X⁆ = 0 := by
  obtain ⟨he,ht⟩ := P.action_rows _ hx hq
  exact P.comm_iff _ _ he ht ho (P.orthogonal_on_rows _ hx hq ho) D

#print axioms along_comm
#print axioms restricted_comm
end PairedFrame
end ClassicalFPP.OrdinaryGrading
