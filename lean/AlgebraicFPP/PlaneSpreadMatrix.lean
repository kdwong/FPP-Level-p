import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowDeterminant

/-! The subalgebra acting identically in the two rows and trivially on their complement. -/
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


def spread (M : Matrix ι ι ℂ) : Matrix J J ℂ :=
  P.E * M * P.Eᵀ + P.T * M * P.Tᵀ

theorem along_eq (M : Matrix ι ι ℂ) : P.along M = P.spread M + (1 - P.spread 1) := by
  simp only [along,spread,Matrix.mul_sub,Matrix.sub_mul]; abel

theorem spread_mul (M N : Matrix ι ι ℂ) : P.spread M * P.spread N = P.spread (M*N) := by
  simp only [spread,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc P.Eᵀ P.E,←Matrix.mul_assoc P.Tᵀ P.E,
      ←Matrix.mul_assoc P.Eᵀ P.T,←Matrix.mul_assoc P.Tᵀ P.T,P.orth,P.orth',P.unitE,P.unitT]
  simp

theorem spread_E (M : Matrix ι ι ℂ) : P.spread M * P.E = P.E * M := by
  rw [spread,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc _ P.Tᵀ,P.unitE,P.orth']
  simp

theorem spread_T (M : Matrix ι ι ℂ) : P.spread M * P.T = P.T * M := by
  rw [spread,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc _ P.Tᵀ,P.orth,P.unitT]
  simp

theorem spread_faithful : Function.Injective P.spread := by
  intro M N e
  have h := congrArg (fun Y ↦ P.Eᵀ * (Y * P.E)) e
  simpa only [P.spread_E,←Matrix.mul_assoc,P.unitE,Matrix.one_mul] using h

theorem spread_complement (M : Matrix ι ι ℂ) : P.spread M * (1 - P.spread 1) = 0 := by
  rw [Matrix.mul_sub,spread_mul,Matrix.mul_one,Matrix.mul_one,sub_self]

theorem spread_transpose (M : Matrix ι ι ℂ) : (P.spread M)ᵀ = P.spread Mᵀ := by
  simp only [spread,transpose_add,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem spread_left (M : Matrix ι ι ℂ) (B : Matrix J ι ℂ)
    (hb : P.spread M * B = B * M) :
    P.spread M * (B * P.Eᵀ) = B * P.Eᵀ * P.spread M := by
  have hd : P.Eᵀ * P.spread M = M * P.Eᵀ := by
    simpa only [transpose_mul,P.spread_transpose,transpose_transpose] using
      congrArg Matrix.transpose (P.spread_E Mᵀ)
  rw [←Matrix.mul_assoc,hb,Matrix.mul_assoc,Matrix.mul_assoc B P.Eᵀ,hd]

theorem spread_of_comm (X : Matrix J J ℂ) (h₁ : X * (P.E * P.Eᵀ) = P.E * P.Eᵀ * X)
    (h₂ : X * (P.T * P.Eᵀ) = P.T * P.Eᵀ * X) (h₃ : X * (1 - P.spread 1) = 0) :
    X = P.spread (P.Eᵀ * X * P.E) := by
  have he : X * P.E = P.E * (P.Eᵀ * X * P.E) := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←h₁,Matrix.mul_assoc,Matrix.mul_assoc _ P.Eᵀ,
      P.unitE,Matrix.mul_one]
  have ht : X * P.T = P.T * (P.Eᵀ * X * P.E) := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←h₂,Matrix.mul_assoc,Matrix.mul_assoc _ P.Eᵀ,
      P.unitE,Matrix.mul_one]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,spread,Matrix.mul_one,Matrix.mul_one,
    Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc X,he,ht] at h₃
  exact h₃

#print axioms spread_of_comm
end PairedFrame
end ClassicalFPP.OrdinaryGrading
