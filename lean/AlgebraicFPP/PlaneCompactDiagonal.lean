import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockProjector
import AlgebraicFPP.PlanePairedFrame

/-! The diagonal compact action on a pair of opposite definite subspaces. -/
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

theorem action (X : Matrix J J ℂ) (hx : ⁅P.frame.gl 1,X⁆ = 0) :
    X * (P.E + P.T) = (P.E + P.T) * P.frame.restrict X := by
  have he := P.frame.project_comm _ hx
  rw [HyperbolicFrame.project,HyperbolicFrame.direct,Matrix.mul_one] at he
  change X * P.frame.A = P.frame.A * (P.frame.B * X * P.frame.A)
  rw [← Matrix.mul_assoc,←Matrix.mul_assoc,he,Matrix.mul_assoc,Matrix.mul_assoc P.frame.A,
    P.frame.dual,Matrix.mul_one]

theorem action_rows (X : Matrix J J ℂ) (hx : ⁅P.frame.gl 1,X⁆ = 0) (hq : Q * X = X * Q) :
    X * P.E = P.E * P.frame.restrict X ∧ X * P.T = P.T * P.frame.restrict X := by
  have he := P.action _ hx
  have he' := congrArg (fun A ↦ Q * A) he
  rw [←Matrix.mul_assoc,hq,Matrix.mul_assoc,P.polar,Matrix.mul_smul,←Matrix.mul_assoc Q,
    P.polar,Matrix.smul_mul] at he'
  have hs : P.sign ≠ 0 := left_ne_zero_of_mul_eq_one P.hs
  have hf := smul_right_injective (Matrix J ι ℂ) hs he'
  rw [Matrix.mul_add,Matrix.add_mul] at he
  change X * (P.E - P.T) = (P.E - P.T) * P.frame.restrict X at hf
  rw [Matrix.mul_sub,Matrix.sub_mul] at hf
  constructor
  · linear_combination (norm := module) (1/2:ℂ) • he + (1/2:ℂ) • hf
  · linear_combination (norm := module) (1/2:ℂ) • he - (1/2:ℂ) • hf

theorem coeff {X : Matrix J J ℂ} {M : Matrix ι ι ℂ} (he : X * P.E = P.E * M)
    (ht : X * P.T = P.T * M) : P.frame.restrict X = M := by
  have h : X * P.frame.A = P.frame.A * M := by
    change X * (P.E+P.T) = (P.E+P.T) * M
    rw [Matrix.mul_add,he,ht,Matrix.add_mul]
  rw [HyperbolicFrame.restrict, Matrix.mul_assoc,h,← Matrix.mul_assoc,P.frame.dual,Matrix.one_mul]

theorem orthogonal_on_rows (X : Matrix J J ℂ) (hx : ⁅P.frame.gl 1,X⁆ = 0)
    (hq : Q * X = X * Q) (ho : Xᵀ * X = 1) :
    (P.frame.restrict X)ᵀ * P.frame.restrict X = 1 := by
  have he := (P.action_rows _ hx hq).1
  have eq := congrArg (fun A ↦ Aᵀ * A) he
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,ho,Matrix.one_mul,P.unitE,
    transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc P.Eᵀ,P.unitE,Matrix.one_mul] at eq
  exact eq.symm

#print axioms orthogonal_on_rows
end PairedFrame
end ClassicalFPP.OrdinaryGrading
