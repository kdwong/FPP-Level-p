import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFrameRestriction

/-! The two eigenspaces of the scalar matrices on a hyperbolic summand. -/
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

namespace HyperbolicFrame
variable (F : HyperbolicFrame Q ι)
local notation "δ" => contragredient Q

theorem project_idem : F.project * F.project = F.project := by
  rw [project,F.direct_mul,Matrix.one_mul]

theorem contra_square (X : Matrix J J ℂ) (hx : X * X = X) (hq : Q * Q = 1) :
    δ X * δ X = -δ X := by
  have he : Xᵀ * Xᵀ = Xᵀ := by rw [← transpose_mul,hx]
  rw [contragredient,neg_mul_neg,neg_neg,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.mul_assoc (Q*Xᵀ) Q Q,hq,Matrix.mul_one,Matrix.mul_assoc Q Xᵀ,he]

theorem square : F.gl 1 * F.gl 1 = F.project - δ F.project := by
  rw [F.gl_apply,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,F.orthogonal,
    F.orthogonal',add_zero,zero_add,F.direct_mul,Matrix.one_mul]
  rw [←show F.project = F.direct 1 from rfl,contra_square _ F.project_idem F.invol,sub_eq_add_neg]

theorem recover_project :
    F.project = (1/2:ℂ) • (F.gl 1 * F.gl 1 + F.gl 1) := by
  rw [F.square,F.gl_apply]
  change F.project = (1/2:ℂ) • (F.project - δ F.project + (F.project + δ F.project))
  module

theorem commutes {Y : Matrix J J ℂ} (he : ⁅F.gl 1,Y⁆ = 0) :
    F.project * Y = Y * F.project := by
  rw [Ring.lie_def,sub_eq_zero] at he
  rw [F.recover_project,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_assoc,he,←Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem left_mul {X : Matrix ι ι ℂ} : F.project * F.gl X = F.direct X := by
  rw [F.gl_apply,Matrix.mul_add,(F.projector X).1]
  exact add_eq_left.mpr (F.orthogonal _ _)

theorem right_mul {X : Matrix ι ι ℂ} : F.gl X * F.project = F.direct X := by
  rw [F.gl_apply,Matrix.add_mul,(F.projector X).2]
  exact add_eq_left.mpr (F.orthogonal' _ _)

theorem support (W : Matrix J J ℂ) (hw : W ∈ skewAdjointMatricesLieSubalgebra Q)
    (h : ⁅F.gl 1,W⁆ = 0) (X : Matrix ι ι ℂ) :
    ⁅F.gl X,W⁆ = F.gl ⁅X,F.restrict W⁆ :=
  F.bracket _ hw (F.commutes h) _

theorem orthogonal_to {W : Matrix J J ℂ} (hw : W ∈ skewAdjointMatricesLieSubalgebra Q)
    (h : F.gl 1 * W = 0) (h' : W * F.gl 1 = 0) (X : Matrix ι ι ℂ) :
    ⁅F.gl X,W⁆ = 0 := by
  apply F.centralizes W hw (z := 0)
  · rw [F.recover_project,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_assoc,h];simp
  rw [F.recover_project,Matrix.mul_smul,Matrix.mul_add,←Matrix.mul_assoc,h']; simp

#print axioms support
end HyperbolicFrame
end ClassicalFPP.OrdinaryGrading
