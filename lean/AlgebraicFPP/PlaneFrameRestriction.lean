import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneHyperbolicFrame

/-! Restriction of a centralizer to the nonzero eigenspace of an orthogonal grading. -/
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

def project := F.direct 1

def restrict (Y : Matrix J J ℂ) := F.B * Y * F.A

theorem recover (X : Matrix ι ι ℂ) : F.restrict (F.direct X) = X := by
  rw [restrict,direct,← Matrix.mul_assoc,← Matrix.mul_assoc,F.dual,Matrix.one_mul,
    Matrix.mul_assoc,F.dual,Matrix.mul_one]

theorem restrict_gl (X : Matrix ι ι ℂ) : F.restrict (F.gl X) = X := by
  have h : F.B * δ (F.direct X) = 0 := by
    have e := F.orthogonal 1 X
    rw [direct,Matrix.mul_one,Matrix.mul_assoc] at e
    simpa only [← Matrix.mul_assoc,F.dual,Matrix.one_mul,Matrix.mul_zero] using
      congrArg (fun T ↦ F.B * T) e
  rw [F.gl_apply,restrict,Matrix.mul_add,h,add_zero]
  exact F.recover X

theorem inj : Function.Injective F.gl := Function.LeftInverse.injective F.restrict_gl

theorem compressed (Y : Matrix J J ℂ) :
    F.direct (F.restrict Y) = F.project * Y * F.project := by
  simp only [direct,restrict,project,Matrix.mul_one,Matrix.mul_assoc]

theorem projector (X : Matrix ι ι ℂ) :
    F.project * F.direct X = F.direct X ∧ F.direct X * F.project = F.direct X := by
  simp [project,direct_mul]

theorem corner (Y : Matrix J J ℂ) (hy : F.project * Y = Y * F.project) (X : Matrix ι ι ℂ) :
    ⁅F.direct X,Y⁆ = F.direct ⁅X,F.restrict Y⁆ := by
  have h := F.projector X
  have e : F.direct ⁅X,F.restrict Y⁆ = ⁅F.direct X,F.direct (F.restrict Y)⁆ := by
    rw [Ring.lie_def,Ring.lie_def,F.direct_mul,F.direct_mul,direct,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  rw [e,F.compressed,Ring.lie_def,Ring.lie_def]
  congr 1
  · rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h.2,Matrix.mul_assoc,←hy,←Matrix.mul_assoc,h.2]
  rw [Matrix.mul_assoc (F.project*Y),h.1,hy,Matrix.mul_assoc,h.1]

theorem bracket (Y : Matrix J J ℂ) (h : Y ∈ skewAdjointMatricesLieSubalgebra Q)
    (hy : F.project * Y = Y * F.project) (X : Matrix ι ι ℂ) :
    ⁅F.gl X,Y⁆ = F.gl ⁅X,F.restrict Y⁆ := by
  rw [F.gl_apply,F.gl_apply,add_lie,← F.corner Y hy X,dual_lie F.invol,(fixed F.invol _).mp h]

theorem centralizes (Y : Matrix J J ℂ) (h : Y ∈ skewAdjointMatricesLieSubalgebra Q)
    {z : ℂ} (hy : F.project * Y = z • F.project) (hy' : Y * F.project = z • F.project)
    (X : Matrix ι ι ℂ) : ⁅F.gl X,Y⁆ = 0 := by
  have e : F.restrict Y = z • (1:Matrix ι ι ℂ) := by
    have e := congrArg F.restrict hy
    simpa only [restrict,project,direct,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_smul,
      Matrix.smul_mul,F.dual,Matrix.one_mul] using e
  rw [F.bracket Y h (hy.trans hy'.symm),e,Ring.lie_def,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,sub_self,map_zero]

#print axioms bracket
end HyperbolicFrame
end ClassicalFPP.OrdinaryGrading
