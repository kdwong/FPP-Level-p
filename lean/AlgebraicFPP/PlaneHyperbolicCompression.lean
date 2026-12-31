import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedFrame

/-! The orthogonal direct summand selected by a nonzero absolute eigenvalue. -/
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

theorem contra_prod (X Y : Matrix J J ℂ) (hq : Q*Q=1) :
    δ (X*Y) = -(δ Y * δ X) := by
  simp only [contragredient,transpose_mul,neg_mul_neg]
  rw [←Matrix.mul_assoc _ (Q*Xᵀ),←Matrix.mul_assoc _ Q Xᵀ,
    Matrix.mul_assoc (Q*Yᵀ) Q Q,hq,Matrix.mul_one,Matrix.mul_assoc Q Yᵀ]

theorem compression (Y : Matrix J J ℂ) (hy : Y ∈ skewAdjointMatricesLieSubalgebra Q)
    (hc : ⁅F.gl 1,Y⁆ = 0) :
    F.gl (F.restrict Y) = F.gl 1 * F.gl 1 * Y := by
  have hp : F.direct (F.restrict Y) = Y * F.project := by
    rw [F.compressed,F.commutes hc,Matrix.mul_assoc,F.project_idem]
  rw [F.gl_apply,hp,contra_prod _ _ F.invol,(fixed F.invol Y).mp hy,
    F.square,Matrix.sub_mul,F.commutes hc,sub_eq_add_neg]

theorem compressed_eq {Y : Matrix J J ℂ} (hy : Y ∈ skewAdjointMatricesLieSubalgebra Q)
    (hc : ⁅F.gl 1,Y⁆ = 0) (he : F.gl 1 * F.gl 1 * Y = Y) :
    F.gl (F.restrict Y) = Y := (F.compression _ hy hc).trans he

end HyperbolicFrame

namespace PairedFrame
variable (F : PairedFrame Q ι)
theorem compact_restrict (Y : Matrix J J ℂ) (he : Yᵀ = -Y) :
    (F.frame.restrict Y)ᵀ = -(F.frame.restrict Y) := by
  have e : F.frame.B = (1/2:ℂ) • F.frame.Aᵀ := rfl
  simp only [HyperbolicFrame.restrict,e,Matrix.smul_mul,transpose_smul,transpose_mul,
    transpose_transpose,he,Matrix.neg_mul,Matrix.mul_neg,smul_neg,Matrix.mul_assoc]

#print axioms HyperbolicFrame.compression
#print axioms compact_restrict
end PairedFrame
end ClassicalFPP.OrdinaryGrading
