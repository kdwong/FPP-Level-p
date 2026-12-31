import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFrameRestriction

/-! The general linear projection of a centralizing action and its complementary summand. -/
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


theorem project_identity : F.gl 1 * F.gl 1 + F.gl 1 = (2:ℂ) • F.project := by
  have e : δ (F.direct 1) * δ (F.direct 1) = - δ (F.direct 1) := by
    have he := congrArg Matrix.transpose (show F.direct 1 * F.direct 1 = F.direct 1 by
      rw [F.direct_mul,Matrix.one_mul])
    rw [transpose_mul] at he
    unfold contragredient
    rw [neg_mul_neg,neg_neg,←Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Q Q,
      F.invol,Matrix.mul_one,Matrix.mul_assoc Q _ _,he]
  rw [F.gl_apply,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,e,F.orthogonal,F.orthogonal',
    F.direct_mul,Matrix.one_mul,project,two_smul]
  abel

theorem project_comm (Y : Matrix J J ℂ) (h : ⁅F.gl 1,Y⁆ = 0) :
    F.project * Y = Y * F.project := by
  have h' : F.gl 1 * Y = Y * F.gl 1 := sub_eq_zero.mp h
  apply (smul_right_injective (Matrix J J ℂ) (two_ne_zero : (2:ℂ) ≠ 0))
  dsimp only
  rw [←Matrix.smul_mul,←Matrix.mul_smul,← F.project_identity,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_assoc,h',← Matrix.mul_assoc,h',Matrix.mul_assoc]

theorem restrict_mul (Y Z : Matrix J J ℂ) (h : ⁅F.gl 1,Y⁆ = 0) :
    F.restrict (Y * Z) = F.restrict Y * F.restrict Z := by
  have he := F.project_comm Y h
  rw [project,direct,Matrix.mul_one] at he
  have h' : F.B * Y * F.A * F.B = F.B * Y := by
    rw [Matrix.mul_assoc (F.B * Y),Matrix.mul_assoc F.B Y,←he,←Matrix.mul_assoc,
      ←Matrix.mul_assoc,F.dual,Matrix.one_mul]
  unfold restrict
  simp only [←Matrix.mul_assoc,h']

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ)
  (h : ∀ X, ⁅F.gl 1,L X⁆ = 0)
def projection : g →ₗ⁅ℂ⁆ Matrix ι ι ℂ where
  toFun X := F.restrict (L X)
  map_add' X Y := by simp only [restrict,map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp only [restrict,map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]
  map_lie' {X Y} := by
    rw [L.map_lie,Ring.lie_def,Ring.lie_def]
    have hs (A B) : F.restrict (A-B) = F.restrict A - F.restrict B := by
      simp only [restrict,Matrix.mul_sub,Matrix.sub_mul]
    rw [hs,F.restrict_mul _ _ (h X),F.restrict_mul _ _ (h Y)]

theorem lift_bracket (hs : ∀ X, L X ∈ skewAdjointMatricesLieSubalgebra Q)
    (X : g) (Y : Matrix ι ι ℂ) :
    ⁅F.gl Y,L X⁆ = F.gl ⁅Y,F.projection L h X⁆ :=
  F.bracket (L X) (hs X) (F.project_comm _ (h X)) Y

#print axioms projection
end HyperbolicFrame
end ClassicalFPP.OrdinaryGrading
