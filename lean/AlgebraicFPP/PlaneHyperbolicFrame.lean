import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAlternatingMatrix

/-! A general linear summand of an orthogonal Lie algebra, in the
defining representation and its contragredient. -/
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

structure HyperbolicFrame (Q : Matrix J J ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  A : Matrix J ι ℂ
  B : Matrix ι J ℂ
  dual : B * A = 1
  symm : Qᵀ = Q
  invol : Q * Q = 1
  left : Aᵀ * Q * A = 0
  right : B * Q * Bᵀ = 0

namespace HyperbolicFrame
variable (F : HyperbolicFrame Q ι)

def contragredient (Q X : Matrix J J ℂ) := -(Q * Xᵀ * Q)
local notation "δ" => contragredient Q

theorem fixed (h : Q * Q = 1) (Y : Matrix J J ℂ) :
    Y ∈ skewAdjointMatricesLieSubalgebra Q ↔ δ Y = Y := by
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule]
  change Yᵀ * Q = Q * (-Y) ↔ _
  unfold contragredient
  constructor
  · intro e
    rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,h,Matrix.one_mul,neg_neg]
  intro e
  conv_rhs => rw [← e,neg_neg]
  rw [Matrix.mul_assoc Q Yᵀ,← Matrix.mul_assoc Q Q,h,Matrix.one_mul]

theorem twice (hs : Qᵀ = Q) (h : Q * Q = 1) (Y : Matrix J J ℂ) : δ (δ Y) = Y := by
  simp only [contragredient,transpose_neg,transpose_mul,hs,Matrix.mul_neg,
    Matrix.neg_mul,neg_neg]
  rw [← Matrix.mul_assoc Q Q,h,Matrix.one_mul,transpose_transpose,Matrix.mul_assoc,h,Matrix.mul_one]

theorem dual_lie (hu : Q*Q = 1) (X Y : Matrix J J ℂ) :
    δ ⁅X,Y⁆ = ⁅δ X,δ Y⁆ := by
  have h (U V : Matrix J J ℂ) : Q * U * Q * (Q * V * Q) = Q * (U * V) * Q := by
    rw [←Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Q*U) Q Q,hu,Matrix.mul_one,
      Matrix.mul_assoc Q U]
  simp only [contragredient,Ring.lie_def,transpose_sub,transpose_mul,Matrix.mul_sub,
    Matrix.sub_mul,neg_mul_neg,h,neg_sub]

def direct (X : Matrix ι ι ℂ) := F.A * X * F.B

theorem direct_mul (X Y : Matrix ι ι ℂ) :
    F.direct X * F.direct Y = F.direct (X*Y) := by
  unfold direct
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc (F.A*X) F.B F.A,F.dual,
    Matrix.mul_one,Matrix.mul_assoc F.A X]

theorem orthogonal (X Y : Matrix ι ι ℂ) : F.direct X * δ (F.direct Y) = 0 := by
  simp only [contragredient,direct,transpose_mul,Matrix.mul_neg]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.mul_assoc (F.A*X) F.B Q,Matrix.mul_assoc (F.A*X) (F.B*Q),F.right]
  simp

theorem orthogonal' (X Y : Matrix ι ι ℂ) : δ (F.direct X) * F.direct Y = 0 := by
  simp only [contragredient,direct,transpose_mul,Matrix.neg_mul]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc Q _ Q,Matrix.mul_assoc Q _ F.A,
    Matrix.mul_assoc F.Bᵀ _ Q,Matrix.mul_assoc F.Bᵀ _ F.A,
    Matrix.mul_assoc Xᵀ _ Q,Matrix.mul_assoc Xᵀ _ F.A,F.left]
  simp

def gl : Matrix ι ι ℂ →ₗ⁅ℂ⁆ Matrix J J ℂ where
  toFun X := F.direct X + δ (F.direct X)
  map_add' X Y := by
    simp only [direct,contragredient,Matrix.mul_add,Matrix.add_mul,transpose_add];abel
  map_smul' c X := by
    simp only [direct,contragredient,Matrix.mul_smul,Matrix.smul_mul,transpose_smul,
      smul_add,smul_neg,RingHom.id_apply]
  map_lie' {X Y} := by
    have h : F.direct ⁅X,Y⁆ = ⁅F.direct X,F.direct Y⁆ := by
      rw [Ring.lie_def,Ring.lie_def,F.direct_mul,F.direct_mul,direct,Matrix.mul_sub,Matrix.sub_mul]
      rfl
    rw [h,dual_lie F.invol]
    simp only [Ring.lie_def,Matrix.add_mul,Matrix.mul_add,F.orthogonal,F.orthogonal']; abel

theorem gl_apply (X : Matrix ι ι ℂ) : F.gl X = F.direct X + δ (F.direct X) := rfl

theorem member (X : Matrix ι ι ℂ) : F.gl X ∈ skewAdjointMatricesLieSubalgebra Q := by
  have ha (X Y : Matrix J J ℂ) : δ (X + Y) = δ X + δ Y := by
    simp only [contragredient,transpose_add,Matrix.mul_add,Matrix.add_mul,neg_add]
  rw [fixed F.invol,F.gl_apply,ha,twice F.symm F.invol,add_comm]

#print axioms member
end HyperbolicFrame
end ClassicalFPP.OrdinaryGrading
