import ClassicalFPP.SectionEightSymplecticPlane
import ClassicalFPP.SectionEightAreaDual

/-! Primitive alternating two-forms and symplectic self-adjoint endomorphisms. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
local notation "J" => Areas.J
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Four := Fin 2 ⊕ Fin 2
abbrev Block := Matrix Four Four ℂ
def Ω : Block := fromBlocks J 0 0 J

theorem omega_transpose : Ωᵀ = -Ω := by
  simp only [Ω,fromBlocks_transpose,J_transpose,fromBlocks_neg,transpose_zero,neg_zero]

theorem omega_square : Ω * Ω = -(1 : Block) := by
  rw [Ω,fromBlocks_multiply,← Matrix.fromBlocks_one (l := Fin 2) (m := Fin 2)]
  simp only [J_square,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    fromBlocks_neg,neg_zero]

/-- Adjoint relative to the sum of the two area forms. -/
def symplecticAdjoint (X : Block) : Block := -(Ω * Xᵀ * Ω)

theorem adjoint_blocks (A B C D : Plane) :
    symplecticAdjoint (fromBlocks A B C D) =
    fromBlocks (planeAdjoint A) (planeAdjoint C) (planeAdjoint B) (planeAdjoint D) := by
  simp only [symplecticAdjoint,Ω,fromBlocks_transpose,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add,fromBlocks_neg,planeAdjoint]

theorem adjoint_eq_self_iff (X : Block) :
    symplecticAdjoint X = X ↔ X * Ω = Ω * Xᵀ := by
  constructor
  · intro h
    conv => lhs; rw [← h]
    rw [symplecticAdjoint,Matrix.neg_mul,Matrix.mul_assoc _ Ω Ω,
      omega_square,Matrix.mul_neg,Matrix.mul_one,neg_neg]
  intro h
  rw [symplecticAdjoint,← h,Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,neg_neg]

/-- Primitivity is the vanishing of the contraction with the inverse
symplectic form. -/
def primitive : Submodule ℂ (alternating Four) where
  carrier := {B | (B.val * Ω).trace = 0}
  zero_mem' := by
    change ((0 : Block) * Ω).trace = 0
    rw [Matrix.zero_mul,trace_zero]
  add_mem' {B C} hb hc := by
    change (B.val * Ω).trace = 0 at hb
    change (C.val * Ω).trace = 0 at hc
    change ((B.val + C.val) * Ω).trace = 0
    rw [Matrix.add_mul,trace_add,hb,hc,add_zero]
  smul_mem' a B hb := by
    change (B.val * Ω).trace = 0 at hb
    change ((a • B.val) * Ω).trace = 0
    rw [Matrix.smul_mul,trace_smul,hb,smul_zero]

/-- The traceless symplectic self-adjoint endomorphisms. -/
def traceless : Submodule ℂ Block where
  carrier := {X | X * Ω = Ω * Xᵀ ∧ X.trace = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    obtain ⟨hx,ht⟩ := hX
    obtain ⟨hy,hu⟩ := hY
    exact ⟨by rw [Matrix.add_mul,transpose_add,Matrix.mul_add,hx,hy],
      by rw [trace_add,ht,hu,add_zero]⟩
  smul_mem' a X hX := by
    obtain ⟨hx,ht⟩ := hX
    exact ⟨by rw [Matrix.smul_mul,transpose_smul,Matrix.mul_smul,hx],
      by rw [trace_smul,ht,smul_zero]⟩

/-- Under the identification of the defining space with its dual by
$Ω$, a primitive alternating tensor is a traceless self-adjoint operator. -/
def primitiveEquiv : primitive ≃ₗ[ℂ] traceless where
  toFun B := ⟨-(B.val.val * Ω),by
    have hb : B.val.valᵀ = -B.val.val := B.val.property
    have ht : (B.val.val * Ω).trace = 0 := B.property
    constructor
    · rw [Matrix.neg_mul,Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,
        neg_neg,transpose_neg,transpose_mul,omega_transpose,hb]
      simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg,← Matrix.mul_assoc,
        omega_square,Matrix.one_mul]
    rw [trace_neg,ht,neg_zero]⟩
  invFun X := ⟨⟨X.val * Ω,by
    have h : X.val * Ω = Ω * X.valᵀ := X.property.1
    change (X.val * Ω)ᵀ = -(X.val * Ω)
    rw [transpose_mul,omega_transpose,Matrix.neg_mul,← h]⟩,by
      change (X.val * Ω * Ω).trace = 0
      rw [Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,trace_neg,
        (show X.val.trace = 0 from X.property.2),neg_zero]⟩
  left_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    change -(B.val.val * Ω) * Ω = B.val.val
    rw [Matrix.neg_mul,Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,neg_neg]
  right_inv X := by
    apply Subtype.ext
    change -(X.val * Ω * Ω) = X.val
    rw [Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,neg_neg]
  map_add' B C := by
    apply Subtype.ext
    change -((B.val.val + C.val.val) * Ω) = -(B.val.val * Ω) + -(C.val.val * Ω)
    rw [Matrix.add_mul,neg_add]
  map_smul' a B := by
    apply Subtype.ext
    change -((a • B.val.val) * Ω) = a • -(B.val.val * Ω)
    rw [Matrix.smul_mul,smul_neg]

end ClassicalFPP.SectionEight.Active
