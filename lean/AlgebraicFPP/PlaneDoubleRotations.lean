import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenSpinors

/-! The square relation for one plane determines all the plane rotations. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 410000
namespace ClassicalFPP.SpinClifford

variable {I X : Type} [AddCommGroup X] [Module ℂ X]


attribute [local instance 100] LieRing.ofAssociativeRing

/-- Twice the infinitesimal rotation taking the first axis to the second. -/
structure DoubleRotations (R : I → I → End ℂ X) : Prop where
  neg : ∀ i j, i ≠ j → R j i = - R i j
  bracket : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ⁅R i j,R i k⁆ = (2:ℂ) • R j k

namespace DoubleRotations
private theorem bracket_mul (A B C : End ℂ X) :
    ⁅A*B,C⁆ = A * ⁅B,C⁆ + ⁅A,C⁆ * B := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem twice {D : End ℂ X} (h : (2:ℂ) • D = 0) : D = 0 :=
  (smul_eq_zero.mp h).resolve_left (by norm_num)

variable {R : I → I → End ℂ X} (h : DoubleRotations R)
  {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
  (sq : R i j * R i j = -1)

include h hij hik hjk sq in
theorem anti : R i j * R i k = -(R i k * R i j) := by
  have hb : ⁅R i j,R j k⁆ = -((2 : ℂ) • R i k) := by
    rw [← neg_neg (R i j),← h.neg _ _ hij,neg_lie,h.bracket j i k hij.symm hjk hik]
  have hz : ⁅R i j * R i j,R j k⁆ = 0 := by rw [sq,Ring.lie_def]; simp
  rw [bracket_mul,hb,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc,← neg_add,neg_eq_zero,
    ← smul_add] at hz
  exact eq_neg_of_add_eq_zero_left (twice hz)

include h hij hik hjk sq in
theorem next_square : R i k * R i k = -1 := by
  have ha := h.anti hij hik hjk sq
  have hb : ⁅R i j,R j k⁆ = -((2 : ℂ) • R i k) := by
    rw [← neg_neg (R i j),← h.neg _ _ hij,neg_lie,h.bracket j i k hij.symm hjk hik]
  have hc : ⁅R i k,R j k⁆ = (2 : ℂ) • R i j := by
    have z := h.bracket k i j hik.symm hjk.symm hij
    rwa [h.neg _ _ hik, h.neg _ _ hjk,neg_lie,lie_neg,neg_neg] at z
  have hz : ⁅R i j * R i k,R j k⁆ = -⁅R i k * R i j,R j k⁆ := by rw [ha,neg_lie]
  rw [bracket_mul,bracket_mul,hb,hc,mul_smul_comm,neg_mul,smul_mul_assoc,mul_neg,
    mul_smul_comm,smul_mul_assoc,sq] at hz
  have ht : (2:ℂ) • ((2:ℂ) • (R i k * R i k - (-1 : End ℂ X))) = 0 := by
    simp only [two_smul] at hz ⊢
    have h₀ := sub_eq_zero.mpr hz
    rw [← neg_eq_zero]
    convert h₀ using 1
    abel
  exact sub_eq_zero.mp (twice (twice ht))

end DoubleRotations
end ClassicalFPP.SpinClifford
