import ClassicalFPP.SectionFiveQuaternionicLineMatrix

/-! The quaternionic real condition on a general linear line and its symplectic dual. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP

local notation "I" => Fin 1 ⊕ Fin 1
local notation "J" => Matrix.J (Fin 1) ℂ

private theorem transpose_reality (A : Matrix I I ℂ) :
    A.conjTranspose * J = J * A.transpose ↔ A * J = J * A.map (starRingEnd ℂ) := by
  constructor
  · intro h
    have ht := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.J_transpose,
      Matrix.transpose_transpose] at ht
    change (-J) * A.map (starRingEnd ℂ) = A * (-J) at ht
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_inj] using ht.symm
  · intro h
    have ht := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.J_transpose] at ht
    change (-J) * A.transpose = A.conjTranspose * (-J) at ht
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_inj] using ht.symm

private theorem upper_pair_iff (g : Matrix.GeneralLinearGroup I ℂ) :
    g.val.conjTranspose * J * (g⁻¹).val.transpose = J ↔
      g.val * J = J * g.val.map (starRingEnd ℂ) := by
  have hi : (g⁻¹).val.transpose * g.val.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose (Units.mul_inv g)
  have hi' : g.val.transpose * (g⁻¹).val.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose (Units.inv_mul g)
  rw [← transpose_reality]
  constructor
  · intro h
    calc
      g.val.conjTranspose * J = (g.val.conjTranspose * J) *
          ((g⁻¹).val.transpose * g.val.transpose) := by rw [hi, Matrix.mul_one]
      _ = (g.val.conjTranspose * J * (g⁻¹).val.transpose) * g.val.transpose := by
        simp only [Matrix.mul_assoc]
      _ = J * g.val.transpose := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, hi', Matrix.mul_one]

/-- On a defining line and its symplectic dual, preservation of the
original paired Hermitian form is precisely the quaternionic reality
equation on the positive general linear block. -/
theorem quaternionicLinePair_preserves_iff (g : Matrix.GeneralLinearGroup I ℂ) :
    let M := Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose
    let H := Matrix.fromBlocks (0 : Matrix I I ℂ) J (-J) 0
    M.conjTranspose * H * M = H ↔
      g.val * J = J * g.val.map (starRingEnd ℂ) := by
  intro M H
  constructor
  · intro h
    apply (upper_pair_iff g).mp
    have hu := congrArg Matrix.toBlocks₁₂ h
    simpa only [M, H, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₂] using hu
  · intro h
    have hu := (upper_pair_iff g).mpr h
    have hJ : (J).conjTranspose = -J := by
      ext (i | i) (j | j) <;> by_cases hij : i = j <;>
        simp [Matrix.J, Matrix.fromBlocks, Matrix.conjTranspose_apply, Matrix.one_apply, hij, eq_comm]
    have hl : ((g⁻¹).val.transpose).conjTranspose * (-J) * g.val = -J := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hJ, ← Matrix.mul_assoc] using congrArg Matrix.conjTranspose hu
    simp only [M, H, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hu, hl]

end ClassicalFPP
