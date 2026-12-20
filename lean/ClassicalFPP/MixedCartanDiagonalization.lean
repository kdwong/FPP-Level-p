import ClassicalFPP.RealMixedCartan

/-! Simultaneous complex diagonalization of the mixed Cartan directions.

For a symmetric involution B, the matrices 1+iB and (1-iB)/2 are
mutual inverses. Their symplectic general-linear lift diagonalizes
the compact rotations in the real split frame. The resulting
conjugation retains the original compact and split parameters.
-/

noncomputable section
open Matrix

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.MixedCartanDiagonalization

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "BigMat" => Matrix (I ⊕ I) (I ⊕ I) ℂ

def phase (B : Mat) : Mat := 1 + Complex.I • B

def phaseInverse (B : Mat) : Mat := (1 / 2 : ℂ) • (1 - Complex.I • B)

theorem phase_mul_inverse (B : Mat) (hB : B * B = 1) :
    phase B * phaseInverse B = 1 := by
  simp only [phase, phaseInverse, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.smul_mul, smul_smul, Matrix.mul_one,
    Matrix.one_mul, hB, Complex.I_mul_I, neg_one_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul]
  ring_nf <;> simp [Complex.I_sq] <;> ring

theorem inverse_mul_phase (B : Mat) (hB : B * B = 1) :
    phaseInverse B * phase B = 1 := by
  simp only [phase, phaseInverse, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_smul, smul_smul, Matrix.mul_one,
    Matrix.one_mul, hB, Complex.I_mul_I, neg_one_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul]
  ring_nf <;> simp [Complex.I_sq] <;> ring

def change (B : Mat) : BigMat := Matrix.fromBlocks (phase B) 0 0 (phaseInverse B)

def reverse (B : Mat) : BigMat := Matrix.fromBlocks (phaseInverse B) 0 0 (phase B)

theorem change_mul_reverse (B : Mat) (hB : B * B = 1) :
    change B * reverse B = 1 := by
  simp only [change, reverse, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    phase_mul_inverse B hB, inverse_mul_phase B hB]
  exact Matrix.fromBlocks_one

theorem reverse_mul_change (B : Mat) (hB : B * B = 1) :
    reverse B * change B = 1 := by
  simp only [change, reverse, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    phase_mul_inverse B hB, inverse_mul_phase B hB]
  exact Matrix.fromBlocks_one

theorem change_symplectic (B : Mat) (hs : B.transpose = B) (hi : B * B = 1) :
    (change B).transpose * Matrix.J I ℂ * change B = Matrix.J I ℂ := by
  have hu : (phase B).transpose = phase B := by simp [phase, hs]
  have hv : (phaseInverse B).transpose = phaseInverse B := by simp [phaseInverse, hs]
  simp only [change, Matrix.fromBlocks_transpose, hu, hv,
    Matrix.transpose_zero, Matrix.J, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero,
    phase_mul_inverse B hi, inverse_mul_phase B hi]

/-- An actual symplectic matrix, rather than an unspecified change of Cartan. -/
def element (B : Mat) (hs : B.transpose = B) (hi : B * B = 1) :
    Matrix.symplecticGroup I ℂ :=
  ⟨change B, SymplecticGroup.mem_iff'.mpr (change_symplectic B hs hi)⟩

theorem element_inverse (B : Mat) (hs : B.transpose = B) (hi : B * B = 1) :
    ((element B hs hi)⁻¹).val = reverse B := by
  rw [SymplecticGroup.coe_inv']
  exact Matrix.inv_eq_left_inv (reverse_mul_change B hi)

private theorem phase_commutes (B D : Mat) (hc : B * D = D * B) :
    phase B * D = D * phase B := by
  simp only [phase, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hc]

private theorem inverse_commutes (B D : Mat) (hc : B * D = D * B) :
    phaseInverse B * D = D * phaseInverse B := by
  simp only [phaseInverse, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hc]

/-- Every split direction remains diagonal in the common complex frame. -/
theorem conjugate_split (B D : Mat) (hi : B * B = 1) (hc : B * D = D * B) :
    reverse B * Matrix.fromBlocks D 0 0 (-D) * change B =
      Matrix.fromBlocks D 0 0 (-D) := by
  have h₁ : phaseInverse B * D * phase B = D := by
    rw [inverse_commutes B D hc, Matrix.mul_assoc, inverse_mul_phase B hi, Matrix.mul_one]
  have h₂ : phase B * D * phaseInverse B = D := by
    rw [phase_commutes B D hc, Matrix.mul_assoc, phase_mul_inverse B hi, Matrix.mul_one]
  simp only [reverse, change, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
    zero_add, add_zero, neg_zero, h₁, h₂]

/-- The original compact rotation becomes the diagonal parameter -iL.
The opposite symplectic half has the opposite parameter. -/
theorem conjugate_compact (B L : Mat) (hi : B * B = 1)
    (ha : B * L = -(L * B)) :
    reverse B * Matrix.fromBlocks (-(L * B)) 0 0 (-(L * B)) * change B =
      Matrix.fromBlocks (-Complex.I • L) 0 0 (Complex.I • L) := by
  have hBB : L * B * B = L := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  have h₁ : phaseInverse B * (-(L * B)) * phase B = -Complex.I • L := by
    simp only [phaseInverse, phase, Matrix.smul_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, neg_neg,
      ← Matrix.mul_assoc, ha, hBB, smul_smul, Complex.I_mul_I, neg_one_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, smul_eq_mul]
    ring_nf <;> simp [Complex.I_sq] <;> ring
  have h₂ : phase B * (-(L * B)) * phaseInverse B = Complex.I • L := by
    simp only [phaseInverse, phase, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one,
      neg_neg, ← Matrix.mul_assoc, ha, hBB, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, smul_eq_mul]
    ring_nf <;> simp [Complex.I_sq] <;> ring
  simp only [reverse, change, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, h₁, h₂]

end ClassicalFPP.MixedCartanDiagonalization
