import ClassicalFPP.SectionEightInvariantAreas

/-! Unitarity of the individual compact blocks and the determinant action
on the coordinate area tensors. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {r δ : ℕ}
local notation "I" => Index r δ

theorem blocks_eq_one (A : Fin r → Plane) (z : Fin δ → ℂ) :
    blocks A z = 1 ↔ (∀ i, A i = 1) ∧ ∀ j, z j = 1 := by
  constructor
  · intro h
    constructor
    · intro i
      ext a b
      have e := congrFun (congrFun h (.inl (a,i))) (.inl (b,i))
      simpa [blocks,blockDiagonal_apply,Matrix.one_apply] using e
    intro j
    have e := congrFun (congrFun h (.inr j)) (.inr j)
    simpa [blocks] using e
  rintro ⟨hA,hz⟩
  ext a b
  rcases a with ⟨a,i⟩|a <;> rcases b with ⟨b,j⟩|b <;>
    simp [blocks,blockDiagonal_apply,diagonal_apply,hA,hz,Matrix.one_apply]
  split_ifs <;> simp_all

theorem blocks_unitary (A : Fin r → Plane) (z : Fin δ → ℂ) :
    (blocks A z)ᴴ * blocks A z = 1 ↔
      (∀ i, (A i)ᴴ * A i = 1) ∧ ∀ j, conj (z j) * z j = 1 := by
  have he : (blocks A z)ᴴ * blocks A z =
      blocks (fun i ↦ (A i)ᴴ * A i) (fun j ↦ conj (z j) * z j) := by
    simp only [blocks,fromBlocks_conjTranspose,blockDiagonal_conjTranspose,conjTranspose_zero,
      diagonal_conjTranspose,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,
      zero_add,← blockDiagonal_mul,diagonal_mul_diagonal]
    rfl
  rw [he,blocks_eq_one]

theorem blocks_transpose (A : Fin r → Plane) (z : Fin δ → ℂ) :
    (blocks A z)ᵀ = blocks (fun i ↦ (A i)ᵀ) z := by
  simp only [blocks,fromBlocks_transpose,transpose_zero,blockDiagonal_transpose,diagonal_transpose]

theorem tensor_transform (A : Fin r → Plane) (z : Fin δ → ℂ) (y : Fin r → ℂ) :
    blocks A z * areas δ y * (blocks A z)ᵀ = areas δ (fun i ↦ (A i).det * y i) := by
  have h := transform (fun i ↦ (A i)ᵀ) z y
  rw [← blocks_transpose,transpose_transpose] at h
  simpa only [det_transpose] using h

end ClassicalFPP.SectionEight.Areas
