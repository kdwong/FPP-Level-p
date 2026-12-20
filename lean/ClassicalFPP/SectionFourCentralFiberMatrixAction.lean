import ClassicalFPP.SectionFourCentralOrdinaryLieFibers

/-! The adjoint action on split-axis fibers in the real mixed frame. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {R : Type*} [CommRing R] [Algebra ℝ R]

local notation "Fib" => ∀ q : Fin (n - s),
  Matrix {i : Fin n // centralSplitAxis s hs i = q}
    {i : Fin n // centralSplitAxis s hs i = q} R

/-- Orthogonal conjugation on the actual split-axis fibers agrees with
matrix conjugation of their assembled positive block. -/
theorem centralFiberAssembly_conjugation
    (K F : Fib) :
    centralOrdinaryCompactFiberAssembly s hs
        (fun q ↦ K q * F q * (K q).transpose) =
      centralOrdinaryCompactFiberAssembly s hs K *
        centralOrdinaryCompactFiberAssembly s hs F *
          (centralOrdinaryCompactFiberAssembly s hs K).transpose := by
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  change (Matrix.reindexRingEquiv R e)
      (Matrix.blockDiagonal' (fun q ↦ K q * F q * (K q).transpose)) =
    (Matrix.reindexRingEquiv R e) (Matrix.blockDiagonal' K) *
      (Matrix.reindexRingEquiv R e) (Matrix.blockDiagonal' F) *
        ((Matrix.reindexRingEquiv R e) (Matrix.blockDiagonal' K)).transpose
  rw [Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_mul, map_mul, map_mul]
  congr 1
  rw [← Matrix.blockDiagonal'_transpose]
  exact (Matrix.transpose_reindex e e (Matrix.blockDiagonal' K)).symm

/-- The symplectic embedding of the general linear fibers intertwines
orthogonal conjugation, including orientation-reversing elements. -/
theorem centralFiberAssembly_symplectic_conjugation
    (K F : Fib) :
    let B := centralOrdinaryCompactFiberAssembly s hs K
    let A := centralOrdinaryCompactFiberAssembly s hs F
    Matrix.fromBlocks B 0 0 B * Matrix.fromBlocks A 0 0 (-A.transpose) *
        Matrix.fromBlocks B.transpose 0 0 B.transpose =
      Matrix.fromBlocks
        (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ K q * F q * (K q).transpose)) 0 0
        (-(centralOrdinaryCompactFiberAssembly s hs
          (fun q ↦ K q * F q * (K q).transpose)).transpose) := by
  rw [centralFiberAssembly_conjugation]
  let B := centralOrdinaryCompactFiberAssembly s hs K
  let A := centralOrdinaryCompactFiberAssembly s hs F
  change Matrix.fromBlocks B 0 0 B * Matrix.fromBlocks A 0 0 (-A.transpose) *
    Matrix.fromBlocks B.transpose 0 0 B.transpose =
      Matrix.fromBlocks (B * A * B.transpose) 0 0 (-(B * A * B.transpose).transpose)
  simp only [Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, neg_zero]

end ClassicalFPP.SectionFour
