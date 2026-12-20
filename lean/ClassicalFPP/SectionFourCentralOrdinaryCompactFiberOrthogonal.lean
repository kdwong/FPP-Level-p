import ClassicalFPP.SectionFourCentralOrdinaryCompactOrthogonalFactors

/-! Orthogonality of each actual compact ordinary-Levi axis block. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]
  {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]

theorem orthogonal_blockDiagonal_iff (A : ∀ b, Matrix (I b) (I b) R) :
    (Matrix.blockDiagonal' A).transpose * Matrix.blockDiagonal' A = 1 ↔
      ∀ b, (A b).transpose * A b = 1 := by
  rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_one, Matrix.blockDiagonal'_inj]
  exact funext_iff

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- Every actual split-axis fiber block of the full compact ordinary
Levi is orthogonal over its rational coordinate algebra. -/
theorem centralOriginalOrdinaryCompact_fiber_orthogonal
    (q : Fin (n - s)) :
    let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let A := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
    let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
    let Aq := Matrix.blockDiag' (Matrix.reindex e e A) q
    Aq.transpose * Aq = 1 := by
  let O := centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let A := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  let B := Matrix.reindex e e A
  have hA : A.transpose * A = 1 :=
    centralOriginalOrdinaryCompact_positive_orthogonal s hs
  have hB : B.transpose * B = 1 := by
    have h := congrArg (Matrix.reindexRingEquiv O e) hA
    simp only [map_mul, map_one, Matrix.coe_reindexRingEquiv] at h
    rw [← Matrix.transpose_reindex e e A] at h
    exact h
  have hblock : B = Matrix.blockDiagonal' (Matrix.blockDiag' B) :=
    centralOriginalOrdinaryCompact_positive_factor_blocks s hs
  rw [hblock] at hB
  exact (orthogonal_blockDiagonal_iff (Matrix.blockDiag' B)).mp hB q

end ClassicalFPP.SectionFour
