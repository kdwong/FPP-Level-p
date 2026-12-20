import ClassicalFPP.SectionFourCentralOrdinaryCompactPointFibers
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! Assembly of arbitrary orthogonal matrices on the actual split-axis
fibers, over every commutative real algebra. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {S : Type*} [CommRing S] [Algebra ℝ S]

/-- The matrix on the positive symplectic half obtained by assembling
one matrix on each actual split-axis fiber. -/
def centralOrdinaryCompactFiberAssembly
    (F : ∀ q : Fin (n - s),
      Matrix {i : Fin n // centralSplitAxis s hs i = q}
        {i : Fin n // centralSplitAxis s hs i = q} S) :
    Matrix (Fin n) (Fin n) S :=
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  Matrix.reindex e e (Matrix.blockDiagonal' F)

theorem centralOrdinaryCompactFiberAssembly_orthogonal
    (F : ∀ q : Fin (n - s),
      Matrix {i : Fin n // centralSplitAxis s hs i = q}
        {i : Fin n // centralSplitAxis s hs i = q} S)
    (hF : ∀ q, (F q).transpose * F q = 1) :
    (centralOrdinaryCompactFiberAssembly s hs F).transpose *
      centralOrdinaryCompactFiberAssembly s hs F = 1 := by
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  have hB : (Matrix.blockDiagonal' F).transpose *
      Matrix.blockDiagonal' F = 1 :=
    (orthogonal_blockDiagonal_iff F).mpr hF
  have h := congrArg (Matrix.reindexRingEquiv S e) hB
  simp only [map_mul, map_one, Matrix.coe_reindexRingEquiv] at h
  rw [← Matrix.transpose_reindex e e (Matrix.blockDiagonal' F)] at h
  exact h

theorem centralOrdinaryCompactFiberAssembly_commute_split
    (F : ∀ q : Fin (n - s),
      Matrix {i : Fin n // centralSplitAxis s hs i = q}
        {i : Fin n // centralSplitAxis s hs i = q} S) :
    Commute (centralOrdinaryCompactFiberAssembly s hs F)
      (Matrix.diagonal
        (fun i : Fin n ↦ algebraMap ℝ S (centralRegularSplitCoefficient s hs i))) := by
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  apply (commute_realDiagonal_iff_support
    (fun i : Fin n ↦ centralRegularSplitCoefficient s hs i)
      (centralOrdinaryCompactFiberAssembly s hs F)).mpr
  intro i j hij
  have haxis : centralSplitAxis s hs i ≠ centralSplitAxis s hs j := by
    intro heq
    exact hij ((centralRegularSplitCoefficient_eq_iff s hs i j).mpr heq)
  change (Matrix.blockDiagonal' F) (e.symm i) (e.symm j) = 0
  have hab : (e.symm i).1 ≠ (e.symm j).1 := by
    simpa [e, Equiv.sigmaFiberEquiv] using haxis
  exact Matrix.blockDiagonal'_apply_ne F (e.symm i).2 (e.symm j).2 hab

end ClassicalFPP.SectionFour
