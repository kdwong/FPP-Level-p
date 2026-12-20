import ClassicalFPP.SectionFourCentralOrdinaryCompactPoints
import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberOrthogonal

/-! The individual orthogonal fibers determine every point of the full
compact ordinary Levi. -/

noncomputable section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  (S : Type) [CommRing S] [Algebra ℝ S]

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Idx" => Fin n ⊕ Fin n

/-- The defining matrix of the compact ordinary Levi on one actual
split-axis fiber, evaluated at a point over a real algebra. -/
def centralOriginalOrdinaryCompactPointFiberMatrix
    (p : O →ₐ[ℝ] S) (q : Fin (n - s)) :
    Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} S :=
  let C : Matrix Idx Idx O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix Idx Idx O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let A := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  (Matrix.blockDiag' (Matrix.reindex e e A) q).map p

theorem centralOriginalOrdinaryCompactPointFiberMatrix_orthogonal
    (p : O →ₐ[ℝ] S) (q : Fin (n - s)) :
    (centralOriginalOrdinaryCompactPointFiberMatrix s hs S p q).transpose *
      centralOriginalOrdinaryCompactPointFiberMatrix s hs S p q = 1 := by
  let C : Matrix Idx Idx O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix Idx Idx O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let A := (Cinv * centralOriginalOrdinaryGenericMatrix s hs * C).toBlocks₁₁
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  let Aq := Matrix.blockDiag' (Matrix.reindex e e A) q
  have h : Aq.transpose * Aq = 1 :=
    centralOriginalOrdinaryCompact_fiber_orthogonal s hs q
  have hm := congrArg (fun X : Matrix _ _ O ↦ X.map p) h
  simpa only [centralOriginalOrdinaryCompactPointFiberMatrix, C, Cinv, A, e, Aq,
    Matrix.map_mul, Matrix.transpose_map,
    Matrix.map_one _ (map_zero p) (map_one p)] using hm

/-- The full rational point is determined by all of its actual
split-axis fiber matrices. -/
theorem centralOriginalOrdinaryCompactPointFibers_injective
    {p q : O →ₐ[ℝ] S}
    (h : ∀ a : Fin (n - s),
      centralOriginalOrdinaryCompactPointFiberMatrix s hs S p a =
        centralOriginalOrdinaryCompactPointFiberMatrix s hs S q a) :
    p = q := by
  let C : Matrix Idx Idx O :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix Idx Idx O :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let M := centralOriginalOrdinaryGenericMatrix s hs
  let X := Cinv * M * C
  let A := X.toBlocks₁₁
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  let B := Matrix.reindex e e A
  have hfac : B = Matrix.blockDiagonal' (Matrix.blockDiag' B) :=
    centralOriginalOrdinaryCompact_positive_factor_blocks s hs
  have hblocks : (fun a ↦ (Matrix.blockDiag' B a).map p) =
      (fun a ↦ (Matrix.blockDiag' B a).map q) := by
    funext a
    exact h a
  have hB : B.map p = B.map q := by
    rw [hfac]
    simpa only [Matrix.blockDiagonal'_map _ _ (map_zero p),
      Matrix.blockDiagonal'_map _ _ (map_zero q)] using
      congrArg Matrix.blockDiagonal' hblocks
  have hA : A.map p = A.map q := by
    apply (Matrix.reindexRingEquiv S e).injective
    exact hB
  have hrep : X = Matrix.fromBlocks A 0 0 A :=
    centralOriginalOrdinaryCompact_repeated_positive_block s hs
  have hX : X.map p = X.map q := by
    rw [hrep]
    simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero p),
      Matrix.map_zero _ (map_zero q), hA]
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ O) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ O))
        (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ O) (map_zero _) (map_one _)] using he
  have hrecover : M = C * X * Cinv := by
    change M = C * (Cinv * M * C) * Cinv
    calc
      M = (C * Cinv) * M * (C * Cinv) := by rw [hleft]; simp
      _ = C * (Cinv * M * C) * Cinv := by simp only [Matrix.mul_assoc]
  have hC : C.map p = C.map q := by
    ext i j
    exact (p.commutes _).trans (q.commutes _).symm
  have hCinv : Cinv.map p = Cinv.map q := by
    ext i j
    exact (p.commutes _).trans (q.commutes _).symm
  apply centralOriginalOrdinaryCompactCoordinate_ext s hs S
  change M.map p = M.map q
  conv_lhs => rw [hrecover]
  conv_rhs => rw [hrecover]
  simp only [Matrix.map_mul]
  rw [hC, hX, hCinv]

end ClassicalFPP.SectionFour
