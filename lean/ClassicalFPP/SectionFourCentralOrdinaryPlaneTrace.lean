import ClassicalFPP.SectionFourCentralOrdinaryPositivePlaneRoot
import ClassicalFPP.SectionFourPlaneRationalAdjointMatrix

/-! The invariant positive-root trace reads off the negative isotropic
plane coordinate in the actual ordinary Levi. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

theorem planePositiveTrace_eq_isotropic_lower (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (planeE.val * X) =
      planeIsotropicLieMatrix (planeTracelessProjection X) 1 0 := by
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, planeE, planeTracelessProjection, planeIsotropicLieMatrix,
    planeIsotropicChangeInverse, planeIsotropicChange]
  <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

private theorem trace_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (M : Matrix I I ℂ) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M :=
  e.symm.sum_comp (fun i ↦ M i i)

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs

private theorem assembly_mul (F H : L) :
    centralOrdinaryCompactFiberAssembly s hs (fun q ↦ F q * H q) =
      centralOrdinaryCompactFiberAssembly s hs F * centralOrdinaryCompactFiberAssembly s hs H := by
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  change (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' (fun q ↦ F q * H q)) =
    (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' F) *
      (Matrix.reindexRingEquiv ℂ e) (Matrix.blockDiagonal' H)
  rw [Matrix.blockDiagonal'_mul, map_mul]

private theorem assembly_trace (F : L) :
    Matrix.trace (centralOrdinaryCompactFiberAssembly s hs F) = ∑ q, Matrix.trace (F q) :=
  (trace_reindex (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)) _).trans
    (Matrix.trace_blockDiagonal' F)

/-- Place an arbitrary matrix on one actual ordinary-Levi fiber. -/
def centralOrdinaryMatrixAt (q : Fin (n - s))
    (C : Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} ℂ) :
    ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ :=
  ((E) (Pi.single q C)).val

theorem centralOrdinaryMatrixAt_trace (q : Fin (n - s))
    (C : Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} ℂ) (F : L) :
    Matrix.trace (centralRealSplitMatrixLinear s hs
        (centralOrdinaryMatrixAt s hs q C) *
      centralRealSplitMatrixLinear s hs ((E) F).val) =
      2 * Matrix.trace (C * F q) := by
  let P : L := Pi.single q C
  let A := centralOrdinaryCompactFiberAssembly s hs P
  let B := centralOrdinaryCompactFiberAssembly s hs F
  have hP := congrArg Subtype.val (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs P)
  have hF := congrArg Subtype.val (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs F)
  change Matrix.trace ((centralRealSplitCoordinates s hs ((E) P).val).val *
    (centralRealSplitCoordinates s hs ((E) F).val).val) = _
  rw [hP, hF]
  change Matrix.trace (Matrix.fromBlocks A 0 0 (-A.transpose) *
    Matrix.fromBlocks B 0 0 (-B.transpose)) = _
  have ht : Matrix.trace (Matrix.fromBlocks A 0 0 (-A.transpose) *
      Matrix.fromBlocks B 0 0 (-B.transpose)) = 2 * Matrix.trace (A * B) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, neg_mul_neg]
    have hb (C D : Matrix (Fin n) (Fin n) ℂ) :
        Matrix.trace (Matrix.fromBlocks C 0 0 D) = Matrix.trace C + Matrix.trace D := by
      simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    rw [hb, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm B A]
    ring
  rw [ht]
  congr 1
  have hsum : ∑ t, Matrix.trace (P t * F t) = Matrix.trace (P q * F q) := by
    apply Finset.sum_eq_single q
    · intro t _ ht
      simp only [P, Pi.single_eq_of_ne ht,
        Matrix.zero_mul, Matrix.trace_zero]
    · simp
  have htrace : Matrix.trace (A * B) = Matrix.trace (P q * F q) := by
    change Matrix.trace (centralOrdinaryCompactFiberAssembly s hs P *
      centralOrdinaryCompactFiberAssembly s hs F) = _
    rw [← assembly_mul, assembly_trace, hsum]
  rw [htrace]
  simp only [P, Pi.single_eq_same]

/-- The factor two is the contribution of the positive and negative
symplectic halves; the plane coordinate and its sign are unchanged. -/
theorem centralOrdinaryPositivePlane_trace (q : Fin (n - s)) (hq : q.val < s) (F : L) :
    Matrix.trace (centralRealSplitMatrixLinear s hs
        (centralOrdinaryPositivePlaneRoot s hs q hq) *
      centralRealSplitMatrixLinear s hs ((E) F).val) =
      2 * planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q hq F) 1 0 := by
  let e := centralOrdinaryPlaneIndex s hs q hq
  let C := (Matrix.reindexLieEquiv e.symm).symm planeE.val
  have he : centralOrdinaryPositivePlaneRoot s hs q hq = centralOrdinaryMatrixAt s hs q C := rfl
  rw [he, centralOrdinaryMatrixAt_trace]
  congr 1
  change Matrix.trace (C * F q) = planeIsotropicLieMatrix
    (planeTracelessProjection (centralOrdinaryPlaneLieProjection s hs q hq F)) 1 0
  rw [← planePositiveTrace_eq_isotropic_lower]
  let R := Matrix.reindexRingEquiv ℂ e.symm
  have hp : R C = planeE.val := by
    change (Matrix.reindexLieEquiv e.symm)
      ((Matrix.reindexLieEquiv e.symm).symm planeE.val) = planeE.val
    exact LieEquiv.apply_symm_apply _ _
  calc
    Matrix.trace (C * F q) = Matrix.trace (R (C * F q)) := (trace_reindex e.symm _).symm
    _ = Matrix.trace (planeE.val * centralOrdinaryPlaneLieProjection s hs q hq F) := by
      rw [map_mul, hp]
      rfl

end ClassicalFPP.SectionFour
