import ClassicalFPP.SectionFourCentralOrdinaryAdjointCoefficients

/-! Equivariance of the actual ordinary-Levi Lie factors under all
orthogonal fiber points of the full compact stabilizer. -/

noncomputable section

open Matrix LieAlgebra ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O
local notation "Idx" => Fin n ⊕ Fin n

/-- The complex point of the full compact ordinary Levi associated with
an arbitrary family of orthogonal fiber matrices. -/
def centralOrdinaryCompactComplexFiberPoint
    (K : centralOrdinaryCompactFiberGroups s hs ℂ) : B →ₐ[ℂ] ℂ :=
  AlgHom.liftEquiv ℝ ℂ O ℂ
    (centralOrdinaryCompactFiberRealizationPoint s hs (fun q ↦ (K q).val)
      (fun q ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (K q).property))

/-- Every complex point of the full rational compact stabilizer is
obtained from an orthogonal matrix on each actual split-axis fiber. -/
theorem centralOrdinaryCompactComplexFiberPoint_surjective :
    Function.Surjective (centralOrdinaryCompactComplexFiberPoint s hs) := by
  intro p
  let e := AlgHom.liftEquiv ℝ ℂ O ℂ
  let f := centralOrdinaryCompactFiberPointsEquiv s hs ℂ
  refine ⟨f (e.symm p), ?_⟩
  exact (congrArg e (f.symm_apply_apply (e.symm p))).trans (e.apply_symm_apply p)

theorem centralOrdinaryCompactComplexFiberPoint_matrix
    (K : centralOrdinaryCompactFiberGroups s hs ℂ) :
    (centralOriginalOrdinaryComplexGenericMatrix s hs).map
      (centralOrdinaryCompactComplexFiberPoint s hs K) =
        centralOrdinaryCompactFiberOriginalMatrix s hs (fun q ↦ (K q).val) := by
  ext i j
  change (centralOrdinaryCompactComplexFiberPoint s hs K)
    ((1 : ℂ) ⊗ₜ[ℝ] centralOriginalOrdinaryGenericMatrix s hs i j) = _
  rw [centralOrdinaryCompactComplexFiberPoint, AlgHom.liftEquiv_tmul, one_smul]
  exact congrArg (fun Z : Matrix Idx Idx ℂ ↦ Z i j)
    (centralOrdinaryCompactFiberRealizationPoint_matrix s hs (fun q ↦ (K q).val)
      (fun q ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (K q).property))

/-- Orthogonal changes of frame preserve matrix conjugation, over an
arbitrary commutative coefficient ring. -/
theorem orthogonal_frame_conjugation {R : Type*} [CommRing R]
    (C M X : Matrix Idx Idx R) (hC : C * C.transpose = 1) :
    C.transpose * (M * X * M.transpose) * C =
      (C.transpose * M * C) * (C.transpose * X * C) *
        (C.transpose * M * C).transpose := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc C C.transpose, hC, Matrix.one_mul]

/-- The actual rational adjoint action, evaluated at any orthogonal
fiber family, is precisely the product of the ordinary conjugation
actions on its general linear Lie factors. -/
theorem centralRealOrdinaryLeviFiberLieEquiv_adjoint_coordinates
    (K : centralOrdinaryCompactFiberGroups s hs ℂ)
    (F : centralOrdinaryFiberLieAlgebras s hs) :
    centralRealSplitCoordinates s hs
      (atPoint (centralOrdinaryCompactComplexFiberPoint s hs K)
        (centralOriginalOrdinaryAmbientPair s hs).adjoint
          (centralRealOrdinaryLeviFiberLieEquiv s hs F).val) =
      symplecticLevi (centralOrdinaryCompactFiberAssembly s hs
        (fun q ↦ (K q).val * F q * (K q).val.transpose)) := by
  let C : Matrix Idx Idx ℂ :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
  let Cinv : Matrix Idx Idx ℂ :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
  let T := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (K q).val)
  let Y : Matrix Idx Idx ℂ := Matrix.fromBlocks T 0 0 T
  let M := centralOrdinaryCompactFiberOriginalMatrix s hs (fun q ↦ (K q).val)
  have hC : C.transpose * C = 1 := by
    have h := congrArg (fun Z : Matrix Idx Idx ℝ ↦ Z.map (algebraMap ℝ ℂ))
      (centralRealCartanChange_orthogonal s hs)
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _), C] using h
  have hCC : C * C.transpose = 1 := mul_eq_one_comm.mp hC
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ) = 1
    rw [← Matrix.map_mul]
    have h := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ ℂ)) (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)] using h
  have hi : Cinv = C.transpose := by
    calc
      Cinv = 1 * Cinv := (Matrix.one_mul _).symm
      _ = (C.transpose * C) * Cinv := by rw [hC]
      _ = C.transpose := by rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  have hM : C.transpose * M * C = Y := by
    change C.transpose * (C * Y * Cinv) * C = Y
    rw [hi]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc C.transpose C,
      hC, Matrix.one_mul, Matrix.mul_one]
  have hX := congrArg Subtype.val
    (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs F)
  rw [centralRealSplitCoordinates_matrix] at hX
  change Cinv * (symplecticComplexification
    (centralRealOrdinaryLeviFiberLieEquiv s hs F).val).val * C = _ at hX
  rw [hi] at hX
  apply Subtype.ext
  rw [centralRealSplitCoordinates_matrix, centralOriginalOrdinaryAdjoint_atPoint_matrix,
    centralOrdinaryCompactComplexFiberPoint_matrix]
  change Cinv * (M * (symplecticComplexification
    (centralRealOrdinaryLeviFiberLieEquiv s hs F).val).val * M.transpose) * C = _
  rw [hi, orthogonal_frame_conjugation C M _ hCC, hM, hX]
  change Y * Matrix.fromBlocks (centralOrdinaryCompactFiberAssembly s hs F) 0 0
      (-(centralOrdinaryCompactFiberAssembly s hs F).transpose) * Y.transpose =
    Matrix.fromBlocks
      (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (K q).val * F q * (K q).val.transpose))
      0 0 (-(centralOrdinaryCompactFiberAssembly s hs
        (fun q ↦ (K q).val * F q * (K q).val.transpose)).transpose)
  simpa only [Y, T, Matrix.fromBlocks_transpose, Matrix.transpose_zero] using
    centralFiberAssembly_symplectic_conjugation s hs (fun q ↦ (K q).val) F

theorem centralRealOrdinaryLeviFiberLieEquiv_adjoint
    (K : centralOrdinaryCompactFiberGroups s hs ℂ)
    (F : centralOrdinaryFiberLieAlgebras s hs) :
    atPoint (centralOrdinaryCompactComplexFiberPoint s hs K)
        (centralOriginalOrdinaryAmbientPair s hs).adjoint
          (centralRealOrdinaryLeviFiberLieEquiv s hs F).val =
      (centralRealOrdinaryLeviFiberLieEquiv s hs
        (fun q ↦ (K q).val * F q * (K q).val.transpose)).val := by
  apply (centralRealSplitCoordinates s hs).injective
  change centralRealSplitCoordinates s hs
      (atPoint (centralOrdinaryCompactComplexFiberPoint s hs K)
        (centralOriginalOrdinaryAmbientPair s hs).adjoint
          (centralRealOrdinaryLeviFiberLieEquiv s hs F).val) = _
  rw [centralRealOrdinaryLeviFiberLieEquiv_adjoint_coordinates]
  exact (centralRealOrdinaryLeviFiberLieEquiv_coordinates s hs
    (fun q ↦ (K q).val * F q * (K q).val.transpose)).symm

end ClassicalFPP.SectionFour
