import ClassicalFPP.SectionFourCentralResidualUniversalColumn
import ClassicalFPP.ScalarSymplecticCayleyAxes
import Mathlib.LinearAlgebra.Matrix.Block

/-! The defining compact matrix on the whole ordinary Levi. -/

noncomputable section

open Matrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour

private theorem map_mixedCartan_change {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra ℂ R] [Algebra ℝ R] [IsScalarTower ℝ ℂ R]
    (B : Matrix I I ℝ) :
    (RealMixedCartan.change B).map (algebraMap ℝ R) =
      (RealMixedCartan.coefficient : ℂ) •
        Matrix.fromBlocks 1 (-(B.map (algebraMap ℝ R))) (B.map (algebraMap ℝ R)) 1 := by
  rw [RealMixedCartan.change, Matrix.map_smulₛₗ (algebraMap ℝ R) (algebraMap ℝ ℂ) _ (by
    intro x
    rw [smul_eq_mul, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℝ ℂ R
      RealMixedCartan.coefficient])]
  rw [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_neg _ (map_neg (algebraMap ℝ R))]
  rfl

private theorem map_mixedCartan_reverse {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra ℂ R] [Algebra ℝ R] [IsScalarTower ℝ ℂ R]
    (B : Matrix I I ℝ) :
    (RealMixedCartan.reverse B).map (algebraMap ℝ R) =
      (RealMixedCartan.coefficient : ℂ) •
        Matrix.fromBlocks 1 (B.map (algebraMap ℝ R)) (-(B.map (algebraMap ℝ R))) 1 := by
  have h : RealMixedCartan.reverse B = RealMixedCartan.change (-B) := by
    simp only [RealMixedCartan.reverse, RealMixedCartan.change, neg_neg]
  rw [h, map_mixedCartan_change, Matrix.map_neg _ (map_neg (algebraMap ℝ R)), neg_neg]

/-- In native coordinates the real mixed Cartan change acts on the
defining compact factor by (1-iB), whose inverse is ((1+iB)/2)
for the paired-axis involution (B). -/
theorem centralOrdinaryNative_fiberAssembly
    {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℝ R] [IsScalarTower ℝ ℂ R]
    (F : ∀ q : Fin (n - s),
      Matrix {i : Fin n // centralSplitAxis s hs i = q}
        {i : Fin n // centralSplitAxis s hs i = q} R) :
    let B := (centralPairedMatrix s hs).map (algebraMap ℝ R)
    let A := centralOrdinaryCompactFiberAssembly s hs F
    (scalarSymplecticCayley (centralOrdinaryCompactFiberOriginalMatrix s hs F)).toBlocks₂₂ =
      (1 - Complex.I • B) * A * ((1 / 2 : ℂ) • (1 + Complex.I • B)) := by
  intro B A
  have hC : (centralRealCartanChange s hs).val.map (algebraMap ℝ R) =
      (RealMixedCartan.coefficient : ℂ) • Matrix.fromBlocks 1 (-B) B 1 :=
    map_mixedCartan_change _
  have hCi : ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ R) =
      (RealMixedCartan.coefficient : ℂ) • Matrix.fromBlocks 1 B (-B) 1 := by
    rw [centralRealCartanChange, RealMixedCartan.element_inverse]
    exact map_mixedCartan_reverse _
  have hq : (RealMixedCartan.coefficient : ℂ) * RealMixedCartan.coefficient = 1 / 2 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal RealMixedCartan.coefficient_squared
  have hq₂ : (RealMixedCartan.coefficient : ℂ) ^ 2 = 1 / 2 := (pow_two _).trans hq
  change (scalarSymplecticCayley
    ((centralRealCartanChange s hs).val.map (algebraMap ℝ R) *
      Matrix.fromBlocks A 0 0 A * ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ R))).toBlocks₂₂ = _
  rw [hC, hCi, scalarSymplecticCayley_lower_formula]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hq, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.fromBlocks_smul,
    zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.sub_mul]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq, hq₂]
  all_goals ring

/-- The restriction of the original universal compact defining matrix
is conjugate to the direct sum of the actual ordinary fibre matrices. -/
theorem centralOrdinaryUniversal_native_matrix
    {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) :
    let R := ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let B := (centralPairedMatrix s hs).map (algebraMap ℝ R)
    let A := centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
    (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
      (centralOriginalOrdinaryComplexRestriction s hs)) =
      (1 - Complex.I • B) * A * ((1 / 2 : ℂ) • (1 + Complex.I • B)) := by
  intro R B A
  have hC : (scalarSymplecticCayley (centralOriginalOrdinaryComplexGenericMatrix s hs)).toBlocks₂₂ =
      ((compactUniversalCayleyMatrix n).toBlocks₂₂).map
        (centralOriginalOrdinaryComplexRestriction s hs) := by
    rw [centralOriginalOrdinaryComplexGenericMatrix_restriction]
    have h := scalarSymplecticCayley_map
      (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom (compactComplexDefiningMatrix n)
    exact (congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R ↦ M.toBlocks₂₂) h).symm
  rw [← hC, centralOrdinaryUniversal_matrix_eq_fiberAssembly]
  exact centralOrdinaryNative_fiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)

private theorem one_sub_i_ne_zero : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

private theorem paired_complex_square {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) :
    let B := (centralPairedMatrix s hs).map (algebraMap ℝ ℂ)
    B * B = 1 := by
  intro B
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ))
    (centralPairedMatrix_square s hs)
  simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using h

/-- The change from the ordinary fibre coordinates to the native
defining coordinates, normalized to fix the unpaired axes. -/
def centralOrdinaryNativeFrame {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) :
    Matrix.GeneralLinearGroup (Fin n) ℂ := by
  let B := (centralPairedMatrix s hs).map (algebraMap ℝ ℂ)
  let z : ℂ := 1 - Complex.I
  have hz : z ≠ 0 := one_sub_i_ne_zero
  have hB : B * B = 1 := paired_complex_square s hs
  have h (i : ℂ) (hi : i * i = -1) :
      (1 - i • B) * ((1 / 2 : ℂ) • (1 + i • B)) = 1 := by
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, hB]
    match_scalars <;> ring_nf
    rw [(pow_two i).trans hi]
    norm_num
  refine ⟨z⁻¹ • (1 - Complex.I • B), z • ((1 / 2 : ℂ) • (1 + Complex.I • B)), ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul]
    exact h Complex.I Complex.I_mul_I
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul]
    rw [Matrix.smul_mul, ← Matrix.mul_smul]
    simpa only [neg_smul, sub_neg_eq_add, sub_eq_add_neg, neg_neg] using
      h (-Complex.I) (by simpa only [neg_mul_neg] using Complex.I_mul_I)

theorem centralOrdinaryNativeFrame_unpaired {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
    (i : Fin n) (hi : s ≤ i.val ∧ i.val < n - s) :
    (centralOrdinaryNativeFrame s hs).val.mulVec (Pi.basisFun ℂ (Fin n) i) =
      Pi.basisFun ℂ (Fin n) i := by
  let B := (centralPairedMatrix s hs).map (algebraMap ℝ ℂ)
  have hfix : centralPairedAxes s hs i = i := by
    rw [centralPairedAxes_apply, if_neg (by omega)]
  have hB : B.mulVec (Pi.basisFun ℂ (Fin n) i) = Pi.basisFun ℂ (Fin n) i := by
    ext j
    rw [Pi.basisFun_apply, Matrix.mulVec_single,
      show MulOpposite.op (1 : ℂ) = 1 from rfl, one_smul]
    change B j i = (Pi.single i (1 : ℂ) : Fin n → ℂ) j
    have he : centralPairedAxes s hs j = i ↔ j = i := by
      constructor
      · intro h
        exact (centralPairedAxes s hs).injective (h.trans hfix.symm)
      · rintro rfl
        exact hfix
    simp only [B, Matrix.map_apply, centralPairedMatrix_entry, he, apply_ite,
      map_one, map_zero, Pi.single_apply]
    split_ifs <;> rfl
  change ((1 - Complex.I)⁻¹ • (1 - Complex.I • B)).mulVec (Pi.basisFun ℂ (Fin n) i) = _
  have hvec : Pi.basisFun ℂ (Fin n) i - Complex.I • Pi.basisFun ℂ (Fin n) i =
      (1 - Complex.I) • Pi.basisFun ℂ (Fin n) i := by rw [sub_smul, one_smul]
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hB, hvec,
    inv_smul_smul₀ one_sub_i_ne_zero]

/-- The native frame intertwines the defining representation on the
ordinary Levi with the assembly of its full orthogonal fibre matrices. -/
theorem centralOrdinaryUniversal_native_frame {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) :
    let R := ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let T := (centralOrdinaryNativeFrame s hs).val.map (algebraMap ℂ R)
    let A := centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
    (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
      (centralOriginalOrdinaryComplexRestriction s hs)) * T = T * A := by
  intro R T A
  let B := (centralPairedMatrix s hs).map (algebraMap ℝ R)
  let U : Matrix (Fin n) (Fin n) R := 1 - Complex.I • B
  let V : Matrix (Fin n) (Fin n) R := (1 / 2 : ℂ) • (1 + Complex.I • B)
  let z : ℂ := 1 - Complex.I
  have hB : ((centralPairedMatrix s hs).map (algebraMap ℝ ℂ)).map (algebraMap ℂ R) = B := by
    ext i j
    exact IsScalarTower.algebraMap_apply ℝ ℂ R _
  have hsmul (w : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
      (w • M).map (algebraMap ℂ R) = w • M.map (algebraMap ℂ R) :=
    Matrix.map_smul _ w ((Algebra.ofId ℂ R).toLinearMap.map_smul w) M
  have hT : T = z⁻¹ • U := by
    change ((z⁻¹ • (1 - Complex.I • (centralPairedMatrix s hs).map (algebraMap ℝ ℂ)) :
      Matrix (Fin n) (Fin n) ℂ)).map (algebraMap ℂ R) = _
    rw [hsmul, Matrix.map_sub _ (map_sub (algebraMap ℂ R)), hsmul, hB,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hTi : ((centralOrdinaryNativeFrame s hs)⁻¹).val.map (algebraMap ℂ R) = z • V := by
    change ((z • ((1 / 2 : ℂ) • (1 + Complex.I • (centralPairedMatrix s hs).map (algebraMap ℝ ℂ))) :
      Matrix (Fin n) (Fin n) ℂ)).map (algebraMap ℂ R) = _
    rw [hsmul, hsmul, Matrix.map_add _ (map_add (algebraMap ℂ R)), hsmul, hB,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hVU : V * U = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.map (algebraMap ℂ R))
      (centralOrdinaryNativeFrame s hs).inv_mul
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hTi,
      show ((centralOrdinaryNativeFrame s hs).val.map (algebraMap ℂ R)) = z⁻¹ • U from hT,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ one_sub_i_ne_zero, one_smul] at h
    exact h
  have hA : (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
      (centralOriginalOrdinaryComplexRestriction s hs)) = U * A * V :=
    centralOrdinaryUniversal_native_matrix s hs
  rw [hA, hT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (U * A), hVU, Matrix.mul_one]

/-- The determinant of the assembled compact matrix is the product
of the determinants on its split-axis fibres. -/
theorem centralOrdinaryCompactFiberAssembly_det
    {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {R : Type*} [CommRing R] [Algebra ℝ R]
    (F : ∀ q : Fin (n - s),
      Matrix {i : Fin n // centralSplitAxis s hs i = q}
        {i : Fin n // centralSplitAxis s hs i = q} R) :
    (centralOrdinaryCompactFiberAssembly s hs F).det = ∏ q, (F q).det := by
  let A := centralOrdinaryCompactFiberAssembly s hs F
  have h : A.BlockTriangular (centralSplitAxis s hs) := by
    intro i j hij
    let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
    change Matrix.blockDiagonal' F (e.symm i) (e.symm j) = 0
    exact Matrix.blockDiagonal'_apply_ne F (e.symm i).2 (e.symm j).2 (ne_of_gt hij)
  rw [h.det_fintype]
  apply Finset.prod_congr rfl
  intro q _
  exact congrArg Matrix.det (centralOrdinaryCompactFiberAssembly_submatrix s hs F q)

/-- The determinant character of the original defining compact action
restricts to the product of the determinant characters of its
orthogonal fibres. -/
theorem centralOrdinaryUniversal_native_det {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) :
    (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
      (centralOriginalOrdinaryComplexRestriction s hs)).det =
      ∏ q, (centralOrdinaryComplexFiberCoefficient s hs q).det := by
  let R := ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let C := (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
    (centralOriginalOrdinaryComplexRestriction s hs))
  let A := centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
  let T := (centralOrdinaryNativeFrame s hs).val.map (algebraMap ℂ R)
  let V := ((centralOrdinaryNativeFrame s hs)⁻¹).val.map (algebraMap ℂ R)
  have h : C * T = T * A := centralOrdinaryUniversal_native_frame s hs
  have hTV : T * V = 1 := by
    have h' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.map (algebraMap ℂ R))
      (centralOrdinaryNativeFrame s hs).mul_inv
    simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using h'
  have hD : C.det * T.det = T.det * A.det := by
    simpa only [Matrix.det_mul] using congrArg Matrix.det h
  have hu : T.det * V.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hTV
  change C.det = _
  calc
    C.det = (C.det * T.det) * V.det := by rw [mul_assoc, hu, mul_one]
    _ = A.det := by rw [hD, mul_comm T.det A.det, mul_assoc, hu, mul_one]
    _ = _ := centralOrdinaryCompactFiberAssembly_det s hs _

end ClassicalFPP.SectionFour
