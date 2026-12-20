import ClassicalFPP.SectionFourCentralOrdinaryNativeMatrix
import ClassicalFPP.SectionFourCentralRationalCharacters
import ClassicalFPP.SectionFourCentralOrdinaryPlaneIsotropic
import ClassicalFPP.SectionFourCentralOrdinaryLineCharacters
import ClassicalFPP.RationalCoefficientBasisChange

/-! The defining coaction in the ordinary split-axis basis. -/

noncomputable section

open Matrix Module TauCeti.Comodule TauCeti.GeneralLinear ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
local notation "R" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "b" => Pi.basisFun ℂ (Fin n)
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs

/-- The original defining representation in the basis obtained from
the ordinary real fibre frame. -/
def centralOrdinaryNativeBasis : Basis (Fin n) ℂ (Fin n → ℂ) :=
  (b).map (Matrix.GeneralLinearGroup.toLin (centralOrdinaryNativeFrame s hs)).toLinearEquiv

theorem centralOrdinaryNativeBasis_unpaired (i : Fin n) (hi : s ≤ i.val ∧ i.val < n - s) :
    centralOrdinaryNativeBasis s hs i = b i := by
  rw [centralOrdinaryNativeBasis, Basis.map_apply]
  exact centralOrdinaryNativeFrame_unpaired s hs i hi

private theorem nativeBasis_change :
    (b).toMatrix (centralOrdinaryNativeBasis s hs) = (centralOrdinaryNativeFrame s hs).val := by
  ext i j
  change ((centralOrdinaryNativeFrame s hs).val.mulVec (b j)) i =
    (centralOrdinaryNativeFrame s hs).val i j
  rw [Pi.basisFun_apply, Matrix.mulVec_single,
    show MulOpposite.op (1 : ℂ) = 1 from rfl, one_smul]
  rfl

private theorem nativeBasis_change_inverse :
    (centralOrdinaryNativeBasis s hs).toMatrix (b) = ((centralOrdinaryNativeFrame s hs)⁻¹).val := by
  let X := (centralOrdinaryNativeBasis s hs).toMatrix (b)
  let T := centralOrdinaryNativeFrame s hs
  have h : X * T.val = 1 := by
    change (centralOrdinaryNativeBasis s hs).toMatrix (b) * (centralOrdinaryNativeFrame s hs).val = 1
    rw [← nativeBasis_change s hs, Basis.toMatrix_mul_toMatrix_flip]
  change X = (T⁻¹).val
  calc
    X = X * (T.val * (T⁻¹).val) := by rw [T.mul_inv, Matrix.mul_one]
    _ = (T⁻¹).val := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem nativeRestricted_coefficients :
    letI := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
    coefficientMatrix (C := R) (b) = ((compactUniversalCayleyMatrix n).toBlocks₂₂).map (φ) := by
  let _ := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_def]
  change TensorProduct.lid ℂ R
      (TensorProduct.map ((b).coord i) LinearMap.id (TensorProduct.map LinearMap.id (φ).toLinearMap
        ((centralNativeCompactDefining n).coact (b j)))) = _
  rw [centralNativeCompactDefining_coact_basis, map_sum, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.map_apply]
    rfl
  · intro j' _ hj'
    simp [hj']
  · simp

/-- In the ordinary fibre basis the rational defining coaction is the
direct sum of the actual orthogonal fibre matrices. -/
theorem centralOrdinaryNativeBasis_coefficients :
    letI := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
    coefficientMatrix (C := R) (centralOrdinaryNativeBasis s hs) =
      centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs) := by
  let _ := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
  let T := (centralOrdinaryNativeFrame s hs).val.map (algebraMap ℂ R)
  let V := ((centralOrdinaryNativeFrame s hs)⁻¹).val.map (algebraMap ℂ R)
  let A := centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
  let C := ((compactUniversalCayleyMatrix n).toBlocks₂₂).map (φ)
  have hC : C * T = T * A := centralOrdinaryUniversal_native_frame s hs
  have hVT : V * T = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.map (algebraMap ℂ R))
      (centralOrdinaryNativeFrame s hs).inv_mul
    simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using h
  rw [coefficientMatrix_change_basis (b) (centralOrdinaryNativeBasis s hs),
    nativeBasis_change, nativeBasis_change_inverse]
  have hcoeff : coefficientMatrix (C := R) (b) = C := nativeRestricted_coefficients s hs
  change V * coefficientMatrix (C := R) (b) * T = A
  rw [hcoeff, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hVT, one_mul]

/-- On each paired plane the isotropic coefficients are precisely those
used by the discrete-plane inducing representation. -/
theorem centralOrdinaryNativeBasis_plane_coefficients
    (q : Fin (n - s)) (hq : q.val < s) :
    letI := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
    let e (i : Fin 2) := (centralOrdinaryPlaneIndex s hs q hq i).val
    let M := (coefficientMatrix (C := R) (centralOrdinaryNativeBasis s hs)).submatrix e e
    RealPlane.planeIsotropicChangeInverse.map (algebraMap ℂ R) * M *
      RealPlane.planeIsotropicChange.map (algebraMap ℂ R) =
        RealPlane.planeOrthogonalGenericMatrix.map (centralOrdinaryPlaneIsotropicCoordinate s hs q hq) := by
  intro e M
  let _ := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
  have hM : M = centralOrdinaryPlaneCompactCoefficient s hs q hq := by
    change (coefficientMatrix (C := R) (centralOrdinaryNativeBasis s hs)).submatrix e e = _
    rw [centralOrdinaryNativeBasis_coefficients s hs]
    have h := centralOrdinaryCompactFiberAssembly_submatrix s hs
      (centralOrdinaryComplexFiberCoefficient s hs) q
    exact congrArg (fun A : Matrix {i : Fin n // centralSplitAxis s hs i = q}
        {i : Fin n // centralSplitAxis s hs i = q} R ↦
      A.submatrix (centralOrdinaryPlaneIndex s hs q hq) (centralOrdinaryPlaneIndex s hs q hq)) h
  rw [hM]
  exact (centralOrdinaryPlaneIsotropicCoordinate_matrix s hs q hq).symm

/-- On an unpaired line the defining coaction is the actual coordinate
sign and its basis vector is the original coordinate vector. -/
theorem centralOrdinaryNativeBasis_line_coaction (q : centralOrdinaryLineIndices (n := n) s) :
    let d := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
    let i := (centralOrdinaryLineAxis s hs q).val
    d.coact (centralOrdinaryNativeBasis s hs i) =
      centralOrdinaryNativeBasis s hs i ⊗ₜ[ℂ] (centralOrdinaryLineCharacter s hs q : R) := by
  intro d i
  let _ := d
  rw [coact_basis_eq_sum_coefficientMatrix, centralOrdinaryNativeBasis_coefficients s hs]
  have hi : s ≤ i.val ∧ i.val < n - s := ⟨q.property, q.val.isLt⟩
  let A := centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
  have h := centralOrdinaryCompactFiberAssembly_submatrix s hs
    (centralOrdinaryComplexFiberCoefficient s hs) q.val
  have hχ : A i i = (centralOrdinaryLineCharacter s hs q : R) :=
    congrFun (congrFun h (centralOrdinaryLineAxis s hs q)) (centralOrdinaryLineAxis s hs q)
  change (∑ j, centralOrdinaryNativeBasis s hs j ⊗ₜ[ℂ] A j i) = _
  rw [Finset.sum_eq_single i, hχ]
  · intro j _ hj
    have hzero : A j i = 0 := (centralFiberAssembly_residual_column s hs
      (centralOrdinaryComplexFiberCoefficient s hs) i j hi).trans (if_neg hj)
    rw [hzero, TensorProduct.tmul_zero]
  · simp

private theorem centralOrdinaryPlane_det (q : Fin (n - s)) (hq : q.val < s) :
    (centralOrdinaryComplexFiberCoefficient s hs q).det =
      centralOrdinaryPlaneIsotropicCoordinate s hs q hq RealPlane.planeOrthogonalGenericMatrix.det := by
  let g := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  let L := RealPlane.planeIsotropicChangeInverse.map (algebraMap ℂ R)
  let M := centralOrdinaryPlaneCompactCoefficient s hs q hq
  let U := RealPlane.planeIsotropicChange.map (algebraMap ℂ R)
  have hM : M.det = (centralOrdinaryComplexFiberCoefficient s hs q).det :=
    Matrix.det_submatrix_equiv_self (centralOrdinaryPlaneIndex s hs q hq) _
  have hLU : L.det * U.det = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ (A.map (algebraMap ℂ R)).det)
      RealPlane.planeIsotropicChange_inverse_mul
    simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.det_mul, Matrix.det_one] using h
  have h := congrArg Matrix.det (centralOrdinaryPlaneIsotropicCoordinate_matrix s hs q hq)
  change (RealPlane.planeOrthogonalGenericMatrix.map g).det = (L * M * U).det at h
  have hg := g.toAlgHom.map_det RealPlane.planeOrthogonalGenericMatrix
  change g RealPlane.planeOrthogonalGenericMatrix.det = (RealPlane.planeOrthogonalGenericMatrix.map g).det at hg
  rw [← hg, Matrix.det_mul, Matrix.det_mul, mul_comm L.det M.det, mul_assoc,
    hLU, mul_one, hM] at h
  exact h.symm

private theorem centralOrdinaryLine_det (q : centralOrdinaryLineIndices (n := n) s) :
    (centralOrdinaryComplexFiberCoefficient s hs q.val).det = (centralOrdinaryLineCharacter s hs q : R) := by
  let i := centralOrdinaryLineAxis s hs q
  let _ : Unique {i : Fin n // centralSplitAxis s hs i = q.val} :=
    ⟨⟨i⟩, centralOrdinaryLineAxis_unique s hs q⟩
  exact Matrix.det_unique _

/-- The determinant twist on the ordinary Levi is the product of the
plane determinants and the signs of all unpaired real lines. -/
theorem centralOrdinaryUniversal_native_det_planes_lines :
    (((compactUniversalCayleyMatrix n).toBlocks₂₂).map (φ)).det =
      (∏ q : {q : Fin (n - s) // q.val < s},
        centralOrdinaryPlaneIsotropicCoordinate s hs q.val q.prop RealPlane.planeOrthogonalGenericMatrix.det) *
      ∏ q : centralOrdinaryLineIndices (n := n) s, (centralOrdinaryLineCharacter s hs q : R) := by
  rw [centralOrdinaryUniversal_native_det s hs,
    ← Fintype.prod_subtype_mul_prod_subtype (fun q : Fin (n - s) ↦ q.val < s)]
  congr 1
  · exact Finset.prod_congr rfl (fun q _ ↦ centralOrdinaryPlane_det s hs q.val q.prop)
  · let e : {q : Fin (n - s) // ¬q.val < s} ≃ centralOrdinaryLineIndices (n := n) s :=
      Equiv.subtypeEquivRight fun _ ↦ not_lt
    exact Fintype.prod_equiv e _ _ (fun q ↦ centralOrdinaryLine_det s hs (e q))

end ClassicalFPP.SectionFour
