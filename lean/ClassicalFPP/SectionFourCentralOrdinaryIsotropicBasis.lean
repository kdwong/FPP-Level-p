import ClassicalFPP.SectionFourCentralOrdinaryNativeBasis

/-! A single defining basis using the two isotropic axes on every paired plane. -/

noncomputable section

open Matrix Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
local notation "R" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "Fibre" => fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q}
local notation "B" => centralOrdinaryNativeBasis s hs

private def realPlaneIsotropicUnit : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  ⟨RealPlane.planeIsotropicChange, RealPlane.planeIsotropicChangeInverse,
    mul_eq_one_comm.mp RealPlane.planeIsotropicChange_inverse_mul,
    RealPlane.planeIsotropicChange_inverse_mul⟩

/-- The isotropic change of basis on a paired fibre and the identity on
an unpaired fibre. -/
def centralOrdinaryFibreIsotropicUnit (q : Fin (n - s)) :
    Matrix.GeneralLinearGroup (Fibre q) ℂ :=
  if hq : q.val < s then
    Units.map (Matrix.reindexRingEquiv ℂ (centralOrdinaryPlaneIndex s hs q hq)).toMonoidHom
      realPlaneIsotropicUnit
  else 1

private def assemblyRingHom (T : Type*) [CommRing T] :
    (∀ q, Matrix (Fibre q) (Fibre q) T) →+* Matrix (Fin n) (Fin n) T :=
  (Matrix.reindexRingEquiv T (Equiv.sigmaFiberEquiv (centralSplitAxis s hs))).toRingHom.comp
    (Matrix.blockDiagonal'RingHom (Fibre) T)

private def centralOrdinaryIsotropicUnit : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Units.map (assemblyRingHom s hs ℂ).toMonoidHom
    ⟨fun q ↦ (centralOrdinaryFibreIsotropicUnit s hs q).val,
      fun q ↦ ((centralOrdinaryFibreIsotropicUnit s hs q)⁻¹).val,
      funext fun q ↦ (centralOrdinaryFibreIsotropicUnit s hs q).mul_inv,
      funext fun q ↦ (centralOrdinaryFibreIsotropicUnit s hs q).inv_mul⟩

/-- The original compact defining basis with isotropic vectors on
the paired fibres and the original coordinate vectors on the lines. -/
def centralOrdinaryIsotropicBasis : Basis (Fin n) ℂ (Fin n → ℂ) :=
  (B).map (Matrix.GeneralLinearGroup.toLin' (B) (centralOrdinaryIsotropicUnit s hs)).toLinearEquiv

private theorem toLin'_apply_basis
    (B₀ : Basis (Fin n) ℂ (Fin n → ℂ))
    (W : Matrix.GeneralLinearGroup (Fin n) ℂ) (j : Fin n) :
    (Matrix.GeneralLinearGroup.toLin' B₀ W).toLinearEquiv (B₀ j) =
      B₀.equivFun.symm (W.val.col j) := by
  have hj : ((Finsupp.single j (1 : ℂ) : Fin n →₀ ℂ) : Fin n → ℂ) = Pi.single j 1 := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [Matrix.GeneralLinearGroup.toLin'_apply, B₀.repr_self, hj, Matrix.mulVec_single,
    show MulOpposite.op (1 : ℂ) = 1 from rfl, one_smul, Basis.equivFun_symm_apply,
    Fintype.linearCombination_apply]

private theorem isotropicBasis_change :
    (B).toMatrix (centralOrdinaryIsotropicBasis s hs) = (centralOrdinaryIsotropicUnit s hs).val := by
  ext i j
  rw [Basis.toMatrix_apply, centralOrdinaryIsotropicBasis, Basis.map_apply, toLin'_apply_basis]
  change ((B).equivFun ((B).equivFun.symm ((centralOrdinaryIsotropicUnit s hs).val.col j))) i =
    (centralOrdinaryIsotropicUnit s hs).val i j
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem isotropicBasis_change_inverse :
    (centralOrdinaryIsotropicBasis s hs).toMatrix (B) = ((centralOrdinaryIsotropicUnit s hs)⁻¹).val := by
  let X := (centralOrdinaryIsotropicBasis s hs).toMatrix (B)
  let T := centralOrdinaryIsotropicUnit s hs
  have h : X * T.val = 1 := by
    change (centralOrdinaryIsotropicBasis s hs).toMatrix (B) * (centralOrdinaryIsotropicUnit s hs).val = 1
    rw [← isotropicBasis_change s hs, Basis.toMatrix_mul_toMatrix_flip]
  change X = (T⁻¹).val
  calc
    X = X * (T.val * (T⁻¹).val) := by rw [T.mul_inv, Matrix.mul_one]
    _ = (T⁻¹).val := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

theorem centralOrdinaryIsotropicBasis_unpaired
    (q : centralOrdinaryLineIndices (n := n) s) :
    let i := (centralOrdinaryLineAxis s hs q).val
    centralOrdinaryIsotropicBasis s hs i = Pi.basisFun ℂ (Fin n) i := by
  intro i
  have hi : s ≤ i.val ∧ i.val < n - s := ⟨q.property, q.val.isLt⟩
  rw [centralOrdinaryIsotropicBasis, Basis.map_apply, toLin'_apply_basis,
    ← centralOrdinaryNativeBasis_unpaired s hs i hi]
  apply (B).equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  let F := fun q ↦ (centralOrdinaryFibreIsotropicUnit s hs q).val
  change (centralOrdinaryCompactFiberAssembly s hs F) j i = _
  rw [centralFiberAssembly_residual_column s hs F i j hi, Basis.equivFun_self]
  have hF : (centralOrdinaryCompactFiberAssembly s hs F) i i = 1 := by
    have h := centralOrdinaryCompactFiberAssembly_submatrix s hs F q.val
    have hi₀ := congrFun (congrFun h (centralOrdinaryLineAxis s hs q)) (centralOrdinaryLineAxis s hs q)
    change (centralOrdinaryCompactFiberAssembly s hs F) i i = F q.val _ _ at hi₀
    rw [hi₀]
    change (centralOrdinaryFibreIsotropicUnit s hs q.val).val _ _ = _
    rw [centralOrdinaryFibreIsotropicUnit, dif_neg (not_lt_of_ge q.prop)]
    simp
  by_cases h : i = j
  · subst j
    simp [hF]
  · simp [h, Ne.symm h]

/-- In the isotropic basis the full defining coefficient matrix is
assembled from the fibre matrices conjugated by their isotropic changes. -/
theorem centralOrdinaryIsotropicBasis_coefficients :
    letI := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
    coefficientMatrix (C := R) (centralOrdinaryIsotropicBasis s hs) =
      centralOrdinaryCompactFiberAssembly s hs (fun q ↦
        ((centralOrdinaryFibreIsotropicUnit s hs q)⁻¹).val.map (algebraMap ℂ R) *
          centralOrdinaryComplexFiberCoefficient s hs q *
          (centralOrdinaryFibreIsotropicUnit s hs q).val.map (algebraMap ℂ R)) := by
  let _ := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
  let f : ℂ →ₐ[ℝ] R := IsScalarTower.toAlgHom ℝ ℂ R
  rw [coefficientMatrix_change_basis (B), isotropicBasis_change_inverse, isotropicBasis_change,
    centralOrdinaryNativeBasis_coefficients]
  change ((centralOrdinaryCompactFiberAssembly s hs _).map f) *
    centralOrdinaryCompactFiberAssembly s hs _ * ((centralOrdinaryCompactFiberAssembly s hs _).map f) = _
  rw [centralOrdinaryCompactFiberAssembly_map s hs f, centralOrdinaryCompactFiberAssembly_map s hs f]
  let E := assemblyRingHom s hs R
  let X := fun q ↦ ((centralOrdinaryFibreIsotropicUnit s hs q)⁻¹).val.map f
  let M := centralOrdinaryComplexFiberCoefficient s hs
  let Y := fun q ↦ (centralOrdinaryFibreIsotropicUnit s hs q).val.map f
  have hm : E (X * M * Y) = E X * E M * E Y :=
    (E.map_mul (X * M) Y).trans (congrArg (fun T ↦ T * E Y) (E.map_mul X M))
  exact hm.symm

/-- On each paired fibre the new basis has the defining isotropic coaction. -/
theorem centralOrdinaryIsotropicBasis_plane_coaction
    (q : Fin (n - s)) (hq : q.val < s) (u : Fin 2) :
    let d := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
    let v (t : Fin 2) := centralOrdinaryIsotropicBasis s hs
      (centralOrdinaryPlaneIndex s hs q hq t).val
    d.coact (v u) = ∑ t : Fin 2, v t ⊗ₜ[ℂ]
      centralOrdinaryPlaneIsotropicCoordinate s hs q hq (RealPlane.planeOrthogonalGenericMatrix t u) := by
  intro d v
  let _ := d
  let e := centralOrdinaryPlaneIndex s hs q hq
  let σ := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  let F := fun r ↦
    ((centralOrdinaryFibreIsotropicUnit s hs r)⁻¹).val.map (algebraMap ℂ R) *
      centralOrdinaryComplexFiberCoefficient s hs r *
      (centralOrdinaryFibreIsotropicUnit s hs r).val.map (algebraMap ℂ R)
  have hg (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (((Matrix.reindexRingEquiv ℂ e) M).map (algebraMap ℂ R)).submatrix e e =
        M.map (algebraMap ℂ R) := by
    ext i j
    change algebraMap ℂ R (M (e.symm (e i)) (e.symm (e j))) = algebraMap ℂ R (M i j)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hU : centralOrdinaryFibreIsotropicUnit s hs q =
      Units.map (Matrix.reindexRingEquiv ℂ e).toMonoidHom realPlaneIsotropicUnit := by
    rw [centralOrdinaryFibreIsotropicUnit, dif_pos hq]
  have hF : (F q).submatrix e e =
      RealPlane.planeOrthogonalGenericMatrix.map (centralOrdinaryPlaneIsotropicCoordinate s hs q hq) := by
    rw [centralOrdinaryPlaneIsotropicCoordinate_matrix]
    change (((centralOrdinaryFibreIsotropicUnit s hs q)⁻¹).val.map (algebraMap ℂ R) *
      centralOrdinaryComplexFiberCoefficient s hs q *
      (centralOrdinaryFibreIsotropicUnit s hs q).val.map (algebraMap ℂ R)).submatrix e e = _
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e, hU]
    change (((Matrix.reindexRingEquiv ℂ e) RealPlane.planeIsotropicChangeInverse).map
      (algebraMap ℂ R)).submatrix e e * centralOrdinaryPlaneCompactCoefficient s hs q hq *
      (((Matrix.reindexRingEquiv ℂ e) RealPlane.planeIsotropicChange).map (algebraMap ℂ R)).submatrix e e = _
    rw [hg, hg]
  change d.coact (centralOrdinaryIsotropicBasis s hs (e u).val) = _
  rw [coact_basis_eq_sum_coefficientMatrix, centralOrdinaryIsotropicBasis_coefficients s hs]
  change (∑ j : Fin n, centralOrdinaryIsotropicBasis s hs j ⊗ₜ[ℂ]
    Matrix.blockDiagonal' F (σ.symm j) (σ.symm (e u).val)) = _
  rw [← σ.sum_comp, Fintype.sum_sigma]
  have hu : σ.symm (e u).val = ⟨q, e u⟩ := σ.symm_apply_eq.mpr rfl
  simp only [Equiv.symm_apply_apply]
  rw [hu, Finset.sum_eq_single q]
  · rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro t _
    rw [Matrix.blockDiagonal'_apply_eq]
    exact congrArg (fun b : R ↦ v t ⊗ₜ[ℂ] b) (congrFun (congrFun hF t) u)
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.blockDiagonal'_apply_ne F i (e u) hr, TensorProduct.tmul_zero]
  · simp

/-- The isotropic change of basis fixes the coaction on every unpaired line. -/
theorem centralOrdinaryIsotropicBasis_line_coaction (q : centralOrdinaryLineIndices (n := n) s) :
    let d := corestrictRationalComodule (φ).toCoalgHom (centralNativeCompactDefining n)
    let i := (centralOrdinaryLineAxis s hs q).val
    d.coact (centralOrdinaryIsotropicBasis s hs i) =
      centralOrdinaryIsotropicBasis s hs i ⊗ₜ[ℂ] (centralOrdinaryLineCharacter s hs q : R) := by
  intro d i
  have hi : s ≤ i.val ∧ i.val < n - s := ⟨q.property, q.val.isLt⟩
  rw [centralOrdinaryIsotropicBasis_unpaired s hs q, ← centralOrdinaryNativeBasis_unpaired s hs i hi]
  exact centralOrdinaryNativeBasis_line_coaction s hs q

end ClassicalFPP.SectionFour
