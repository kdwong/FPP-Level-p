import ClassicalFPP.SectionFourOrdinaryFlagCompactIntersection
import ClassicalFPP.RealMatrixLogDet

/-! Logarithmic determinants of the graded quotients of the original
real symplectic flag. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s : ℕ} (hs : 2 * s ≤ n)

local notation "Idx" => Fin n ⊕ Fin n
local notation "Sp" => Matrix.symplecticGroup (Fin n) ℝ
local notation "C" => centralRealCartanChange s hs

private abbrev flatWeight (x : Fin n → ℝ) :=
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) x

/-- The indices of a graded quotient of the defining flag. -/
abbrev OrdinaryFlagGrade (x : Fin n → ℝ) (a : ℝ) :=
  {i : Idx // flatWeight x i = a}

local notation "M" => Matrix Idx Idx ℝ

private theorem flagFrame_matrix (g : Sp) :
    (MulAut.conj ((C)⁻¹) g).val = ((C)⁻¹).val * g.val * (C).val := by
  change ((C)⁻¹).val * g.val * (((C)⁻¹)⁻¹).val = _
  rw [inv_inv]

/-- Matrix action of the real symplectic parabolic on a graded quotient
of the prescribed split flag. -/
private def flagGradeMatrix (x : Fin n → ℝ) (a : ℝ) :
    (centralRealSplitFlagParabolic hs x) →* Matrix (OrdinaryFlagGrade x a) (OrdinaryFlagGrade x a) ℝ where
  toFun g := (MulAut.conj ((C)⁻¹) g.val).val.submatrix Subtype.val Subtype.val
  map_one' := by
    change (MulAut.conj ((C)⁻¹) (1 : Sp)).val.submatrix Subtype.val Subtype.val = 1
    rw [map_one]
    exact Matrix.submatrix_one Subtype.val Subtype.val_injective
  map_mul' g h := by
    let u := MulAut.conj ((C)⁻¹)
    change (u (g.val * h.val)).val.submatrix Subtype.val Subtype.val = _
    rw [map_mul]
    ext i j
    let f : Idx → ℝ := fun k ↦ (u g.val).val i.val k * (u h.val).val k j.val
    let S : Finset Idx := Finset.univ.filter (fun k ↦ flatWeight x k = a)
    have hS (k : Idx) : k ∈ S ↔ flatWeight x k = a := by simp [S]
    change (∑ k, f k) = ∑ k : OrdinaryFlagGrade x a, f k.val
    have hg : (u g.val).val.BlockTriangular (fun k ↦ -flatWeight x k) := by
      rw [flagFrame_matrix hs]
      exact (centralRealSplitFlagParabolic_mem hs x g.val).mp g.property
    have hh : (u h.val).val.BlockTriangular (fun k ↦ -flatWeight x k) := by
      rw [flagFrame_matrix hs]
      exact (centralRealSplitFlagParabolic_mem hs x h.val).mp h.property
    have hf : ∑ k ∈ S, f k = ∑ k, f k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      rcases lt_or_gt_of_ne (fun h ↦ hk ((hS k).mpr h)) with hk' | hk'
      · have hzero := hh (i := k) (j := j.val) (neg_lt_neg (j.property.symm ▸ hk'))
        change (u g.val).val i.val k * (u h.val).val k j.val = 0
        rw [hzero, mul_zero]
      · have hzero := hg (i := i.val) (j := k) (neg_lt_neg (i.property.symm ▸ hk'))
        change (u g.val).val i.val k * (u h.val).val k j.val = 0
        rw [hzero, zero_mul]
    exact hf.symm.trans (Finset.sum_subtype S hS f)

/-- The original real flag parabolic acts on each graded quotient of its
defining flag by an invertible matrix. -/
def centralFlagGradeGeneralLinear (x : Fin n → ℝ) (a : ℝ) :
    centralRealSplitFlagParabolic hs x →* Matrix.GeneralLinearGroup (OrdinaryFlagGrade x a) ℝ :=
  (flagGradeMatrix hs x a).toHomUnits

theorem centralFlagGradeGeneralLinear_matrix (x : Fin n → ℝ) (a : ℝ)
    (g : centralRealSplitFlagParabolic hs x) :
    (centralFlagGradeGeneralLinear hs x a g).val =
      (((C)⁻¹).val * g.val.val * (C).val).submatrix Subtype.val Subtype.val :=
  congrArg (fun A : M ↦ A.submatrix Subtype.val Subtype.val) (flagFrame_matrix hs g.val)

/-- The determinant character on a graded quotient, written additively
by taking the logarithm of its absolute value. -/
def centralFlagGradeLogAbsDet (x : Fin n → ℝ) (a : ℝ) : (centralRealSplitFlagParabolic hs x) →* Multiplicative ℝ :=
  (MatrixNormalization.logAbsDet (n := OrdinaryFlagGrade x a)).comp (centralFlagGradeGeneralLinear hs x a)

theorem centralFlagGradeLogAbsDet_apply (x : Fin n → ℝ) (a : ℝ) (g : centralRealSplitFlagParabolic hs x) :
    (centralFlagGradeLogAbsDet hs x a g).toAdd =
      Real.log ((((C)⁻¹).val * g.val.val * (C).val).submatrix
        (Subtype.val : (OrdinaryFlagGrade x a) → Idx) Subtype.val).det := by
  change Real.log ((MulAut.conj ((C)⁻¹) g.val).val.submatrix
    (Subtype.val : (OrdinaryFlagGrade x a) → Idx) Subtype.val).det = _
  rw [flagFrame_matrix hs]

/-- Relabelling a graded quotient preserves its logarithmic determinant. -/
theorem centralFlagGradeLogAbsDet_reindex {J : Type*} [Fintype J] [DecidableEq J]
    (x : Fin n → ℝ) (a : ℝ) (p : centralRealSplitFlagParabolic hs x)
    (e : J ≃ OrdinaryFlagGrade x a) :
    (centralFlagGradeLogAbsDet hs x a p).toAdd =
      Real.log ((centralFlagGradeGeneralLinear hs x a p).val.submatrix e e).det := by
  rw [Matrix.det_submatrix_equiv_self, centralFlagGradeGeneralLinear_matrix,
    centralFlagGradeLogAbsDet_apply]

/-- The logarithmic determinant on a graded quotient is continuous in
the defining matrix of the flag stabilizer. -/
theorem centralFlagGradeLogAbsDet_continuous {D : Type*} [TopologicalSpace D]
    (x : Fin n → ℝ) (a : ℝ) (g : D → centralRealSplitFlagParabolic hs x)
    (hg : Continuous (fun p ↦ ((C)⁻¹).val * (g p).val.val * (C).val)) :
    Continuous (fun p ↦ (centralFlagGradeLogAbsDet hs x a (g p)).toAdd) := by
  simp only [centralFlagGradeLogAbsDet_apply]
  have hd := (hg.matrix_submatrix (Subtype.val : OrdinaryFlagGrade x a → Idx) Subtype.val).matrix_det
  refine continuous_iff_continuousAt.mpr fun p ↦ (Real.continuousAt_log ?_).comp hd.continuousAt
  rw [← flagFrame_matrix hs (g p)]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp ((flagGradeMatrix hs x a).toHomUnits (g p)).isUnit).ne_zero

/-- On the compact intersection the determinant of each graded quotient
has absolute value one. -/
theorem centralFlagGradeLogAbsDet_eq_zero_of_orthogonal (x : Fin n → ℝ) (a : ℝ)
    (g : centralRealSplitFlagParabolic hs x)
    (hg : g.val.val.transpose * g.val.val = 1) :
    (centralFlagGradeLogAbsDet hs x a g).toAdd = 0 := by
  let c : symplecticOrthogonalSubgroup (Fin n) := ⟨C,
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr (centralRealCartanChange_orthogonal s hs)⟩
  let k : symplecticOrthogonalSubgroup (Fin n) := ⟨g.val, (Matrix.mem_orthogonalGroup_iff' _ _).mpr hg⟩
  let u := MulAut.conj ((C)⁻¹)
  let T := (u g.val).val
  have hT : T.transpose * T = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp (c⁻¹ * k * c).property
    change (((C)⁻¹).val * g.val.val * (C).val).transpose *
      (((C)⁻¹).val * g.val.val * (C).val) = 1 at h
    change (u g.val).val.transpose * (u g.val).val = 1
    rw [flagFrame_matrix hs]
    exact h
  have hi : (u (g⁻¹).val).val = T.transpose := by
    change (u (g.val⁻¹)).val = _
    rw [map_inv]
    have h : T * ((u g.val)⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel (u g.val))
    calc
      ((u g.val)⁻¹).val = (T.transpose * T) * ((u g.val)⁻¹).val := by rw [hT, Matrix.one_mul]
      _ = T.transpose := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  let B := (flagGradeMatrix hs x a).toHomUnits
  have hBt : (B (g⁻¹)).val = (B g).val.transpose := by
    change (u (g⁻¹).val).val.submatrix Subtype.val Subtype.val =
      ((u g.val).val.submatrix Subtype.val Subtype.val).transpose
    rw [hi]
    rfl
  apply MatrixNormalization.logAbsDet_eq_zero_of_orthogonal (B g)
  rw [← hBt, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

private def flagGradeRestriction (x : Fin n → ℝ) (a : ℝ) :
    M →ₗ[ℝ] Matrix (OrdinaryFlagGrade x a) (OrdinaryFlagGrade x a) ℝ where
  toFun X := X.submatrix Subtype.val Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The logarithmic determinant on each graded quotient differentiates
to the trace of the corresponding diagonal block. -/
theorem centralFlagGradeLogAbsDet_hasDerivAt_curve (x : Fin n → ℝ) (a : ℝ)
    (g : ℝ → centralRealSplitFlagParabolic hs x) (X : M) (h₀ : g 0 = 1)
    (hX : HasDerivAt (fun t ↦ ((C)⁻¹).val * (g t).val.val * (C).val) X 0) :
    HasDerivAt (fun t ↦ (centralFlagGradeLogAbsDet hs x a (g t)).toAdd)
      (∑ i : OrdinaryFlagGrade x a, X i.val i.val) 0 := by
  let A : ℝ → M := fun t ↦ ((C)⁻¹).val * (g t).val.val * (C).val
  let r := flagGradeRestriction x a
  have hA : A 0 = 1 := by
    change ((C)⁻¹).val * (g 0).val.val * (C).val = 1
    rw [h₀]
    change ((C)⁻¹).val * 1 * (C).val = 1
    rw [Matrix.mul_one]
    exact congrArg Subtype.val (inv_mul_cancel (C))
  have hr : r 1 = 1 := Matrix.submatrix_one Subtype.val Subtype.val_injective
  have hd := MatrixNormalization.hasFDerivAt_log_det_one (n := OrdinaryFlagGrade x a)
  rw [← hr, ← hA] at hd
  have hc : HasFDerivAt (fun Y : M ↦ Real.log (r Y).det)
      (((Matrix.traceLinearMap (OrdinaryFlagGrade x a) ℝ ℝ).comp r).toContinuousLinearMap) (A 0) :=
    hd.comp (A 0) r.toContinuousLinearMap.hasFDerivAt
  have hf : (fun t ↦ (centralFlagGradeLogAbsDet hs x a (g t)).toAdd) =
      fun t ↦ Real.log (r (A t)).det := funext fun t ↦ centralFlagGradeLogAbsDet_apply hs x a (g t)
  rw [hf]
  exact hc.comp_hasDerivAt 0 hX

end ClassicalFPP.SectionFour
