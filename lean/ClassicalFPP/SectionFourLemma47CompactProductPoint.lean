import ClassicalFPP.SectionFourLemma47UniversalCompactFactors
import ClassicalFPP.SectionFourLemma47FactorCompactAction
import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourOriginalPhaseCoordinates

/-! Compact points specified by their individual inducing factors. -/

noncomputable section

open Matrix WithConv Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

private def orthogonalUnit {I : Type} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ)
    (h : X.transpose * X = 1) : Matrix.GeneralLinearGroup I ℂ :=
  ⟨X, X.transpose, mul_eq_one_comm.mp h, h⟩

private theorem orthogonalUnit_mem {I : Type} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ)
    (h : X.transpose * X = 1) : (orthogonalUnit X h).val ∈ Matrix.orthogonalGroup I ℂ :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mpr h

private def planePointRealMatrix (p : planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  planeIsotropicChange * (planeOrthogonalGenericMatrix.map p) * planeIsotropicChangeInverse

private theorem planePointRealMatrix_orthogonal (p : planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ) :
    (planePointRealMatrix p).transpose * planePointRealMatrix p = 1 := by
  have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) planeOrthogonalCoordinateAlgebra ↦ X.map p)
    (bilinearStabilizerGenericMatrix_preserves planeOrthogonalIsotropicForm)
  have he (X : Matrix (Fin 2) (Fin 2) ℂ) :
      (X.map (algebraMap ℂ planeOrthogonalCoordinateAlgebra)).map p = X :=
    Matrix.ext fun i j ↦ p.commutes (X i j)
  simp only [Matrix.map_mul, Matrix.transpose_map, he] at h
  have h' (X : Matrix (Fin 2) (Fin 2) ℂ) : X.map (algebraMap ℂ ℂ) = X :=
    Matrix.ext fun i j ↦ Algebra.algebraMap_self_apply (X i j)
  have h0 := planeIsotropicChange_reverse_preserves (B := ℂ) (planeOrthogonalGenericMatrix.map p)
    (by simpa only [h', planeOrthogonalGenericMatrix] using h)
  simpa only [h', planePointRealMatrix] using h0

private theorem linePointRealMatrix_orthogonal (s : ℂ) (hs : s ^ 2 = 1) :
    (Matrix.diagonal fun _ : Fin 1 ↦ s).transpose * Matrix.diagonal (fun _ : Fin 1 ↦ s) = 1 := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  have he : i = j := Subsingleton.elim _ _
  subst j
  simpa [pow_two] using hs

variable {m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "W" => Fin j ⊕ Fin b

private def positiveCompactProductPoint (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) : (i : J₀) → Matrix.GeneralLinearGroup (I₀ i) ℂ
  | .inl i => orthogonalUnit (planePointRealMatrix (p i)) (planePointRealMatrix_orthogonal (p i))
  | .inr i => orthogonalUnit (Matrix.diagonal fun _ ↦ s i) (linePointRealMatrix_orthogonal (s i) (hs i))

/-- A residual compact point, a point on every discrete plane, and a
sign on every line determine a point of the indicated product. -/
def lemma47CompactProductPointData
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) : lemma47CompactBlockProduct (Z := Fin m) I₀ ℂ := by
  let Y := compactSymplecticDefiningPoints m (toConv q)
  have hY : Y.val.val ∈ Matrix.orthogonalGroup (Fin m ⊕ Fin m) ℂ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr ((mem_symplecticComplexCompact_iff Y.val).mp Y.property)
  refine ⟨(Y.val, positiveCompactProductPoint p s hs), hY, ?_⟩
  intro i
  cases i with
  | inl i => exact orthogonalUnit_mem _ _
  | inr i => exact orthogonalUnit_mem _ _

theorem lemma47CompactProductPointData_residual
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) :
    (lemma47CompactProductPointData q p s hs).val.1.val = (compactComplexDefiningMatrix m).map q :=
  compactSymplecticDefiningPoints_matrix m (toConv q)

theorem lemma47CompactProductPointData_plane
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) (i : Fin R) :
    ((lemma47CompactProductPointData q p s hs).val.2 (.inl i)).val =
      planeIsotropicChange * (planeOrthogonalGenericMatrix.map (p i)) * planeIsotropicChangeInverse := rfl

theorem lemma47CompactProductPointData_line
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) (i : W) :
    ((lemma47CompactProductPointData q p s hs).val.2 (.inr i)).val =
      Matrix.diagonal (fun _ : Fin 1 ↦ s i) := rfl

section Split

variable {n : ℕ} (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "S" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m

/-- The split compact point having the prescribed projections on all
inducing factors. -/
def lemma47SplitCompactProductPoint
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
    (q : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : Fin j ⊕ Fin b → ℂ) (hs : ∀ i, s i ^ 2 = 1) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ] ℂ :=
  (lemma47SplitCompactBlockPointsEquiv (T := ℂ) (Z := Fin m) (J := Lemma47SplitBlock R j b)
    (@lemma47SplitBlockAxes R j b) e d hd he).symm
    (lemma47CompactProductPointData q p s hs)

local notation "probe" => (lemma47SplitCompactProductPoint (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he)
local notation "blocks" => (lemma47SplitCompactBlockPointsEquiv (T := ℂ) (Z := Fin m) (J := J₀) I₀ e d hd he)

include e d hd he in
theorem lemma47SplitCompactProductPoint_data (q : S →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) :
    blocks (probe q p s hs) = lemma47CompactProductPointData q p s hs :=
  (blocks).apply_symm_apply (lemma47CompactProductPointData q p s hs)

include e d hd he in
theorem lemma47SplitCompactProductPoint_residual (q : S →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) :
    (probe q p s hs).comp
      (lemma47SplitResidualCoordinate (Z := Fin m) (J := J₀) I₀ e d hd he (Equiv.refl (Fin m))).toAlgHom = q := by
  apply compactComplexCoordinate_ext m
  let z := probe q p s hs
  have hup := congrArg (fun a : lemma47CompactBlockProduct (Z := Fin m) I₀ ℂ ↦ a.val.1.val)
    (lemma47SplitCompactProductPoint_data e d hd he q p s hs)
  have hr (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) :
      symplecticCoordinateReindex (Equiv.refl (Fin m)) X = X := by
    apply Matrix.ext
    rintro (u | u) (v | v) <;> rfl
  exact (lemma47SplitResidualCoordinate_point I₀ e d hd he (Equiv.refl (Fin m)) z).trans
    ((hr _).trans (hup.trans (lemma47CompactProductPointData_residual q p s hs)))

private theorem isotropic_real_isotropic (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    planeIsotropicChangeInverse * (planeIsotropicChange * Y * planeIsotropicChangeInverse) *
      planeIsotropicChange = Y := by
  simp only [← Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.mul_one]

include e d hd he in
theorem lemma47SplitCompactProductPoint_plane (q : S →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) (i : Fin R) :
    (probe q p s hs).comp
      (lemma47SplitPlaneCoordinate (Z := Fin m) (J := J₀) I₀ e d hd he (.inl i)
        (Equiv.refl (Fin 2))).toAlgHom = p i := by
  apply bilinearStabilizerCoordinate_ext ℂ planeOrthogonalIsotropicForm
  let z := probe q p s hs
  have hup := congrArg (fun a : lemma47CompactBlockProduct (Z := Fin m) I₀ ℂ ↦ (a.val.2 (.inl i)).val)
    (lemma47SplitCompactProductPoint_data e d hd he q p s hs)
  have hX := (lemma47SplitPositiveCoefficients_map I₀ e d hd he z (.inl i)).trans
    (hup.trans (lemma47CompactProductPointData_plane q p s hs i))
  have h := lemma47SplitPlaneCoordinate_point I₀ e d hd he (.inl i) (Equiv.refl (Fin 2)) z
  change planeOrthogonalGenericMatrix.map
      (z.comp (lemma47SplitPlaneCoordinate I₀ e d hd he (.inl i) (Equiv.refl (Fin 2))).toAlgHom) =
    planeIsotropicChangeInverse * (lemma47SplitPositiveCoefficients I₀ e d hd he (.inl i)).map z *
      planeIsotropicChange at h
  change planeOrthogonalGenericMatrix.map
      (z.comp (lemma47SplitPlaneCoordinate I₀ e d hd he (.inl i) (Equiv.refl (Fin 2))).toAlgHom) =
    planeOrthogonalGenericMatrix.map (p i)
  rw [h, hX, isotropic_real_isotropic]

include e d hd he in
theorem lemma47SplitCompactProductPoint_line (q : S →ₐ[ℂ] ℂ)
    (p : Fin R → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (s : W → ℂ) (hs : ∀ i, s i ^ 2 = 1) (i : W) :
    ((blocks (probe q p s hs)).val.2 (.inr i)).val 0 0 = s i := by
  have h := congrArg (fun a : lemma47CompactBlockProduct (Z := Fin m) I₀ ℂ ↦ (a.val.2 (.inr i)).val)
    (lemma47SplitCompactProductPoint_data e d hd he q p s hs)
  rw [h, lemma47CompactProductPointData_line]
  exact Matrix.diagonal_apply_eq _ _

end Split

end ClassicalFPP.SectionFour
