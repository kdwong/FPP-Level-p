import ClassicalFPP.SectionFourLemma47BlockAlgebraMaps
import ClassicalFPP.SectionFourOriginalCompactRealPoints
import ClassicalFPP.SectionFourPlaneRationalRealAction
import ClassicalFPP.SectionFourTrivialCompactRealPoint

/-! Separation by complex points for the full enlarged compact stabilizer. -/

noncomputable section

open Matrix ClassicalFPP.RationalComodule Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "S₀" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m

local notation "q" => Fintype.equivFin (Option J₀)
local notation "F" => fun i ↦ lemma47SplitFactorAlgebra m ((q).symm i)
local notation "k₀" => Fintype.card (Option J₀)
local notation "T₀" => lemma47SplitFactorTensorAlgebra m R j b

private theorem map_preserves_form {D E : Type} [CommRing D] [Algebra ℂ D]
    [CommRing E] [Algebra ℂ E] {A : Type} [Fintype A]
    (f : D →ₐ[ℂ] E) {X Q : Matrix A A D} (h : X * Q * X.transpose = Q) :
    X.map f * Q.map f * (X.map f).transpose = Q.map f := by
  rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]

private theorem map_orthogonal_matrix {D E : Type} [CommRing D] [Algebra ℂ D]
    [CommRing E] [Algebra ℂ E] {A : Type} [Fintype A] [DecidableEq A]
    (f : D →ₐ[ℂ] E) {X : Matrix A A D} (h : X.transpose * X = 1) :
    (X.map f).transpose * X.map f = 1 := by
  rw [← Matrix.transpose_map, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f)]

private theorem map_symplectic_matrix {D E : Type} [CommRing D] [Algebra ℂ D]
    [CommRing E] [Algebra ℂ E] {A : Type} [Fintype A] [DecidableEq A]
    (f : D →ₐ[ℂ] E) {X : Matrix (A ⊕ A) (A ⊕ A) D}
    (h : X.transpose * Matrix.J A D * X = Matrix.J A D) :
    (X.map f).transpose * Matrix.J A E * X.map f = Matrix.J A E := by
  have he : (Matrix.J A D).map f = Matrix.J A E := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
  rw [← he, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]

variable (R j b m)

private def splitResidualUniversalMatrix : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (T₀) :=
  (compactComplexDefiningMatrix m).map
    (lemma47SplitFactorInclusion (R := R) (j := j) (b := b) (m := m) .none)

private theorem splitResidualUniversal_symplectic :
    splitResidualUniversalMatrix (R := R) (j := j) (b := b) (m := m) ∈ Matrix.symplecticGroup (Fin m) (T₀) := by
  let f := lemma47SplitFactorInclusion (R := R) (j := j) (b := b) (m := m) .none
  change (compactComplexDefiningMatrix m).map f ∈ Matrix.symplecticGroup (Fin m) (T₀)
  apply SymplecticGroup.mem_iff'.mpr
  exact map_symplectic_matrix f (compactComplexDefiningMatrix_symplectic m)

private theorem splitResidualUniversal_orthogonal :
    splitResidualUniversalMatrix (R := R) (j := j) (b := b) (m := m) ∈ Matrix.orthogonalGroup (Fin m ⊕ Fin m) (T₀) := by
  let f := lemma47SplitFactorInclusion (R := R) (j := j) (b := b) (m := m) .none
  change (compactComplexDefiningMatrix m).map f ∈ Matrix.orthogonalGroup (Fin m ⊕ Fin m) (T₀)
  apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
  exact map_orthogonal_matrix f (compactComplexDefiningMatrix_orthogonal m)

private def splitPlaneUniversalMatrix (i : Fin R) : Matrix (Fin 2) (Fin 2) (T₀) :=
  planeIsotropicChange.map (algebraMap ℂ (T₀)) *
    planeOrthogonalGenericMatrix.map
      (lemma47SplitFactorInclusion (.some (.inl i) : Option J₀) (m := m)) *
    planeIsotropicChangeInverse.map (algebraMap ℂ (T₀))

private theorem splitPlaneUniversal_orthogonal (i : Fin R) :
    (splitPlaneUniversalMatrix (R := R) (j := j) (b := b) (m := m) i).transpose * splitPlaneUniversalMatrix (R := R) (j := j) (b := b) (m := m) i = 1 := by
  let f : planeOrthogonalCoordinateAlgebra →ₐ[ℂ] T₀ :=
    lemma47SplitFactorInclusion (.some (.inl i) : Option J₀) (m := m)
  let Y := planeOrthogonalGenericMatrix.map f
  have h : Y * planeOrthogonalIsotropicForm.map (algebraMap ℂ (T₀)) * Y.transpose =
      planeOrthogonalIsotropicForm.map (algebraMap ℂ (T₀)) := by
    have h₀ := map_preserves_form f
      (bilinearStabilizerGenericMatrix_preserves planeOrthogonalIsotropicForm)
    have h₁ : (planeOrthogonalIsotropicForm.map (algebraMap ℂ planeOrthogonalCoordinateAlgebra)).map f =
        planeOrthogonalIsotropicForm.map (algebraMap ℂ (T₀)) :=
      Matrix.ext fun u v ↦ f.commutes (planeOrthogonalIsotropicForm u v)
    simpa only [Y, planeOrthogonalGenericMatrix, h₁] using h₀
  exact planeIsotropicChange_reverse_preserves Y h

private def splitLineUniversalMatrix (i : Fin j ⊕ Fin b) : Matrix (Fin 1) (Fin 1) (T₀) :=
  Matrix.diagonal fun _ ↦
    lemma47SplitFactorInclusion (.some (.inr i) : Option J₀) (m := m) orthogonalLineGenericSign

private theorem splitLineUniversal_orthogonal (i : Fin j ⊕ Fin b) :
    (splitLineUniversalMatrix (R := R) (j := j) (b := b) (m := m) i).transpose * splitLineUniversalMatrix (R := R) (j := j) (b := b) (m := m) i = 1 := by
  let f := lemma47SplitFactorInclusion (.some (.inr i) : Option J₀) (m := m)
  let s := f orthogonalLineGenericSign
  have h : s * s = 1 := by
    change (f orthogonalLineGenericSign) * (f orthogonalLineGenericSign) = 1
    rw [← pow_two, ← map_pow, orthogonalLineGenericSign_square, map_one]
  change (Matrix.diagonal fun _ : Fin 1 ↦ s).transpose * (Matrix.diagonal fun _ : Fin 1 ↦ s) = 1
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  exact Matrix.ext fun i k ↦ by
    have hi : i = k := Subsingleton.elim _ _
    subst k
    simpa using h

private def splitPositiveUniversalMatrix : (i : J₀) → Matrix (I₀ i) (I₀ i) (T₀)
  | .inl i => splitPlaneUniversalMatrix (R := R) (j := j) (b := b) (m := m) i
  | .inr i => splitLineUniversalMatrix (R := R) (j := j) (b := b) (m := m) i

private theorem splitPositiveUniversal_orthogonal (i : J₀) :
    (splitPositiveUniversalMatrix (R := R) (j := j) (b := b) (m := m) i).transpose * splitPositiveUniversalMatrix (R := R) (j := j) (b := b) (m := m) i = 1 :=
  match i with
  | .inl i => splitPlaneUniversal_orthogonal (R := R) (j := j) (b := b) (m := m) i
  | .inr i => splitLineUniversal_orthogonal (R := R) (j := j) (b := b) (m := m) i

private def splitCompactUniversalProduct : lemma47CompactBlockProduct (Z := Fin m) I₀ (T₀) := by
  let Y := splitResidualUniversalMatrix (R := R) (j := j) (b := b) (m := m)
  let X := splitPositiveUniversalMatrix (R := R) (j := j) (b := b) (m := m)
  have ho (i : J₀) := splitPositiveUniversal_orthogonal (R := R) (j := j) (b := b) (m := m) i
  let g (i : J₀) : Matrix.GeneralLinearGroup (I₀ i) (T₀) :=
    ⟨X i, (X i).transpose, mul_eq_one_comm.mp (ho i), ho i⟩
  exact ⟨⟨⟨Y, splitResidualUniversal_symplectic (R := R) (j := j) (b := b) (m := m)⟩, g⟩,
    splitResidualUniversal_orthogonal (R := R) (j := j) (b := b) (m := m),
    fun i ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mpr (ho i)⟩


variable
  (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "fback" => (lemma47SplitTensorAlgebraMap (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he)
local notation "rcoef" => (lemma47SplitResidualCoefficients (n := n) (Z := Fin m) (J := J₀) I₀ e d hd he)
local notation "pcoef" => (lemma47SplitPositiveCoefficients (n := n) (Z := Fin m) (J := J₀) I₀ e d hd he)

private def splitCompactToTensor
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)) →ₐ[ℂ]
      lemma47SplitFactorTensorAlgebra m R j b :=
  (lemma47SplitCompactBlockPointsEquiv (T := T₀) (Z := Fin m) (J := J₀) I₀ e d hd he).symm
    (splitCompactUniversalProduct (R := R) (j := j) (b := b) (m := m))

private theorem map_restrict_factor {D E L U : Type} [CommRing D] [Algebra ℂ D]
    [CommRing E] [Algebra ℂ E] [CommRing L] [Algebra ℂ L]
    (f : D →ₐ[ℂ] E) (g : E →ₐ[ℂ] L) (h : D →ₐ[ℂ] L) (he : g.comp f = h)
    (X : Matrix U U D) : (X.map f).map g = X.map h := by
  ext i k
  exact AlgHom.congr_fun he (X i k)

include e d hd he in
private theorem splitCompactTensorBack_residual :
    (splitResidualUniversalMatrix (R := R) (j := j) (b := b) (m := m)).map fback =
      rcoef := by
  refine (map_restrict_factor _ _ _ (lemma47SplitTensorAlgebraMap_comp (R := R) (j := j) (b := b) (m := m)
    e d hd he .none) (compactComplexDefiningMatrix m)).trans ?_
  exact lemma47ResidualAlgebraMap_matrix (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he

private theorem isotropic_map_back {D E L : Type} [CommRing D] [Algebra ℂ D]
    [CommRing E] [Algebra ℂ E] [CommRing L] [Algebra ℂ L]
    (f : D →ₐ[ℂ] E) (g : E →ₐ[ℂ] L) (h : D →ₐ[ℂ] L) (he : g.comp f = h)
    (X : Matrix (Fin 2) (Fin 2) D) :
    (planeIsotropicChange.map (algebraMap ℂ E) * X.map f *
        planeIsotropicChangeInverse.map (algebraMap ℂ E)).map g =
      planeIsotropicChange.map (algebraMap ℂ L) * X.map h *
        planeIsotropicChangeInverse.map (algebraMap ℂ L) := by
  have hconst (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (M.map (algebraMap ℂ E)).map g = M.map (algebraMap ℂ L) :=
    Matrix.ext fun i k ↦ g.commutes (M i k)
  rw [Matrix.map_mul, Matrix.map_mul, hconst, hconst, map_restrict_factor f g h he]

private theorem isotropic_transform_inverse {D : Type} [CommRing D] [Algebra ℂ D]
    (X : Matrix (Fin 2) (Fin 2) D) :
    let A := planeIsotropicChange.map (algebraMap ℂ D)
    let E := planeIsotropicChangeInverse.map (algebraMap ℂ D)
    A * (E * X * A) * E = X := by
  dsimp only
  have hInv : planeIsotropicChangeInverse.map (algebraMap ℂ D) *
      planeIsotropicChange.map (algebraMap ℂ D) = 1 := planeIsotropicChange_scalar_inverse
  have h := mul_eq_one_comm.mp hInv
  simp only [← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [Matrix.mul_assoc, h, Matrix.mul_one]

include e d hd he in
private theorem splitCompactTensorBack_plane (i : Fin R) :
    (splitPlaneUniversalMatrix (R := R) (j := j) (b := b) (m := m) i).map fback =
      pcoef (.inl i) := by
  let f := lemma47SplitFactorInclusion (.some (.inl i) : Option J₀) (m := m)
  let p := lemma47PlaneAlgebraMap (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he i
  refine (isotropic_map_back f fback p
    (lemma47SplitTensorAlgebraMap_comp (R := R) (j := j) (b := b) (m := m) e d hd he (.some (.inl i)))
      planeOrthogonalGenericMatrix).trans ?_
  have h := lemma47PlaneAlgebraMap_matrix (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he i
  exact (congrArg (fun X : Matrix (Fin 2) (Fin 2) B ↦
    planeIsotropicChange.map (algebraMap ℂ B) * X * planeIsotropicChangeInverse.map (algebraMap ℂ B)) h).trans
      (isotropic_transform_inverse (pcoef (.inl i)))

include e d hd he in
private theorem splitCompactTensorBack_line (i : Fin j ⊕ Fin b) :
    (splitLineUniversalMatrix (R := R) (j := j) (b := b) (m := m) i).map fback =
      pcoef (.inr i) := by
  let f := lemma47SplitFactorInclusion (.some (.inr i) : Option J₀) (m := m)
  apply Matrix.ext
  intro u v
  have hu : u = 0 := Subsingleton.elim _ _
  have hv : v = 0 := Subsingleton.elim _ _
  subst u
  subst v
  change fback (f orthogonalLineGenericSign) = pcoef (.inr i) 0 0
  have hp : fback (f orthogonalLineGenericSign) =
      lemma47LineAlgebraMap (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he i orthogonalLineGenericSign :=
    AlgHom.congr_fun
    (lemma47SplitTensorAlgebraMap_comp (R := R) (j := j) (b := b) (m := m) e d hd he (.some (.inr i)))
    orthogonalLineGenericSign
  refine hp.trans ?_
  exact lemma47LineAlgebraMap_sign (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he i

include e d hd he in
private theorem splitCompactTensorBack_positive (i : J₀) :
    (splitPositiveUniversalMatrix (R := R) (j := j) (b := b) (m := m) i).map fback =
      pcoef i :=
  match i with
  | .inl i => splitCompactTensorBack_plane (R := R) (j := j) (b := b) (m := m) e d hd he i
  | .inr i => splitCompactTensorBack_line (R := R) (j := j) (b := b) (m := m) e d hd he i

include e d hd he in
private theorem splitCompactToTensor_leftInverse :
    (fback).comp (splitCompactToTensor (n := n) (R := R) (j := j) (b := b) (m := m) e d hd he) = AlgHom.id ℂ B := by
  let p := splitCompactToTensor (R := R) (j := j) (b := b) (m := m) e d hd he
  have hp : lemma47SplitCompactBlockPointsEquiv (T := T₀) I₀ e d hd he p =
      splitCompactUniversalProduct (R := R) (j := j) (b := b) (m := m) :=
    Equiv.apply_symm_apply _ _
  apply (lemma47SplitCompactBlockPointsEquiv (T := B) I₀ e d hd he).injective
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    have h := lemma47SplitCompactBlockPointsEquiv_residual_map I₀ e d (lemma47SplitTensorAlgebraMap e d hd he) hd he p
    rw [hp] at h
    exact h.trans (splitCompactTensorBack_residual (R := R) (j := j) (b := b) (m := m) e d hd he)
  · funext i
    apply Units.ext
    have h := lemma47SplitCompactBlockPointsEquiv_positive_map I₀ e d (lemma47SplitTensorAlgebraMap e d hd he) hd he p i
    rw [hp] at h
    exact h.trans (splitCompactTensorBack_positive (R := R) (j := j) (b := b) (m := m) e d hd he i)

include e d hd he in
/-- All complex points of the enlarged compact stabilizer separate its
coordinate algebra. -/
theorem lemma47SplitCompactAlgebraicPointsSeparate : AlgebraicPointsSeparate (B) := by
  let p := splitCompactToTensor (R := R) (j := j) (b := b) (m := m) e d hd he
  intro x y h
  have heq : p x = p y := by
    apply finiteCoordinateTensor_pointSeparation (k₀) (F)
      (fun i ↦ lemma47SplitFactorAlgebra_separation (m := m) ((q).symm i))
    intro f
    exact h (f.comp p)
  have hleft := splitCompactToTensor_leftInverse (R := R) (j := j) (b := b) (m := m) e d hd he
  exact (AlgHom.congr_fun hleft x).symm.trans
    ((congrArg (lemma47SplitTensorAlgebraMap e d hd he) heq).trans (AlgHom.congr_fun hleft y))

private def SplitFactorRealPoint (m : ℕ) {R j b : ℕ} :
    (i : Option (Lemma47SplitBlock R j b)) → (lemma47SplitFactorAlgebra m i →ₐ[ℂ] ℂ) → Prop
  | none, p => ∃ f : compactSymplecticCoordinateAlgebra m →ₐ[ℝ] ℝ, p = complexPoint _ f
  | some (.inl _), p => ∃ g : planeOriginalPlaneCompact, planeOrthogonalGenericMatrix.map p =
      planeIsotropicChangeInverse * planeDiscreteCompactMatrix g * planeIsotropicChange
  | some (.inr _), p => p = AlgHom.fst ℂ ℂ ℂ ∨ p = AlgHom.snd ℂ ℂ ℂ

private theorem splitFactorRealPoints_separate (i : Option J₀)
    (x y : lemma47SplitFactorAlgebra m i)
    (h : ∀ p, SplitFactorRealPoint m i p → p x = p y) : x = y := by
  cases i with
  | none =>
    apply compactOriginalRealPoints_separating m x y
    intro f
    exact h (complexPoint _ f) ⟨f, rfl⟩
  | some i =>
    cases i with
    | inl i =>
      apply planeOrthogonalRealPoints_separate x y
      intro p g hg
      exact h p ⟨g, hg⟩
    | inr i =>
      exact Prod.ext (h (AlgHom.fst ℂ ℂ ℂ) (Or.inl rfl)) (h (AlgHom.snd ℂ ℂ ℂ) (Or.inr rfl))

include e d hd he in
private theorem splitCompactLift_is_real (L : T₀ →ₐ[ℂ] ℂ)
    (hL : ∀ i : Option J₀, SplitFactorRealPoint m i
      (L.comp (lemma47SplitFactorInclusion (m := m) i))) :
    ∃ p : lemma47SplitCompactCoordinate w →ₐ[ℝ] ℝ, complexPoint _ p =
      L.comp (splitCompactToTensor (m := m) (R := R) (j := j) (b := b) e d hd he) := by
  let p := splitCompactToTensor (m := m) (R := R) (j := j) (b := b) e d hd he
  let a := lemma47SplitCompactBlockPointsEquiv I₀ e d hd he (L.comp p)
  have hprod : lemma47SplitCompactBlockPointsEquiv I₀ e d hd he p =
      splitCompactUniversalProduct (R := R) (j := j) (b := b) (m := m) := Equiv.apply_symm_apply _ _
  apply lemma47SplitCompactPoint_of_real_blocks I₀ e d hd he (L.comp p)
  · have hr := lemma47SplitCompactBlockPointsEquiv_residual_map I₀ e d L hd he p
    rw [hprod] at hr
    obtain ⟨g, hg⟩ := hL none
    refine ⟨(compactSymplecticGenericMatrix m).map g, ?_⟩
    change a.val.1.val = _
    rw [hr]
    change ((compactComplexDefiningMatrix m).map (lemma47SplitFactorInclusion (m := m) (none : Option J₀))).map L = _
    rw [Matrix.map_map]
    have hcomp : L.comp (lemma47SplitFactorInclusion (m := m) (none : Option J₀)) = complexPoint _ g := hg
    change (compactComplexDefiningMatrix m).map (L.comp (lemma47SplitFactorInclusion (m := m)
      (none : Option J₀))) = _
    rw [hcomp]
    ext i j
    change complexPoint _ g ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix m i j) =
      (g (compactSymplecticGenericMatrix m i j) : ℂ)
    rw [complexPoint_tmul, one_mul]
  · intro i
    have hp := lemma47SplitCompactBlockPointsEquiv_positive_map I₀ e d L hd he p i
    rw [hprod] at hp
    change (a.val.2 i).val = (splitPositiveUniversalMatrix (R := R) (j := j) (b := b) (m := m) i).map L at hp
    cases i with
    | inl i =>
      let f := lemma47SplitFactorInclusion (m := m) (some (.inl i) : Option J₀)
      obtain ⟨g, hg⟩ := hL (some (.inl i))
      refine ⟨planeDiscreteRealMatrix g, hp.trans ?_⟩
      change (splitPlaneUniversalMatrix (m := m) (R := R) (j := j) (b := b) i).map L = _
      unfold splitPlaneUniversalMatrix
      rw [isotropic_map_back f L (L.comp f) rfl]
      have hid (M : Matrix (Fin 2) (Fin 2) ℂ) : M.map (algebraMap ℂ ℂ) = M := by
        ext i j
        simp
      change planeOrthogonalGenericMatrix.map (L.comp f) =
        planeIsotropicChangeInverse * planeDiscreteCompactMatrix g * planeIsotropicChange at hg
      rw [hid, hid, hg]
      have hi : planeIsotropicChange * planeIsotropicChangeInverse = 1 :=
        mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
      simp only [mul_assoc, ← mul_assoc planeIsotropicChange planeIsotropicChangeInverse, hi, one_mul, mul_one]
      rfl
    | inr i =>
      let f := lemma47SplitFactorInclusion (m := m) (some (.inr i) : Option J₀)
      have hf : L.comp f = AlgHom.fst ℂ ℂ ℂ ∨ L.comp f = AlgHom.snd ℂ ℂ ℂ := hL (some (.inr i))
      rcases hf with h | h
      · refine ⟨Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℝ), hp.trans ?_⟩
        unfold splitPositiveUniversalMatrix splitLineUniversalMatrix
        rw [Matrix.diagonal_map (map_zero L)]
        change (Matrix.diagonal fun _ : Fin 1 ↦ L (f orthogonalLineGenericSign)) = _
        rw [show L (f orthogonalLineGenericSign) = 1 from AlgHom.congr_fun h orthogonalLineGenericSign]
        ext u v
        fin_cases u
        fin_cases v
        simp
      · refine ⟨Matrix.diagonal fun _ : Fin 1 ↦ (-1 : ℝ), hp.trans ?_⟩
        unfold splitPositiveUniversalMatrix splitLineUniversalMatrix
        rw [Matrix.diagonal_map (map_zero L)]
        change (Matrix.diagonal fun _ : Fin 1 ↦ L (f orthogonalLineGenericSign)) = _
        rw [show L (f orthogonalLineGenericSign) = -1 from AlgHom.congr_fun h orthogonalLineGenericSign]
        ext u v
        fin_cases u
        fin_cases v
        simp

include e d hd he in
/-- The real points of the full compact inducing subgroup separate its
complex coordinate algebra. -/
theorem lemma47SplitCompactRealPoints_separating :
    SeparatingPointFamily (fun f : lemma47SplitCompactCoordinate w →ₐ[ℝ] ℝ ↦
      complexPoint _ f) := by
  let p := splitCompactToTensor (m := m) (R := R) (j := j) (b := b) e d hd he
  have hleft := splitCompactToTensor_leftInverse (R := R) (j := j) (b := b) (m := m) e d hd he
  intro x y h
  have hxy : p x = p y := by
    let U (i : Fin k₀) := {s : (F) i →ₐ[ℂ] ℂ // SplitFactorRealPoint m ((q).symm i) s}
    apply finiteCoordinateTensor_lifts_separate (k₀) (F) U (fun _ s ↦ s.val)
    · intro i a v hf
      exact splitFactorRealPoints_separate (m := m) (R := R) (j := j) (b := b)
        ((q).symm i) a v (fun s hs ↦ hf ⟨s, hs⟩)
    · intro u
      let L := finiteCoordinateTensorLift (k₀) (F) (fun i ↦ (u i).val)
      have hL' (i : Fin k₀) (a : Option J₀) (ha : (q).symm i = a) :
          SplitFactorRealPoint m a
            (L.comp (ha ▸ finiteCoordinateTensorInclusion (k₀) (F) i)) := by
        subst a
        rw [finiteCoordinateTensorLift_inclusion]
        exact (u i).property
      have hL (a : Option J₀) : SplitFactorRealPoint m a
          (L.comp (lemma47SplitFactorInclusion (m := m) a)) :=
        hL' ((q) a) a ((q).symm_apply_apply a)
      obtain ⟨g, hg⟩ := splitCompactLift_is_real (m := m) (R := R) (j := j) (b := b) e d hd he L hL
      change L (p x) = L (p y)
      exact (AlgHom.congr_fun hg x).symm.trans ((h g).trans (AlgHom.congr_fun hg y))
  exact (AlgHom.congr_fun hleft x).symm.trans
    ((congrArg (lemma47SplitTensorAlgebraMap e d hd he) hxy).trans (AlgHom.congr_fun hleft y))

end ClassicalFPP.SectionFour






