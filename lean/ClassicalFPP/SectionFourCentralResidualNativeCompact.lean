import ClassicalFPP.SectionFourCentralResidualFiberRows
import ClassicalFPP.SectionFourCentralOrdinaryUniversalFibers
import ClassicalFPP.SectionFourScalarCompactLevi

/-! Residual columns in the original native compact coordinates.
The identities hold over the complete coefficient algebra. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

private theorem conjugated_projector_eigen
    {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (C Ci X D : Matrix I I R) (a : R)
    (hCCi : C * Ci = 1) (hCiC : Ci * C = 1)
    (hCD : C * D = D * C) (hXD : X * D = a • D) :
    (C * X * Ci) * D = a • D := by
  have hCiD : Ci * D = D * Ci := calc
    Ci * D = Ci * D * (C * Ci) := by rw [hCCi, Matrix.mul_one]
    _ = Ci * (D * C) * Ci := by simp only [Matrix.mul_assoc]
    _ = Ci * (C * D) * Ci := by rw [hCD]
    _ = D * Ci := by rw [← Matrix.mul_assoc Ci C, hCiC, Matrix.one_mul]
  calc
    _ = C * (X * D) * Ci := by rw [Matrix.mul_assoc, hCiD]; simp only [Matrix.mul_assoc]
    _ = a • (C * D * Ci) := by rw [hXD, Matrix.mul_smul, Matrix.smul_mul]
    _ = a • D := by rw [hCD, Matrix.mul_assoc, hCCi, Matrix.mul_one]

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {R : Type} [CommRing R] [Algebra ℝ R]

private theorem pairedMatrix_commute_residual_projector
    (i : Fin n) (hi : s ≤ i.val ∧ i.val < n - s) :
    (centralPairedMatrix s hs).map (algebraMap ℝ R) *
        Matrix.diagonal (Pi.single i (1 : R)) =
      Matrix.diagonal (Pi.single i (1 : R)) *
        (centralPairedMatrix s hs).map (algebraMap ℝ R) := by
  have hfix : centralPairedAxes s hs i = i := by
    rw [centralPairedAxes_apply, if_neg (by omega)]
  have hpre (k : Fin n) : centralPairedAxes s hs k = i ↔ k = i := by
    constructor
    · intro h
      exact (centralPairedAxes s hs).injective (h.trans hfix.symm)
    · rintro rfl
      exact hfix
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.map_apply, centralPairedMatrix_entry, apply_ite, map_one, map_zero]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      simp [Pi.single_apply, hfix]
    · simp [Pi.single_apply, hl, Ne.symm hl, hfix]
  · by_cases hl : l = i
    · subst l
      simp [Pi.single_apply, hk, hpre]
    · simp [Pi.single_apply, hk, hl]

private theorem realMixedChange_commute_repeated
    (B : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) R)
    (hBD : B.map (algebraMap ℝ R) * D = D * B.map (algebraMap ℝ R)) :
    (RealMixedCartan.change B).map (algebraMap ℝ R) * Matrix.fromBlocks D 0 0 D =
      Matrix.fromBlocks D 0 0 D * (RealMixedCartan.change B).map (algebraMap ℝ R) := by
  have hc : (RealMixedCartan.change B).map (algebraMap ℝ R) =
      (algebraMap ℝ R RealMixedCartan.coefficient) •
        Matrix.fromBlocks 1 (-(B.map (algebraMap ℝ R))) (B.map (algebraMap ℝ R)) 1 := by
    ext k l
    rcases k with k | k <;> rcases l with l | l <;> by_cases hij : k = l <;>
      simp [RealMixedCartan.change, Matrix.fromBlocks, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, hij]
  rw [hc, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg, neg_zero, hBD]

/-- Conjugation to the original real frame and then to the native
compact frame preserves every unpaired column and its actual scalar.
No condition is imposed on the paired fibre matrices. -/
theorem centralFiberNative_residual_column
    [Algebra ℂ R]
    (F : ∀ q : Fin (n - s),
      Matrix {k : Fin n // centralSplitAxis s hs k = q}
        {k : Fin n // centralSplitAxis s hs k = q} R)
    (i j : Fin n) (hi : s ≤ i.val ∧ i.val < n - s) :
    (scalarSymplecticCayley (centralOrdinaryCompactFiberOriginalMatrix s hs F)).toBlocks₂₂ j i =
      if j = i then centralOrdinaryCompactFiberAssembly s hs F i i else 0 := by
  let A : Matrix (Fin n) (Fin n) R := centralOrdinaryCompactFiberAssembly s hs F
  let d : Fin n → R := Pi.single i 1
  let E : Matrix (Fin n) (Fin n) R := Matrix.diagonal d
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks E 0 0 E
  let X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks A 0 0 A
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ R)
  let Ci : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ R)
  have hAE : A * E = A i i • E := by
    ext k l
    rw [Matrix.mul_diagonal]
    by_cases hl : l = i
    · subst l
      have hcol : A k i = if k = i then A i i else 0 :=
        centralFiberAssembly_residual_column s hs F i k hi
      rw [hcol]
      by_cases hk : k = i <;> simp [E, d, Pi.single_apply, hk]
    · have hd : d l = 0 := by simp [d, Pi.single_apply, hl]
      by_cases hkl : k = l
      · subst k
        simp [E, hd]
      · simp [E, Matrix.diagonal_apply, hkl, hd]
  have hXD : X * D = A i i • D := by
    dsimp only [X, D]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hAE]
    ext k l
    cases k <;> cases l <;> simp [Matrix.fromBlocks, Matrix.smul_apply]
  have hCD : C * D = D * C :=
    realMixedChange_commute_repeated (R := R) (centralPairedMatrix s hs) E
      (pairedMatrix_commute_residual_projector s hs i hi)
  have hCCi : C * Ci = 1 := by
    have h := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ R)) (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  have hCiC : Ci * C = 1 := by
    have h := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ R)) (inv_mul_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  have hM : centralOrdinaryCompactFiberOriginalMatrix s hs F * D = A i i • D :=
    conjugated_projector_eigen C Ci X D (A i i) hCCi hCiC hCD hXD
  have h := congrArg (scalarSymplecticCayley (I := Fin n) (S := R)) hM
  change scalarSymplecticCayley (centralOrdinaryCompactFiberOriginalMatrix s hs F *
      Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)) =
    scalarSymplecticCayley (A i i • Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)) at h
  rw [map_mul, map_smul, scalarSymplecticCayley_doubled] at h
  rw [Matrix.fromBlocks_diagonal] at h
  have he := congrArg (fun Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R ↦
    Z (.inr j) (.inr i)) h
  rw [Matrix.mul_diagonal] at he
  by_cases hji : j = i <;>
    simpa [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, d, A, hji] using he

end ClassicalFPP.SectionFour
