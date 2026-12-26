import ClassicalFPP.SectionFiveCompactSymplecticRealForm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Curve velocities of the compact symplectic matrix group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "k" => compactSymplecticRealForm I

theorem compactSymplectic_exp_mem (X : k) (t : ℝ) :
    NormedSpace.exp (t • (X : g).val) ∈ Matrix.unitaryGroup (I ⊕ I) ℂ ∧
      NormedSpace.exp (t • (X : g).val) ∈ Matrix.symplecticGroup I ℂ := by
  let Y : g := t • (X : g)
  have hk : Y.val.conjTranspose = -Y.val :=
    (compactSymplecticRealForm_mem Y).mp ((k).smul_mem t X.property)
  constructor
  · exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hk
  · apply SymplecticGroup.mem_iff'.mpr
    have hY := Y.property
    change Y.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at hY
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hY
    change Y.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-Y.val) at hY
    have hsemi : SemiconjBy (Matrix.J I ℂ) Y.val (-Y.val.transpose) := by
      change Matrix.J I ℂ * Y.val = (-Y.val.transpose) * Matrix.J I ℂ
      rw [Matrix.neg_mul, hY, Matrix.mul_neg, neg_neg]
    simpa only [neg_neg, Matrix.exp_transpose, Y] using! hsemi.exp_neg_mul_mul_exp_eq_self

theorem compactSymplectic_curve_tangent (A : ℝ → M) (X : M) (h0 : A 0 = 1)
    (hA : ∀ t, A t ∈ Matrix.unitaryGroup (I ⊕ I) ℂ ∧ A t ∈ Matrix.symplecticGroup I ℂ)
    (hd : HasDerivAt A X 0) : ∃ Z : k, (Z : g).val = X := by
  let U : M →L[ℝ] M := (Matrix.conjTransposeLinearEquiv (I ⊕ I) (I ⊕ I) ℝ ℂ).toLinearMap.toContinuousLinearMap
  let P : M →L[ℝ] M := (Matrix.transposeLinearEquiv (I ⊕ I) (I ⊕ I) ℝ ℂ).toLinearMap.toContinuousLinearMap
  have hu := (U.hasFDerivAt.comp_hasDerivAt 0 hd).mul hd
  change HasDerivAt (fun t ↦ (A t).conjTranspose * A t)
    (X.conjTranspose * A 0 + (A 0).conjTranspose * X) 0 at hu
  rw [h0, Matrix.conjTranspose_one, mul_one, one_mul] at hu
  have hueq : (fun t ↦ (A t).conjTranspose * A t) = fun _ : ℝ ↦ (1 : M) :=
    funext fun t ↦ Matrix.mem_unitaryGroup_iff'.mp (hA t).1
  rw [hueq] at hu
  have hskew : X.conjTranspose = -X :=
    eq_neg_iff_add_eq_zero.mpr (hu.unique (hasDerivAt_const 0 (1 : M)))
  have hs := ((P.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (Matrix.J I ℂ)).mul hd
  change HasDerivAt (fun t ↦ (A t).transpose * Matrix.J I ℂ * A t)
    (X.transpose * Matrix.J I ℂ * A 0 + ((A 0).transpose * Matrix.J I ℂ) * X) 0 at hs
  rw [h0, Matrix.transpose_one, one_mul, mul_one] at hs
  have hseq : (fun t ↦ (A t).transpose * Matrix.J I ℂ * A t) = fun _ : ℝ ↦ Matrix.J I ℂ :=
    funext fun t ↦ SymplecticGroup.mem_iff'.mp (hA t).2
  rw [hseq] at hs
  have hsum := hs.unique (hasDerivAt_const 0 (Matrix.J I ℂ))
  have hsp : X ∈ LieAlgebra.Symplectic.sp I ℂ := by
    change X ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change X.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X)
    rw [Matrix.mul_neg]
    exact eq_neg_iff_add_eq_zero.mpr hsum
  exact ⟨⟨⟨X, hsp⟩, hskew⟩, rfl⟩

theorem exists_compactSymplectic_curve_iff (X : M) :
    (∃ A : ℝ → M, A 0 = 1 ∧
      (∀ t, A t ∈ Matrix.unitaryGroup (I ⊕ I) ℂ ∧ A t ∈ Matrix.symplecticGroup I ℂ) ∧
      HasDerivAt A X 0) ↔ ∃ Z : k, (Z : g).val = X := by
  constructor
  · rintro ⟨A, h0, hA, hd⟩
    exact compactSymplectic_curve_tangent A X h0 hA hd
  · rintro ⟨Z, rfl⟩
    refine ⟨fun t : ℝ ↦ NormedSpace.exp (t • (Z : g).val), by simp,
      compactSymplectic_exp_mem Z, ?_⟩
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (Z : g).val (0 : ℝ)

end ClassicalFPP.SectionFive
