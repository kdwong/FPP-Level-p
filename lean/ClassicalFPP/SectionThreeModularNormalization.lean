import ClassicalFPP.ParabolicParameterDifferential
import ClassicalFPP.RetainedParabolicNormalizationDeterminant

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P EP HP : Type*} [Group P] [TopologicalSpace P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [ChartedSpace HP P] [LieGroup IP ∞ P]

/-- The differential of a real-valued smooth scalar character is real. -/
theorem scalarCharacterLieDifferential_im_eq_zero
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (hreal : ∀ p, (χ p : ℂ).im = 0) (X : GroupLieAlgebra IP P) :
    (scalarCharacterLieDifferential χ hχ X).im = 0 := by
  rw [scalarCharacterLieDifferential_eq_mvfderiv χ hχ]
  have hf : MDifferentiableAt IP 𝓘(ℝ, ℂ) (fun p ↦ (χ p : ℂ)) (1 : P) :=
    ((Units.contMDiff_val (𝕜 := ℝ) (R := ℂ) (n := ∞)).comp hχ).mdifferentiableAt (by simp)
  have h := Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp (1 : P) hf.hasMFDerivAt
  have hX := DFunLike.congr_fun h.mfderiv X
  have hC := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((χ (1 : P) : ℂ).im)) hX
  change mvfderiv IP (fun p ↦ (χ p : ℂ).im) 1 X =
    (mvfderiv IP (fun p ↦ (χ p : ℂ)) 1 X).im at hC
  have he : (fun p : P ↦ (χ p : ℂ).im) = fun _ ↦ (0 : ℝ) :=
    funext hreal
  rw [he, mvfderiv_const] at hC
  exact hC.symm

variable [IsTopologicalGroup P] [LocallyCompactSpace P] [T2Space P]
  [SecondCountableTopology P] [FiniteDimensional ℝ EP] [BoundarylessManifold IP P]

/-- Positivity of the Haar modular half-character removes any imaginary
part from its differential. -/
theorem halfModularCharacter_differential_im_eq_zero (X : GroupLieAlgebra IP P) :
    (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP)) X).im = 0 := by
  apply scalarCharacterLieDifferential_im_eq_zero
  intro p
  rw [halfModularCharacter_coe]
  exact Complex.ofReal_im _

/-- In a nilradical weight basis, the differential of the actual Haar
modular half-character is half the sum of the weights. The determinant
identity fixes the Haar convention, and the diagonal identity specifies
the actual infinitesimal action; neither normalization is inferred from
an arbitrary label. -/
theorem halfModularCharacter_differential_eq_half_sum_of_weights
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : P →* (Matrix n n ℂ)ˣ)
    (hρ : ContMDiff IP 𝓘(ℝ, Matrix n n ℂ) ∞ ρ)
    (hmod : ∀ p, (MeasureTheory.Measure.modularCharacter p : ℝ) = ‖(ρ p : Matrix n n ℂ).det‖)
    (X : GroupLieAlgebra IP P) (weight : n → ℝ)
    (hdiag : (LieGroups.unitsLieAlgebraEquiv (A := Matrix n n ℂ))
      (LieGroups.homLieHom ρ hρ X) = Matrix.diagonal (fun i ↦ (weight i : ℂ))) :
    scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP)) X = (((∑ i, weight i) / 2 : ℝ) : ℂ) := by
  have ht := two_re_halfModularCharacter_differential_eq_matrixTrace ρ hρ hmod X
  change 2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
    (contMDiff_halfModularCharacter (I := IP)) X).re =
      (Matrix.trace ((LieGroups.unitsLieAlgebraEquiv (A := Matrix n n ℂ))
        (LieGroups.homLieHom ρ hρ X))).re at ht
  rw [hdiag, Matrix.trace_diagonal] at ht
  simp only [Complex.re_sum, Complex.ofReal_re] at ht
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    linarith
  · simpa only [Complex.ofReal_im] using halfModularCharacter_differential_im_eq_zero X

end ClassicalFPP.NormalizedParabolic
