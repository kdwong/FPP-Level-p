import ClassicalFPP.SplitSymplecticEndRealRankZeroComparison
import ClassicalFPP.SplitSymplecticEndRankOneWeightTwoOperator

/-! The normalized rank-zero symplectic-end datum and its original principal series. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.SectionThree
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

/-- The smooth compact-finite principal series induced from the paper's
rank-zero symplectic-end datum, with $H_0$ trivial. -/
def realEndRankZeroOriginalPrincipalSeries (x : ℂ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, ℝ × ℝ × ℝ)
    (symplecticOrthogonalSubgroup (Fin 1)).subtype
    (realLineParabolic 1 0).subtype
    (realEndOriginalNormalizedInducing 0
      (Representation.trivial ℂ (symplecticGroup (Fin 0) ℝ) ℂ) x)

/-- The paper's rank-zero normalized end series is the original rank-one
principal series on the same equivariant-function space. -/
theorem realEndRankZeroOriginalPrincipalSeries_eq (x : ℂ) :
    HEq (realEndRankZeroOriginalPrincipalSeries x) (rankOneOriginalPrincipalSeries x) := by
  unfold realEndRankZeroOriginalPrincipalSeries rankOneOriginalPrincipalSeries
  rw [realEndOriginalNormalizedInducing_rankZero_eq]
  rfl

/-- The differentiated action on the original rank-zero symplectic-end
principal series. -/
def realEndRankZeroOriginalLieAction (x : ℂ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact differentiatedInducedAction (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (symplecticOrthogonalSubgroup (Fin 1)).subtype
    (realLineParabolic 1 0).subtype
    (realEndOriginalNormalizedInducing 0
      (Representation.trivial ℂ (symplecticGroup (Fin 0) ℝ) ℂ) x)

/-- Its differentiated action is the rank-one action on the same induced
space. -/
theorem realEndRankZeroOriginalLieAction_eq (x : ℂ) :
    HEq (realEndRankZeroOriginalLieAction x) (rankOneOriginalLieAction x) := by
  unfold realEndRankZeroOriginalLieAction rankOneOriginalLieAction
  rw [realEndOriginalNormalizedInducing_rankZero_eq]
  rfl

/-- For positive real parameter, the normalized integral on the paper's
rank-zero symplectic-end principal series acts on weight two by
$(1-s)/(1+s)$. -/
theorem exists_realEndRankZero_weightTwo_integral_eigenvalue
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (s : ℝ) (hs : 0 < s) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := realEndRankZeroOriginalPrincipalSeries (s : ℂ)
    let Q := realEndRankZeroOriginalPrincipalSeries (-(s : ℂ))
    ∃ (T : P.toRepresentation.IntertwiningMap Q.toRepresentation)
      (f₂ : P.toSubmodule) (g₂ : Q.toSubmodule),
      (∀ (f : P.toSubmodule) (u : symplecticOrthogonalSubgroup (Fin 1)),
        (T f).val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) =
          (centeredSineKernelMoment s 0)⁻¹ •
            ∫ t in (0 : ℝ)..Real.pi,
              ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
                f.val.val ((rankOneSymplecticRotation t * u :
                  symplecticOrthogonalSubgroup (Fin 1)) :
                    Matrix.symplecticGroup (Fin 1) ℝ)) ∧
      (∀ t : ℝ, f₂.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
      (∀ t : ℝ, g₂.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
      T f₂ = ((1 - (s : ℂ)) / (1 + (s : ℂ))) • g₂ := by
  dsimp only [realEndRankZeroOriginalPrincipalSeries]
  rw [realEndOriginalNormalizedInducing_rankZero_eq (s : ℂ),
    realEndOriginalNormalizedInducing_rankZero_eq (-(s : ℂ))]
  exact exists_rankOneOriginal_weightTwo_integral_eigenvalue n s hs

/-- For every regular complex parameter, a source-normalized Lie
intertwiner on the paper's rank-zero symplectic-end principal series
has weight-two scalar $(1-x)/(1+x)$. -/
theorem realEndRankZero_weightTwo_scalar_of_normalized_intertwiner
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) (hx : x + 1 ≠ 0) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := realEndRankZeroOriginalPrincipalSeries x
    let Q := realEndRankZeroOriginalPrincipalSeries (-x)
    ∀ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ)
          (Matrix.symplecticGroup (Fin 1) ℝ)) (f : P.toSubmodule),
        T (realEndRankZeroOriginalLieAction x X f) =
          realEndRankZeroOriginalLieAction (-x) X (T f)) →
      (∀ (f : P.toSubmodule) (g : Q.toSubmodule),
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          f.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          g.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        T f = g) →
      ∃ (f₂ : P.toSubmodule) (g₂ : Q.toSubmodule),
        (∀ t : ℝ, f₂.val.val (rankOneSymplecticRotation t :
          Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
        (∀ t : ℝ, g₂.val.val (rankOneSymplecticRotation t :
          Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
        T f₂ = ((1 - x) / (1 + x)) • g₂ := by
  dsimp only [realEndRankZeroOriginalPrincipalSeries,
    realEndRankZeroOriginalLieAction]
  rw [realEndOriginalNormalizedInducing_rankZero_eq x,
    realEndOriginalNormalizedInducing_rankZero_eq (-x)]
  exact rankOneOriginal_weightTwo_scalar_of_normalized_intertwiner n x hx

end ClassicalFPP.SplitSymplecticEnd
