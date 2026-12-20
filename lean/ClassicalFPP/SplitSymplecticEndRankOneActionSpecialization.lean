import ClassicalFPP.SplitSymplecticEndRankOneParabolicRootDifferential
import ClassicalFPP.SectionThreeRankOneAction

/-!
# The normalized rank-one action on the original symplectic principal series
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct
set_option autoImplicit false

private example : BoundarylessManifold 𝓘(ℝ, ℝ × ℝ) (realLineParabolic 1 0) :=
  inferInstance

private example :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    BoundarylessManifold 𝓘(ℝ, ℝ × ℝ × ℝ)
      (Matrix.symplecticGroup (Fin 1) ℝ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  infer_instance

theorem rankOneOriginal_halfSum_parameter (x : ℂ) :
    ((x • Algebra.linearMap ℝ ℂ) +
      (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
        (∑ α ∈ rankOnePositiveRoots, α))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
        (fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
        1 rankOneParabolicH) = x + 1 := by
  rw [← rankOnePositiveRoots_halfSum, rankOneParabolic_log_deriv_H]
  change ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ) (1 : ℝ) = x + 1
  simp

theorem rankOneOriginal_emptyRoot_parameter (x : ℂ) :
    (((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ) +
      (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
        (∑ α ∈ (∅ : Finset (ℝ →ₗ[ℝ] ℝ)), α))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
        (fun p : realLineParabolic 1 0 ↦ (logRealLineCharacter 1 0 p).toAdd)
        1 rankOneParabolicH) = x + 1 := by
  simp only [Finset.sum_empty, LinearMap.comp_zero, smul_zero, add_zero]
  rw [rankOneParabolic_log_deriv_H]
  change ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ) (1 : ℝ) = x + 1
  simp

/-- The three differentiated rank-one formulas for the original symplectic
normalized principal series. -/
theorem rankOneOriginal_action_formulas
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := normalizedPrincipalSeries 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
    let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
    ∀ (f : P.toSubmodule) (t : ℝ),
      let F : ℝ → ℂ := fun s ↦ f.val.val
        (rankOneSymplecticRotation s : Matrix.symplecticGroup (Fin 1) ℝ)
      (d (1 ⊗ₜ[ℝ] rankOneSymplecticRootLieHom sl2H) f).val.val
          (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ) =
        ((x + 1) * (Real.cos (2 * t) : ℂ)) • F t +
          (Real.sin (2 * t) : ℂ) • deriv F t ∧
      (d (1 ⊗ₜ[ℝ] rankOneSymplecticRootLieHom sl2E) f).val.val
          (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ) =
        (((x + 1) / 2) * (Real.sin (2 * t) : ℂ)) • F t +
          (Real.sin t : ℂ) ^ 2 • deriv F t ∧
      (d (1 ⊗ₜ[ℝ] normalizedRootGenerator rankOneSymplecticRootLieHom) f).val.val
          (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ) =
        deriv F t := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  dsimp only
  intro f t
  have hK : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1))) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1)))
      continuous_subtype_val
  have hm : Continuous (1 : realLineParabolic 1 0 →* PUnit.{1}) := continuous_const
  exact normalized_rank_one_action_formulas
    𝓘(ℝ, ℝ × ℝ × ℝ)
    (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
    𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ)
    rankOneParabolic_inclusion_smooth hK
    (1 : realLineParabolic 1 0 →* PUnit.{1}) hm
    (logRealLineCharacter 1 0)
    (Representation.trivial ℂ PUnit.{1} ℂ)
    rankOneParabolic_log_smooth
    (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
    ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
    rankOneSymplecticRootLieHom
    rankOneSymplecticRotation rankOneSymplecticRotation_isNormalized
    real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
    rankOneSymplecticSL2_inverse_smooth
    rankOneSymplecticRootLieHom_eq_mfderiv
    rankOneParabolicH rankOneParabolicE
    rankOneParabolicH_inclusion_deriv rankOneParabolicE_inclusion_deriv
    rankOneParabolic_log_deriv_E x
    (rankOneOriginal_emptyRoot_parameter x) f t
