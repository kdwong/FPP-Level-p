import ClassicalFPP.SplitSymplecticEndRankOneSphericalVector

/-!
# The rank-one raising operator on an existing circle mode

This pointwise formula does not require the target mode to have been
constructed. It will supply the weight-two vector from the spherical vector.
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct
set_option autoImplicit false

theorem rankOneOriginal_raising_mode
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
    ∀ (f : P.toSubmodule) (j : ℤ) (v : ℂ),
      (fun s : ℝ ↦ f.val.val
        (rankOneSymplecticRotation s : Matrix.symplecticGroup (Fin 1) ℝ)) =
          rotationMode j v →
      ∀ t : ℝ,
        (d (rankOneRaisingRoot rankOneSymplecticRootLieHom) f).val.val
          (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ) =
            ((x + (j : ℂ) + 1) / 2) • rotationMode (j + 2) v t := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  dsimp only
  intro f j v hf t
  have hK : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1))) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1)))
      continuous_subtype_val
  have hm : Continuous (1 : realLineParabolic 1 0 →* PUnit.{1}) := continuous_const
  exact normalized_principal_series_raising_mode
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
    (rankOneOriginal_emptyRoot_parameter x)
    f j v hf t
