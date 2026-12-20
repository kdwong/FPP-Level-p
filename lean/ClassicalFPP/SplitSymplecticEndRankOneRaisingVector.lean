import ClassicalFPP.SplitSymplecticEndRankOneActionSpecialization

/-!
# Raising on the original rank-one symplectic principal series

The explicit parabolic--rotation factorization makes restriction to the
rotation curve injective. Thus the rank-one raising coefficient holds as a
vector identity in the actual normalized principal series.
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct
set_option autoImplicit false

theorem rankOneOriginal_raising_vector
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
    ∀ (f fplus : P.toSubmodule) (j : ℤ) (v : ℂ),
      (fun s : ℝ ↦ f.val.val
        (rankOneSymplecticRotation s : Matrix.symplecticGroup (Fin 1) ℝ)) =
          rotationMode j v →
      (fun s : ℝ ↦ fplus.val.val
        (rankOneSymplecticRotation s : Matrix.symplecticGroup (Fin 1) ℝ)) =
          rotationMode (j + 2) v →
      d (rankOneRaisingRoot rankOneSymplecticRootLieHom) f =
        ((x + (j : ℂ) + 1) / 2) • fplus := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  dsimp only
  intro f fplus j v hf hfplus
  have hK : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1))) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1)))
      continuous_subtype_val
  have hm : Continuous (1 : realLineParabolic 1 0 →* PUnit.{1}) := continuous_const
  exact normalized_principal_series_raising_vector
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
    rank_one_real_line_parabolic_rotation_factorization
    f fplus j v hf hfplus
