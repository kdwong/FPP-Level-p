import ClassicalFPP.SplitSymplecticEndRankOneWeightTwoTransport

/-!
# The unconditional rank-one raising transition

In the actual normalized principal series for the original rank-one
symplectic group, the spherical vector and a weight-two vector exist at
every complex split parameter. The raising operator has coefficient
`(x + 1) / 2` on these normalized vectors.
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_rankOneOriginal_raising_transition
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    ∃ f0 f2 : (rankOneOriginalPrincipalSeries x).toSubmodule,
      (∀ u : symplecticOrthogonalSubgroup (Fin 1),
        f0.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) ∧
      (∀ t : ℝ,
        f2.val.val (rankOneSymplecticRotation t :
          Matrix.symplecticGroup (Fin 1) ℝ) = rotationMode 2 (1 : ℂ) t) ∧
      rankOneOriginalLieAction x
          (rankOneRaisingRoot rankOneSymplecticRootLieHom) f0 =
        ((x + 1) / 2) • f2 := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  obtain ⟨f0, hf0⟩ := exists_rankOneOriginal_spherical_vector n x
  obtain ⟨f2, hf2⟩ := exists_rankOneOriginal_weightTwo_vector n x
  refine ⟨f0, f2, hf0, hf2, ?_⟩
  have hf0Mode :
      (fun t : ℝ ↦ f0.val.val
        (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ)) =
          rotationMode 0 (1 : ℂ) := by
    funext t
    simpa [rotationMode] using hf0 (rankOneSymplecticRotation t)
  have hf2Mode :
      (fun t : ℝ ↦ f2.val.val
        (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ)) =
          rotationMode (0 + 2) (1 : ℂ) := by
    funext t
    exact hf2 t
  have h := rankOneOriginal_raising_vector n x f0 f2 0 (1 : ℂ)
    hf0Mode hf2Mode
  change (normalizedPrincipalSeriesLieAction 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      ((x • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
      (rankOneRaisingRoot rankOneSymplecticRootLieHom)) f0 =
        ((x + 1) / 2) • f2
  simpa only [Int.cast_zero, add_zero, zero_add] using h
