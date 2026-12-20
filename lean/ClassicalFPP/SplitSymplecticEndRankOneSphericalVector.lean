import ClassicalFPP.SplitSymplecticEndRankOneCompactIntersection
import ClassicalFPP.SplitSymplecticEndRankOneRaisingVector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionMultiplicity

/-!
# The spherical vector in the original rank-one principal series

The constant function on the original compact subgroup belongs to smooth
compact induction from the trivial compact-intersection character. Its
inverse image gives a vector of compact weight zero in the original
normalized symplectic principal series.
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd Langlands.RealCoveringGroups Representation
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_rankOneOriginal_spherical_vector
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    ∃ f : (rankOneOriginalPrincipalSeries x).toSubmodule,
      ∀ u : symplecticOrthogonalSubgroup (Fin 1),
        f.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1 := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  let K := symplecticOrthogonalSubgroup (Fin 1)
  let C := (realLineParabolic 1 0).comap K.subtype
  let μ : Representation ℂ K ℂ := Representation.trivial ℂ K ℂ
  have hμ (v : ℂ) : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℂ) ∞
      (fun u : K ↦ μ u v) := by
    simpa only [μ, Representation.trivial_apply] using
      (contMDiff_const : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℂ) ∞
        (fun _ : K ↦ v))
  obtain ⟨F, hF⟩ := exists_orbitFunction_smoothFiniteCoinduced_compact
    (IK := 𝓘(ℝ, Fin n → ℝ)) C μ hμ (1 : ℂ)
  obtain ⟨e, he⟩ := exists_rankOneOriginal_trivialCompact_realization n x
  let f := e.symm F
  refine ⟨f, ?_⟩
  intro u
  have h := he f u
  rw [show e f = F from e.apply_symm_apply F] at h
  rw [hF u] at h
  simpa [μ] using h.symm
