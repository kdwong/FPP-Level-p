import ClassicalFPP.SplitSymplecticEndRankOneRaisingMode

/-!
# The weight-two vector in the original rank-one principal series

At parameter zero, raising the spherical vector gives a nonzero compact
weight-two vector. The compact realization is independent of the split
parameter, so this one compact function determines the weight-two vector
for every complex parameter.
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.SectionThree
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_rankOneOriginal_compact_weightTwo
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))] :
    let K := symplecticOrthogonalSubgroup (Fin 1)
    let C := (realLineParabolic 1 0).comap K.subtype
    let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, Fin n → ℝ)
      (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
    ∃ F : Q.toSubmodule,
      ∀ t : ℝ,
        F.val.val (rankOneSymplecticRotation t) =
          rotationMode 2 (1 : ℂ) t := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  dsimp only
  obtain ⟨f0, hf0⟩ := exists_rankOneOriginal_spherical_vector n (0 : ℂ)
  have hf0Mode :
      (fun s : ℝ ↦ f0.val.val
        (rankOneSymplecticRotation s : Matrix.symplecticGroup (Fin 1) ℝ)) =
          rotationMode 0 (1 : ℂ) := by
    funext s
    simpa [rotationMode] using hf0 (rankOneSymplecticRotation s)
  let X := rankOneRaisingRoot rankOneSymplecticRootLieHom
  let f2raw : (rankOneOriginalPrincipalSeries (0 : ℂ)).toSubmodule :=
    (2 : ℂ) • (rankOneOriginalLieAction 0 X f0)
  have hf2raw (t : ℝ) :
      f2raw.val.val (rankOneSymplecticRotation t :
        Matrix.symplecticGroup (Fin 1) ℝ) =
          rotationMode 2 (1 : ℂ) t := by
    have h := rankOneOriginal_raising_mode n (0 : ℂ)
      f0 0 (1 : ℂ) hf0Mode t
    simp only [Int.cast_zero, zero_add] at h
    change (rankOneOriginalLieAction 0 X f0).val.val
      (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ) =
        (1 / 2 : ℂ) • rotationMode 2 (1 : ℂ) t at h
    change (2 : ℂ) • (rankOneOriginalLieAction 0 X f0).val.val
      (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ) = _
    rw [h, smul_smul]
    norm_num
  obtain ⟨e, he⟩ := exists_rankOneOriginal_trivialCompact_realization
    n (0 : ℂ)
  refine ⟨e f2raw, ?_⟩
  intro t
  exact (he f2raw (rankOneSymplecticRotation t)).trans (hf2raw t)

