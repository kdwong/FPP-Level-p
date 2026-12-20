import ClassicalFPP.SplitSymplecticEndRankOneRotationFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The original rank-one symplectic Lie group

The explicit topological group isomorphism with the original real special
linear group transports its smooth manifold and Lie group structures to the
original rank-one symplectic matrix group. The isomorphism is a local
diffeomorphism for these structures.
-/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false

/-- The smooth atlas on the original rank-one symplectic group obtained from
its explicit matrix identification with `SL₂(ℝ)`. -/
@[instance_reducible] def rankOneSymplecticChartedSpace :
    ChartedSpace (ℝ × ℝ × ℝ) (Matrix.symplecticGroup (Fin 1) ℝ) :=
  localHomeomorphPullbackChartedSpace
    real_symplectic_fin_one_SL2_homeomorph.isLocalHomeomorph

/-- The transported atlas makes the original rank-one symplectic matrix group
a real Lie group. -/
theorem rankOneSymplecticLieGroup :
    letI := rankOneSymplecticChartedSpace
    LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := by
  letI : IsTopologicalGroup (Matrix.symplecticGroup (Fin 1) ℝ) :=
    real_symplectic_fin_one_SL2_homeomorph.toHomeomorph.isInducing.topologicalGroup
      real_symplectic_fin_one_SL2_homeomorph.toMonoidHom
  exact localHomeomorphPullback_lieGroup
    real_symplectic_fin_one_SL2_homeomorph.toMonoidHom
    real_symplectic_fin_one_SL2_homeomorph.isLocalHomeomorph

/-- The explicit rank-one symplectic--special-linear isomorphism is a local
diffeomorphism for the transported smooth structure. -/
theorem rankOneSymplecticSL2_isLocalDiffeomorph :
    letI := rankOneSymplecticChartedSpace
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (real_symplectic_fin_one_SL2_homeomorph :
        Matrix.symplecticGroup (Fin 1) ℝ → RealCoveringGroup.RealSL 2) := by
  exact localHomeomorphPullback_isLocalDiffeomorph
    real_symplectic_fin_one_SL2_homeomorph.isLocalHomeomorph

/-- Every entry of the original rank-one symplectic matrix is smooth for the
transported Lie group structure. -/
theorem rankOneSymplectic_entry_smooth
    (i j : Fin 1 ⊕ Fin 1) :
    letI := rankOneSymplecticChartedSpace
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : Matrix.symplecticGroup (Fin 1) ℝ ↦ g.val i j) := by
  letI := rankOneSymplecticChartedSpace
  have hE : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (real_symplectic_fin_one_SL2_homeomorph :
        Matrix.symplecticGroup (Fin 1) ℝ → RealCoveringGroup.RealSL 2) :=
    rankOneSymplecticSL2_isLocalDiffeomorph.contMDiff
  rcases i with (i | i) <;> rcases j with (j | j) <;>
    fin_cases i <;> fin_cases j
  · exact (contMDiff_sl2Entry 0 0).comp hE
  · exact (contMDiff_sl2Entry 0 1).comp hE
  · exact (contMDiff_sl2Entry 1 0).comp hE
  · exact (contMDiff_sl2Entry 1 1).comp hE

/-- The explicit original rank-one rotation curve is smooth as a curve in
the transported symplectic Lie group. -/
theorem rankOneSymplecticRotation_ambient_smooth :
    letI := rankOneSymplecticChartedSpace
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun t : ℝ ↦
        (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ)) := by
  letI := rankOneSymplecticChartedSpace
  intro t
  apply (contMDiffAt_into_pullback
    (V := ℝ × ℝ × ℝ)
    real_symplectic_fin_one_SL2_homeomorph.isLocalHomeomorph).mpr
  constructor
  · exact (real_symplectic_fin_one_SL2_homeomorph.symm.continuous.comp
      continuous_sl2Rotation).continuousAt
  · change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun s : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph
        (real_symplectic_fin_one_SL2_homeomorph.symm (sl2Rotation s))) t
    simpa using contMDiff_sl2Rotation.contMDiffAt

/-- The original rank-one compact symplectic subgroup admits a Lie group
structure for which its inclusion in the original rank-one symplectic Lie
group is smooth. -/
theorem exists_rankOneSymplecticCompact_smooth_inclusion :
    ∃ d : ℕ, ∃ c : ChartedSpace (Fin d → ℝ)
        (symplecticOrthogonalSubgroup (Fin 1)),
      letI := c
      letI := rankOneSymplecticChartedSpace
      LieGroup 𝓘(ℝ, Fin d → ℝ) ∞
          (symplecticOrthogonalSubgroup (Fin 1)) ∧
        ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1))) := by
  obtain ⟨d, c, hc⟩ := exists_symplecticOrthogonalSubgroup_lieStructure 1
  refine ⟨d, c, ?_⟩
  letI := c
  letI : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞
      (symplecticOrthogonalSubgroup (Fin 1)) := hc
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact ⟨hc, TauCeti.Lie.contMDiff_of_continuous_monoidHom
    (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1)))
    continuous_subtype_val⟩

