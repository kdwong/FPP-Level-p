import ClassicalFPP.SplitSymplecticEndRankOneRootLie
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration

/-!
# Smoothness of the original rank-one compact rotation

The explicit rotation curve in the original symplectic compact subgroup is a
continuous one-parameter subgroup. Consequently it is smooth for every
finite-dimensional Lie group structure on that subgroup.
-/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false

theorem rankOneSymplecticRotation_compact_smooth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [ChartedSpace V (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, V) ∞ (symplecticOrthogonalSubgroup (Fin 1))] :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ rankOneSymplecticRotation := by
  let q : Multiplicative ℝ →* symplecticOrthogonalSubgroup (Fin 1) :=
    { toFun := fun t ↦ rankOneSymplecticRotation t.toAdd
      map_one' := rankOneSymplecticRotation_zero
      map_mul' := fun s t ↦ rankOneSymplecticRotation_add s.toAdd t.toAdd }
  have hq : Continuous q := continuous_rankOneSymplecticRotation
  letI : ChartedSpace ℝ (Multiplicative ℝ) := inferInstanceAs (ChartedSpace ℝ ℝ)
  letI : LieGroup 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) :=
    { toContMDiffMul :=
        { toIsManifold := inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)
          contMDiff_mul := by
            change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
              (fun x : ℝ × ℝ ↦ x.1 + x.2)
            rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
            exact (contDiff_fst.add contDiff_snd).contMDiff }
      contMDiff_inv := show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ -x) from
        contDiff_neg.contMDiff }
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
    (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V)) q hq

/-- The original compact rotation is normalized by the differential of the
explicit special-linear isomorphism. -/
theorem rankOneSymplecticRotation_isNormalized
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [ChartedSpace V (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, V) ∞ (symplecticOrthogonalSubgroup (Fin 1))] :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    IsNormalizedRootRotation
      (IG := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IK := 𝓘(ℝ, V))
      (Subgroup.subtype (symplecticOrthogonalSubgroup (Fin 1)))
      rankOneSymplecticRootLieHom rankOneSymplecticRotation := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  refine ⟨rankOneSymplecticRotation_compact_smooth,
    rankOneSymplecticRotation_zero, rankOneSymplecticRotation_add, ?_⟩
  have hd := mfderiv_map_sl2Rotation
    real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
    rankOneSymplecticSL2_inverse_smooth
  have hroot := rankOneSymplecticRootLieHom_eq_mfderiv
    (sl2TangentLieEquiv.symm sl2CompactGenerator)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t : ℝ ↦ real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
        (sl2Rotation t)) 0 1 = rankOneSymplecticRootLieHom sl2CompactGenerator
  simpa only [sl2TangentLieEquiv.apply_symm_apply] using hd.trans hroot
