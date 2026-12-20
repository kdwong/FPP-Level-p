import ClassicalFPP.SplitSymplecticEndRankOneCompactIntegral
import ClassicalFPP.SplitSymplecticEndRankOneTangentSum
import ClassicalFPP.SplitSymplecticEndRankOneActionSpecialization
import ClassicalFPP.SplitSymplecticEndRankOnePrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneLieIntertwining
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation

/-! Lie-algebra intertwining for the normalized compact integral on the
original rank-one symplectic principal series. -/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd Langlands.RealCoveringGroups Representation LieAlgebra
open scoped Manifold ContDiff TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For positive real parameter, the normalized sine integral on the actual
rank-one symplectic principal series intertwines the full complexified Lie
algebra action. -/
theorem exists_rankOneOriginal_normalized_Lie_integral
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (s : ℝ) (hs : 0 < s) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := normalizedPrincipalSeries 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      (((s : ℂ) • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
    let Q := normalizedPrincipalSeries 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      ((-(s : ℂ)) • Algebra.linearMap ℝ ℂ + Algebra.linearMap ℝ ℂ)
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      (((s : ℂ) • Algebra.linearMap ℝ ℂ) + Algebra.linearMap ℝ ℂ)
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, ℝ × ℝ × ℝ)
      (realLineParabolic 1 0) (symplecticOrthogonalSubgroup (Fin 1))
      (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
      ((-(s : ℂ)) • Algebra.linearMap ℝ ℂ + Algebra.linearMap ℝ ℂ)
    ∃ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : symplecticOrthogonalSubgroup (Fin 1)),
        (T f).val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) =
          (centeredSineKernelMoment s 0)⁻¹ •
            ∫ t in (0 : ℝ)..Real.pi,
              ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
                f.val.val ((rankOneSymplecticRotation t * u :
                  symplecticOrthogonalSubgroup (Fin 1)) :
                    Matrix.symplecticGroup (Fin 1) ℝ)) ∧
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ)
          (Matrix.symplecticGroup (Fin 1) ℝ)) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f)) ∧
      ∀ (f : P.toSubmodule) (g : Q.toSubmodule),
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          f.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          g.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        T f = g := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  letI : IsTopologicalGroup (Matrix.symplecticGroup (Fin 1) ℝ) :=
    real_symplectic_fin_one_SL2_homeomorph.toHomeomorph.isInducing.topologicalGroup
      real_symplectic_fin_one_SL2_homeomorph.toMonoidHom
  dsimp only
  let B := realLineParabolic 1 0
  let K := symplecticOrthogonalSubgroup (Fin 1)
  let m : B →* PUnit.{1} := 1
  let logA := logRealLineCharacter 1 0
  let δ : Representation ℂ PUnit.{1} ℂ := Representation.trivial ℂ PUnit.{1} ℂ
  let ν : ℝ →ₗ[ℝ] ℂ := (s : ℂ) • Algebra.linearMap ℝ ℂ + Algebra.linearMap ℝ ℂ
  let η : ℝ →ₗ[ℝ] ℂ := (-(s : ℂ)) • Algebra.linearMap ℝ ℂ + Algebra.linearMap ℝ ℂ
  obtain ⟨T, hT, hnorm⟩ := exists_rankOneOriginal_normalized_compact_integral n s hs
  refine ⟨T, hT, ?_, hnorm⟩
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ B.subtype :=
    rankOneParabolic_inclusion_smooth
  have hK : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ K.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hBK (g : Matrix.symplecticGroup (Fin 1) ℝ) :
      ∃ b : B, ∃ k : K, (b : Matrix.symplecticGroup (Fin 1) ℝ) * k = g :=
    ⟨rankOneOriginalParabolicFactor g, rankOneOriginalCompactFactor g,
      (rankOneOriginal_smooth_parabolic_compact g).symm⟩
  have hsum := rankOneOriginal_parabolic_compact_tangentSum_surjective n
  have hr := rankOneSymplecticRotation_isNormalized (V := Fin n → ℝ)
  have hAd := original_rootRotation_lieAdjoint_cartan_and_upper
    𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ) K.subtype hK
    rankOneSymplecticRootLieHom rankOneSymplecticRotation hr
    real_symplectic_fin_one_SL2_homeomorph.symm.toMonoidHom
    rankOneSymplecticSL2_inverse_smooth rankOneSymplecticRootLieHom_eq_mfderiv
  have hYH := rankOneParabolicH_inclusion_deriv
  have hYE := rankOneParabolicE_inclusion_deriv
  have hspan (Y : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B) :
      ∃ (a c : ℝ) (Z W : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B),
        Z ∈ (⊥ : Submodule ℝ _) ∧ W ∈ (⊥ : Submodule ℝ _) ∧
          Y = a • rankOneParabolicH + c • rankOneParabolicE + Z + W := by
    obtain ⟨a, c, h⟩ := rankOneParabolic_tangent_decomposition Y
    refine ⟨a, c, 0, 0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    simpa only [add_zero] using h
  have hfix : ∀ Z ∈ (⊥ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B)),
      ∀ t : ℝ, LieGroups.lieAdjoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) B.subtype 1 Z) =
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) B.subtype 1 Z := by
    intro Z hZ t
    subst Z
    have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        B.subtype 1 (0 : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B) = 0 := map_zero _
    rw [hd]
    exact map_zero _
  have hpres : ∀ W ∈ (⊥ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B)),
      ∀ t : ℝ, ∃ Y : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B,
        LieGroups.lieAdjoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
          (rankOneSymplecticRotation t : Matrix.symplecticGroup (Fin 1) ℝ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) B.subtype 1 W) =
            mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) B.subtype 1 Y ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
          (fun b : B ↦ (logA b).toAdd) 1 Y = 0 := by
    intro W hW t
    subst W
    refine ⟨0, ?_, map_zero _⟩
    have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        B.subtype 1 (0 : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B) = 0 := map_zero _
    rw [hd]
    exact map_zero _
  have hlogS : ∀ W ∈ (⊥ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B)),
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
        (fun b : B ↦ (logA b).toAdd) 1 W = 0 := by
    intro W hW
    subst W
    simp
  have hparamC : ∀ Z ∈ (⊥ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) B)),
      ν (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
        (fun b : B ↦ (logA b).toAdd) 1 Z) =
      η (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
        (fun b : B ↦ (logA b).toAdd) 1 Z) := by
    intro Z hZ
    subst Z
    simp
  have hν :
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
        (∑ α ∈ (∅ : Finset (ℝ →ₗ[ℝ] ℝ)), α))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
          (fun b : B ↦ (logA b).toAdd) 1 rankOneParabolicH) =
            ((s + 1 : ℝ) : ℂ) := by
    convert rankOneOriginal_emptyRoot_parameter (s : ℂ) using 1 <;>
      push_cast <;> ring
  have hη :
      (η + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
        (∑ α ∈ (∅ : Finset (ℝ →ₗ[ℝ] ℝ)), α))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
          (fun b : B ↦ (logA b).toAdd) 1 rankOneParabolicH) =
            -(((s - 1 : ℝ) : ℂ)) := by
    convert rankOneOriginal_emptyRoot_parameter (-(s : ℂ)) using 1 <;>
      push_cast <;> ring
  let L : ℂ →ₗ[ℂ] ℂ := (centeredSineKernelMoment s 0)⁻¹ • LinearMap.id
  apply realSineKernel_intertwines_lieAction_of_borel_decomposition
    𝓘(ℝ, ℝ × ℝ × ℝ) B K 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ)
    hB hK hBK hsum m continuous_const logA δ rankOneParabolic_log_smooth
    (∅ : Finset (ℝ →ₗ[ℝ] ℝ)) ν η rankOneSymplecticRootLieHom
    rankOneSymplecticRotation hr
    (fun t ↦ (hAd t).1) (fun t ↦ (hAd t).2)
    rankOneParabolicH rankOneParabolicE hYH hYE
    ⊥ ⊥ hspan hfix hpres hlogS rankOneParabolic_log_deriv_E
    hparamC hs hν hη L T
  intro f
  have he := hT f 1
  simpa only [L, LinearMap.smul_apply, LinearMap.id_apply,
    Subgroup.coe_one, mul_one] using he

/-- The positive-parameter intertwining integral, expressed on the original
rank-one principal series and its differentiated action. -/
theorem exists_rankOneOriginal_named_normalized_Lie_integral
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (s : ℝ) (hs : 0 < s) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let P := rankOneOriginalPrincipalSeries (s : ℂ)
    let Q := rankOneOriginalPrincipalSeries (-(s : ℂ))
    ∃ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : symplecticOrthogonalSubgroup (Fin 1)),
        (T f).val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) =
          (centeredSineKernelMoment s 0)⁻¹ •
            ∫ t in (0 : ℝ)..Real.pi,
              ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
                f.val.val ((rankOneSymplecticRotation t * u :
                  symplecticOrthogonalSubgroup (Fin 1)) :
                    Matrix.symplecticGroup (Fin 1) ℝ)) ∧
      (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ)
          (Matrix.symplecticGroup (Fin 1) ℝ)) (f : P.toSubmodule),
        T (rankOneOriginalLieAction (s : ℂ) X f) =
          rankOneOriginalLieAction (-(s : ℂ)) X (T f)) ∧
      ∀ (f : P.toSubmodule) (g : Q.toSubmodule),
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          f.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        (∀ u : symplecticOrthogonalSubgroup (Fin 1),
          g.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) = 1) →
        T f = g := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
    (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  obtain ⟨T, hT, hLie, hnorm⟩ := exists_rankOneOriginal_normalized_Lie_integral n s hs
  exact ⟨T, hT, hLie, hnorm⟩
