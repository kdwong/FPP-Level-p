import ClassicalFPP.SplitSymplecticEndRankOneCompactEndpoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealRankOneIntegral

/-!
# The normalized compact integral on the original rank-one symplectic group

The original smooth parabolic--compact factorization and the two-element
compact intersection specialize the general real rank-one compact integral
to the original symplectic principal series. The resulting map is a compact
group intertwiner and is normalized on the spherical vector.
-/

noncomputable section
open ClassicalFPP.SplitSymplecticEnd Langlands.RealCoveringGroups Representation
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_rankOneOriginal_normalized_compact_integral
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
    ∃ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : symplecticOrthogonalSubgroup (Fin 1)),
        (T f).val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) =
          (centeredSineKernelMoment s 0)⁻¹ •
            ∫ t in (0 : ℝ)..Real.pi,
              ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
                f.val.val ((rankOneSymplecticRotation t * u :
                  symplecticOrthogonalSubgroup (Fin 1)) :
                    Matrix.symplecticGroup (Fin 1) ℝ)) ∧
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
  let μ₀ : Representation ℂ K ℂ := Representation.trivial ℂ K ℂ
  have hm : Continuous m := continuous_const
  have hlog : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : B ↦ (logA p).toAdd) := rankOneParabolic_log_smooth
  have hlogM : logA.comp (K.subtype.subgroupComap B) = 1 :=
    rankOne_logRealLineCharacter_compact
  have hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ₀.comp (B.comap K.subtype).subtype := rfl
  have hBK (g : Matrix.symplecticGroup (Fin 1) ℝ) :
      (rankOneOriginalParabolicFactor g : Matrix.symplecticGroup (Fin 1) ℝ) *
        (rankOneOriginalCompactFactor g : Matrix.symplecticGroup (Fin 1) ℝ) = g :=
    (rankOneOriginal_smooth_parabolic_compact g).symm
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      rankOneOriginalParabolicFactor := rankOneOriginalParabolicFactor_smooth
  have hk : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      rankOneOriginalCompactFactor := rankOneOriginalCompactFactor_smooth n
  have hπ : rankOneSymplecticRotation Real.pi ∈ B.comap K.subtype :=
    rankOneSymplecticRotation_pi_mem_intersection
  have hconj (c : B.comap K.subtype) :
      (∀ t : ℝ, rankOneSymplecticRotation t * (c : K) =
        (c : K) * rankOneSymplecticRotation t) ∨
      (∀ t : ℝ, rankOneSymplecticRotation t * (c : K) =
        (c : K) * rankOneSymplecticRotation (-t)) :=
    Or.inl (rankOne_compact_intersection_commutes_rotation c)
  have hweights (v : ℂ) : ∃ v₁ v₂ : ℂ,
      v = v₁ + v₂ ∧
      (∀ t : ℝ, μ₀ (rankOneSymplecticRotation t) v₁ =
        Complex.exp ((((0 : ℝ) * t : ℝ) : ℂ) * Complex.I) • v₁) ∧
      ∀ t : ℝ, μ₀ (rankOneSymplecticRotation t) v₂ =
        Complex.exp ((((-(0 : ℝ)) * t : ℝ) : ℂ) * Complex.I) • v₂ := by
    refine ⟨v, 0, by simp, ?_, ?_⟩
    · intro t
      simp [μ₀]
    · intro t
      simp
  let ν : ℝ →ₗ[ℝ] ℂ :=
    (s : ℂ) • Algebra.linearMap ℝ ℂ + Algebra.linearMap ℝ ℂ
  let η : ℝ →ₗ[ℝ] ℂ :=
    (-(s : ℂ)) • Algebra.linearMap ℝ ℂ + Algebra.linearMap ℝ ℂ
  obtain ⟨T, hT, hnorm⟩ := exists_original_normalized_real_rankOne_compact_integral
    B K m logA hm hlog δ μ₀ hlogM hres
    rankOneOriginalParabolicFactor rankOneOriginalCompactFactor hBK hb hk
    (∅ : Finset (ℝ →ₗ[ℝ] ℝ))
    rankOneSymplecticRotation continuous_rankOneSymplecticRotation
    rankOneSymplecticRotation_zero rankOneSymplecticRotation_add
    hπ hconj hs (by norm_num : |(0 : ℝ)| < 1) hweights ν η
  refine ⟨T, ?_, ?_⟩
  · intro f u
    have h := hT f u
    simpa only [μ₀, Representation.trivial_apply, one_smul] using h
  · intro f g hf hg
    exact hnorm f g 1 hf hg
