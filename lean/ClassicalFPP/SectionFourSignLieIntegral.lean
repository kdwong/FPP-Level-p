import ClassicalFPP.SectionFourSignPrincipalIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneLieIntertwining
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation

/-! Full complex Lie intertwining for the constructed normalized principal-series
operator, from actual Borel differentials and the integrated root map. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The constructed compact integral intertwines the original full complex Lie
algebra under the actual root and Borel differential identities. Neither the
operator, its integral formula, nor Lie intertwining is assumed. -/
theorem exists_signPrincipal_normalized_Lie_integral
    {EG EB EK G A M W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] [CompleteSpace W]
    (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M W) (μ₀ : Representation ℂ K W)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ₀.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) K.subtype φ r)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ (sl2TangentLieEquiv X))
    (hπ : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    {κ s : ℝ} (hs : 0 < s) (hκ : centeredSineKernelMoment s κ ≠ 0)
    (hweights : ∀ v : W, ∃ v₁ v₂ : W, v = v₁ + v₂ ∧
      (∀ t : ℝ, μ₀ (r t) v₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • v₁) ∧
      ∀ t : ℝ, μ₀ (r t) v₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • v₂)
    (ν η : A →ₗ[ℝ] ℂ)
    (YH YE : GroupLieAlgebra 𝓘(ℝ, EB) B)
    (hYH : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 YH = φ sl2H)
    (hYE : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 YE = φ sl2E)
    (C₀ N : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, EB) B))
    (hspan : ∀ Y : GroupLieAlgebra 𝓘(ℝ, EB) B,
      ∃ (a c : ℝ) (Z W : GroupLieAlgebra 𝓘(ℝ, EB) B),
        Z ∈ C₀ ∧ W ∈ N ∧ Y = a • YH + c • YE + Z + W)
    (hfix : ∀ Z ∈ C₀, ∀ t : ℝ, LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) (r t : G)
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Z) =
        mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Z)
    (hpres : ∀ Z ∈ N, ∀ t : ℝ, ∃ Y : GroupLieAlgebra 𝓘(ℝ, EB) B,
      LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) (r t : G)
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Z) =
          mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∧
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y = 0)
    (hlogN : ∀ Z ∈ N, mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A)
      (fun b : B ↦ (logA b).toAdd) 1 Z = 0)
    (hlogE : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A)
      (fun b : B ↦ (logA b).toAdd) 1 YE = 0)
    (hparamC : ∀ Z ∈ C₀,
      ν (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Z) =
        η (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Z))
    (hsum : Function.Surjective ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
      (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1))) :
    let ρ₀ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    let Dlog := mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ roots η
    (ν + ρ₀) (Dlog YH) = ((s + 1 : ℝ) : ℂ) →
    (η + ρ₀) (Dlog YH) = -((s - 1 : ℝ) : ℂ) →
    ∃ T : P.toRepresentation.IntertwiningMap Q.toRepresentation,
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val ((r t * u : K) : G))) ∧
      (∀ (f : P.toSubmodule) (g : Q.toSubmodule) (v : W),
        (∀ u : K, f.val.val (u : G) = μ₀ u v) →
        (∀ u : K, g.val.val (u : G) = μ₀ u v) → T f = g) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f) := by
  intro ρ₀ Dlog P Q dP dQ hν hη
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  have hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom B.subtype continuous_subtype_val
  have hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  obtain ⟨T, hT, hnorm⟩ := exists_signPrincipal_normalized_compact_integral B K m logA
    hm hlog δ μ₀ hlogM hres b k hBK hb hk roots r hr.1.continuous hr.2.1
    hr.2.2.1 hπ hconj hs hκ hweights ν η
  refine ⟨T, hT, hnorm, ?_⟩
  have hAd := original_rootRotation_lieAdjoint_cartan_and_upper
    𝓘(ℝ, EG) 𝓘(ℝ, EK) K.subtype hK φ r hr Φ hΦ hdΦ
  let L : W →ₗ[ℂ] W := (centeredSineKernelMoment s κ)⁻¹ • μ₀ (r (-(Real.pi / 2)))
  apply realSineKernel_intertwines_lieAction_of_borel_decomposition
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) hB hK
    (fun g ↦ ⟨b g, k g, hBK g⟩) hsum m hm logA δ hlog roots ν η φ r hr
    (fun t ↦ (hAd t).1) (fun t ↦ (hAd t).2) YH YE hYH hYE
    C₀ N hspan hfix hpres hlogN hlogE hparamC hs hν hη L T
  intro f
  have he := hT f 1
  simpa only [L, LinearMap.smul_apply, Subgroup.coe_one, mul_one] using he

end ClassicalFPP.SectionFour
