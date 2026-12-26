import ClassicalFPP.SectionThreeIntegralNaturality
import ClassicalFPP.SectionThreeDeformation

noncomputable section

open MeasureTheory Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionThree

variable {Ω M N L H : Type*} [MeasurableSpace Ω]
  [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup H] [Module ℂ H]

/-- A central displacement fixes a meromorphically continued compact
operator at every common regular value. The assertion follows from its
convergent integral expressions; constancy is not a hypothesis. -/
theorem meromorphic_central_twist_operator_constant
    (μ : Measure Ω) (derived : H →ₗ[ℂ] L) (ν ζ z : L →ₗ[ℂ] ℂ)
    (hz : z.comp derived = 0) (a : Ω → L) (ha : ∀ n, a n ∈ derived.range)
    (kernel : ℝ → M → Ω → N) (B : ℂ → ℂ → M →ₗ[ℂ] N)
    (hIntegral : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ u,
      B v s u = ∫ n, Complex.exp ((ν + (s : ℂ) • ζ + v • z) (a n)) • kernel s u n ∂μ)
    (hmero : ∀ v u, MeromorphicOn (fun s ↦ B v s u) Set.univ)
    (v w : ℂ) (hr : ∀ u, ContinuousAt (fun s ↦ B v s u) w)
    (hr₀ : ∀ u, ContinuousAt (fun s ↦ B 0 s u) w) : B v w = B 0 w := by
  ext u
  have he := meromorphic_eventuallyEq_of_positive_real (hmero v u) (hmero 0 u)
    (fun s hs ↦ by
      rw [hIntegral v s hs u, hIntegral 0 s hs u]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro n
      obtain ⟨y, hy⟩ := ha n
      have hzy : z (a n) = 0 := by
        rw [← hy]
        exact LinearMap.congr_fun hz y
      simp only [LinearMap.add_apply, LinearMap.smul_apply, hzy, smul_zero, add_zero])
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hr u).tendsto.mono_left nhdsWithin_le_nhds)
    ((hr₀ u).tendsto.mono_left nhdsWithin_le_nhds) (he w)

/-- The central twist in (D2) fixes the action on the detecting type of the
specified standard operator. The only analytic premises are its integral
formula in the convergence chamber and its meromorphic continuation, as in
Knapp–Stein II, §§6–8. The fixed compact realization is injective. -/
theorem standardIntertwiner_on_multiplicity_constant_of_central_integral
    {K F U W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K U) (η : Representation ℂ K W)
    (realization : (τ.IntertwiningMap η) →ₗ[ℂ] N) (hinj : Function.Injective realization)
    (μ : Measure Ω) (derived : H →ₗ[ℂ] L) (ν ζ z : L →ₗ[ℂ] ℂ)
    (hz : z.comp derived = 0) (a : Ω → L) (ha : ∀ n, a n ∈ derived.range)
    (kernel : ℝ → (τ.IntertwiningMap ρ) → Ω → N) (B : ℂ → ℂ → ρ.IntertwiningMap η)
    (hIntegral : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ f,
      realization ((B v s).comp f) =
        ∫ n, Complex.exp ((ν + (s : ℂ) • ζ + v • z) (a n)) • kernel s f n ∂μ)
    (hmero : ∀ v f, MeromorphicOn (fun s ↦ realization ((B v s).comp f)) Set.univ)
    (v w : ℂ) (hr : ∀ f, ContinuousAt (fun s ↦ realization ((B v s).comp f)) w)
    (hr₀ : ∀ f, ContinuousAt (fun s ↦ realization ((B 0 s).comp f)) w) :
    IntertwiningMap.llcomp τ ρ η (B v w) = IntertwiningMap.llcomp τ ρ η (B 0 w) := by
  let family := fun v s ↦ realization.comp (IntertwiningMap.llcomp τ ρ η (B v s))
  have h := meromorphic_central_twist_operator_constant μ derived ν ζ z hz a ha kernel family
    hIntegral hmero v w hr hr₀
  apply LinearMap.ext
  intro f
  exact hinj (LinearMap.congr_fun h f)

/-- The multiplicity assertion of Theorem 3.12 when the intermediate
factor is specified by its meromorphic compact integral. A central
displacement fixes that factor, and restricted injectivity fixes its rank. -/
theorem selected_detecting_dimension_of_central_integral_factorization
    {K F T Q : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ M]
    [AddCommGroup Q] [Module ℂ Q]
    {J : T → Type*} [∀ t, AddCommGroup (J t)] [∀ t, Module ℂ (J t)]
    (τ : Representation ℂ K F) [IsIrreducible τ] (η : ∀ t, Representation ℂ K (J t))
    (μ : Measure Ω) (derived : H →ₗ[ℂ] L) (ν ζ z : L →ₗ[ℂ] ℂ)
    (hz : z.comp derived = 0) (a : Ω → L) (ha : ∀ n, a n ∈ derived.range)
    (kernel : M → Ω → N) (B : ℂ → ℂ → M →ₗ[ℂ] N)
    (hIntegral : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ u,
      B v s u = ∫ n, Complex.exp ((ν + (s : ℂ) • ζ + v • z) (a n)) • kernel u n ∂μ)
    (hmero : ∀ v u, MeromorphicOn (fun s ↦ B v s u) Set.univ)
    (v : T → ℂ) (w : ℂ)
    (hr : ∀ t u, ContinuousAt (fun s ↦ B (v t) s u) w)
    (hr₀ : ∀ u, ContinuousAt (fun s ↦ B 0 s u) w)
    (long : T → M →ₗ[ℂ] Q) (complement : T → N →ₗ[ℂ] Q)
    (image : ∀ t, (τ.IntertwiningMap (η t)) ≃ₗ[ℂ] (long t).range)
    (factor : ∀ t, long t = (complement t).comp (B (v t) w))
    (injective : ∀ t, Set.InjOn (complement t) (B 0 w).range) :
    ∀ t, FiniteDimensional ℂ (isotypic τ (η t)) ∧
      Module.finrank ℂ (isotypic τ (η t)) =
        Module.finrank ℂ (B 0 w).range * Module.finrank ℂ F := by
  apply selected_detecting_dimension_constant τ η long (B 0 w) complement image
  · intro t
    rw [factor, meromorphic_central_twist_operator_constant
      μ derived ν ζ z hz a ha (fun _ ↦ kernel) B hIntegral hmero (v t) w (hr t) hr₀]
  · exact injective

end ClassicalFPP.SectionThree
