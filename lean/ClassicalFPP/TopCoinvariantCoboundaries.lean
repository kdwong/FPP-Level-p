import ClassicalFPP.ActionCoinvariantDual
import ClassicalFPP.TopCochainProjection
import ClassicalFPP.CochainCoefficientExactness

noncomputable section

namespace ClassicalFPP.LieCochain

variable {N V : Type*} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup V] [Module ℂ V]

/-- If the adjoint trace vanishes, the kernel of the coefficient quotient
in top exterior degree consists precisely of the coboundaries. -/
theorem range_differential_top_eq_ker_coinvariants
    (ρ : N →ₗ[ℂ] Module.End ℂ V) (b : N →ₗ[ℂ] N →ₗ[ℂ] N)
    (hsk : ∀ x y, b y x = -b x y) (htrace : ∀ x, LinearMap.trace ℂ N (b x) = 0)
    {n : ℕ} (hn : Module.finrank ℂ N = n + 1) :
    LinearMap.range (differential ρ b n) =
      LinearMap.ker ((actionCoinvariantRelations ρ).mkQ.compAlternatingMapₗ ℂ) := by
  let S := actionCoinvariantRelations ρ
  let p := S.mkQ
  let D := differential ρ b n
  let L := ⋀[ℂ]^(n + 1) N
  let e : Cochain N V (n + 1) ≃ₗ[ℂ] (L →ₗ[ℂ] V) :=
    exteriorPower.alternatingMapLinearEquiv
  have hdim : Module.finrank ℂ L = 1 := by
    change Module.finrank ℂ (⋀[ℂ]^(n + 1) N) = 1
    rw [exteriorPower.finrank_eq, hn, Nat.choose_self]
  obtain ⟨ξ, hξ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ L)
  obtain ⟨ω, hω⟩ := Module.Projective.exists_dual_eq_one ℂ hξ
  let ev : Cochain N V (n + 1) →ₗ[ℂ] V :=
    (LinearMap.applyₗ (R := ℂ) (M₂ := V) ξ).comp e.toLinearMap
  have hev : Function.Injective ev := by
    intro f g h
    apply e.injective
    apply LinearMap.ext
    intro v
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' ξ hξ).mp hdim v
    rw [map_smul, map_smul]
    exact congrArg (fun y : V ↦ c • y) h
  have hp (x : N) (v : V) : p (ρ x v) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr
      ((le_iSup (fun y : N ↦ LinearMap.range (ρ y)) x) ⟨v, rfl⟩)
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact topCochainPostcompose_differential_eq_zero ρ b hsk htrace n hn p hp f
  · intro f hf
    have hf' : p.compAlternatingMap f = 0 := hf
    have hfv : ev f ∈ S := by
      apply (Submodule.Quotient.mk_eq_zero S).mp
      have h := congrArg exteriorPower.alternatingMapLinearEquiv hf'
      rw [exteriorPower.alternatingMapLinearEquiv_comp, map_zero] at h
      exact LinearMap.congr_fun h ξ
    have hS : S ≤ LinearMap.range (ev.comp D) := by
      apply iSup_le
      intro x
      rintro _ ⟨v, rfl⟩
      let F : Cochain N V (n + 1) :=
        e.symm ((LinearMap.toSpanSingleton ℂ V v).comp ω)
      have hF : ev F = v := by
        change e (e.symm _) ξ = v
        rw [e.apply_symm_apply, LinearMap.comp_apply, hω, LinearMap.toSpanSingleton_apply_one]
      have hz : differential ρ b (n + 1) F = 0 := by
        apply AlternatingMap.ext
        intro w
        rw [AlternatingMap.zero_apply]
        apply AlternatingMap.map_linearDependent
        intro hw
        have h := hw.fintype_card_le_finrank
        rw [Fintype.card_fin, hn] at h
        omega
      have h := cartan ρ b hsk x F
      rw [hz, map_zero, zero_add] at h
      have hc : D (insert x F) = (ρ x).compAlternatingMap F := by
        change differential ρ b n (insert x F) = _
        rw [h]
        change (ρ x).compAlternatingMap F - argumentAction (b x) (n + 1) F = _
        rw [argumentAction_top hn, htrace, zero_smul, sub_zero]
      refine ⟨insert x F, ?_⟩
      change ev (D (insert x F)) = ρ x v
      rw [hc]
      change exteriorPower.alternatingMapLinearEquiv ((ρ x).compAlternatingMap F) ξ = _
      rw [exteriorPower.alternatingMapLinearEquiv_comp, LinearMap.comp_apply]
      exact congrArg (ρ x) hF
    obtain ⟨g, hg⟩ := hS hfv
    exact ⟨g, hev hg⟩

/-- In positive top exterior degree, the quotient by the coboundaries
is the space of alternating top forms valued in the Lie coinvariants.
The comparison is the quotient on coefficients. -/
theorem exists_topCohomologyEquiv_coinvariantCochains
    (ρ : N →ₗ[ℂ] Module.End ℂ V) (b : N →ₗ[ℂ] N →ₗ[ℂ] N)
    (hsk : ∀ x y, b y x = -b x y) (htrace : ∀ x, LinearMap.trace ℂ N (b x) = 0)
    {n : ℕ} (hn : Module.finrank ℂ N = n + 1) :
    let R := LinearMap.range (differential ρ b n)
    let p := (actionCoinvariantRelations ρ).mkQ
    ∃ e : (Cochain N V (n + 1) ⧸ R) ≃ₗ[ℂ] Cochain N (ActionCoinvariants ρ) (n + 1),
      ∀ f, e (R.mkQ f) = p.compAlternatingMap f := by
  intro R p
  let q := p.compAlternatingMapₗ ℂ (ι := Fin (n + 1)) (M := N)
  have hker : R = q.ker := range_differential_top_eq_ker_coinvariants ρ b hsk htrace hn
  let f := R.liftQ q hker.le
  have hf : Function.Bijective f := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨v, rfl⟩ := R.mkQ_surjective z
      rw [Submodule.mem_bot]
      apply (Submodule.Quotient.mk_eq_zero R).mpr
      have hv : q v = 0 := LinearMap.mem_ker.mp hz
      rw [hker]
      exact LinearMap.mem_ker.mpr hv
    · intro g
      obtain ⟨v, hv⟩ := cochainPostcompose_surjective p
        (actionCoinvariantRelations ρ).mkQ_surjective (n + 1) g
      exact ⟨R.mkQ v, hv⟩
  exact ⟨LinearEquiv.ofBijective f hf, fun _ ↦ rfl⟩

end ClassicalFPP.LieCochain
