import SharedGK.Modules.Basic
import AlgebraicFPP.RegularMultiplicityProduct

noncomputable section

open Filter Topology
set_option autoImplicit false
set_option Elab.async false
namespace ClassicalFPP.SectionThree

variable {M N H : Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [AddCommGroup H] [Module ℂ H]

/-- Let the meromorphic vector f have regular image under a family E of
linear maps. If E is injective at the given point, the leading term of
a pole would have to lie in its kernel. -/
theorem meromorphic_limit_of_injective_image {z : ℂ} {f : ℂ → N}
    (hf : MeromorphicAt f z) (E : ℂ → N →ₗ[ℂ] H) (D : ℂ → H)
    (hi : Function.Injective (E z))
    (hd : ∀ l : Module.Dual ℂ H, ContinuousAt (fun s ↦ l (D s)) z)
    (he : ∀ (y : N) (l : Module.Dual ℂ H),
      ContinuousAt (fun p : ℂ × N ↦ l (E p.1 p.2)) (z,y))
    (hp : ∀ᶠ s in 𝓝[≠] z, D s = E s (f s)) :
    ∃ y, Tendsto f (𝓝[≠] z) (𝓝 y) := by
  apply tendsto_nhds_of_meromorphicOrderAt_nonneg hf
  by_contra! hneg
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
  have hn : m < 0 := by simpa [← hm] using hneg
  obtain ⟨g, hg, hne, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm.symm
  have hmul : ∀ᶠ s in 𝓝[≠] z, (s-z)^(-m) • D s = E s (g s) := by
    filter_upwards [hp, hfg, self_mem_nhdsWithin] with s hs hs' hsz
    have hu : (s-z)^m ≠ 0 := zpow_ne_zero _ (sub_ne_zero.mpr hsz)
    rw [hs, hs', map_smul, smul_smul, zpow_neg, inv_mul_cancel₀ hu, one_smul]
  apply hne
  apply hi
  rw [map_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have ha : ContinuousAt (fun s ↦ l (E s (g s))) z :=
    (he (g z) l).comp (f := fun s ↦ (s,g s)) (continuousAt_id.prodMk hg.continuousAt)
  obtain ⟨n, hnm⟩ : ∃ n : ℕ, (n : ℤ) = -m := ⟨(-m).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hn' : n ≠ 0 := by omega
  have hb : ContinuousAt (fun s ↦ (s-z)^n * l (D s)) z :=
    ((continuousAt_id.sub continuousAt_const).pow n).mul (hd l)
  have hb' : Tendsto (fun s ↦ (s-z)^n * l (D s)) (𝓝[≠] z) (𝓝 0) := by
    simpa only [sub_self, zero_pow hn', zero_mul] using
      (hb.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z)
    (ha.tendsto.mono_left nhdsWithin_le_nhds) hb' ?_
  filter_upwards [hmul] with s hs
  rw [← hs, map_smul, ← hnm, zpow_natCast, smul_eq_mul]

end ClassicalFPP.SectionThree
