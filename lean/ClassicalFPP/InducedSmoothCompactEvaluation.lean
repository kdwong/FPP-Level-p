import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicCompactSmoothness

/-! Comparison with the smooth sections by restriction to a compact subgroup. -/

noncomputable section

open Representation Function
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP

variable {P K G EP EK EG HP HK HG V : Type*} [Group P] [Group K] [Group G]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace P] [TopologicalSpace K] [TopologicalSpace G]
  [TopologicalSpace HP] [TopologicalSpace HK] [TopologicalSpace HG]
  {IP : ModelWithCorners ℝ EP HP} {IK : ModelWithCorners ℝ EK HK} {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HP P] [ChartedSpace HK K] [ChartedSpace HG G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- A compact realization on finite inducing vectors with the prescribed
evaluation extends to smooth, compact-finite sections on the whole group. -/
theorem smooth_equiv_of_compact_evaluation [LieGroup IG ∞ G]
    {C U Z : Type*} [Group C] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Z] [Module ℂ Z]
    (p : P →* G) (k : K →* G) (j : C →* P) (i : C →* K)
    (hcomm : ∀ c, p (j c) = k (i c))
    (σ : Representation ℂ P V)
    (hC : ∀ (a : P) (u : K), p a = k u → ∃ c, j c = a ∧ i c = u)
    (hk : ContMDiff IK IG ∞ k)
    (hσ : ∀ v ∈ kFiniteVectors (σ.comp j), ContMDiff IP 𝓘(ℝ, V) ∞ (fun a : P ↦ σ a v))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (IP.prod IK) IG ∞
      (fun u : P × K ↦ p u.1 * k u.2))
    (π : Representation ℂ K U) (ρ : Representation ℂ C Z) (ev : U →ₗ[ℂ] Z)
    (hbase : ∃ f : π.IntertwiningMap (smoothLocallyFinitePart IK (coind i ρ)).toRepresentation,
      Function.Bijective f ∧ ∀ z u, (f z).val.val u = ev (π u z))
    (a : IntertwiningMap ρ (σ.comp j)) (ha : Injective a)
    (hfin : ∀ w ∈ kFiniteVectors (σ.comp j), ∃ z, a z = w) :
    let W := smoothCompactFiniteSections (IG := IG) p k σ
    ∃ E : Representation.Equiv π W.toRepresentation,
      ∀ z u, (E z).val.val (k u) = a (ev (π u z)) := by
  intro W
  obtain ⟨eₛ, hₛ⟩ := exists_smoothCompactFinite_restriction_of_finite_inducing (IK := IK)
    p k j i hcomm σ hC hk hσ hfac
  obtain ⟨eₐ, hₐ⟩ := exists_smoothCompactCoinduction_equiv_of_contains_finite
    (IK := IK) i a ha hfin
  obtain ⟨f₀, hf₀, h₀⟩ := hbase
  let e₀ := f₀.ofBijective hf₀
  refine ⟨e₀.trans (eₐ.trans eₛ.symm), ?_⟩
  intro z u
  let f := eₐ (e₀ z)
  change (eₛ.symm f).val.val (k u) = a (ev (π u z))
  calc
    _ = (eₛ (eₛ.symm f)).val.val u := (hₛ (eₛ.symm f) u).symm
    _ = f.val.val u := congrArg (fun q ↦ q.val.val u) (eₛ.apply_symm_apply f)
    _ = a ((f₀ z).val.val u) := hₐ (e₀ z) u
    _ = _ := congrArg a (h₀ z u)

end ClassicalFPP
