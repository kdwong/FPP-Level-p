import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplementarySubgroups
import LieGroups.Manifold.LocalSections

/-! Local smooth factorization for a closed subgroup and a compact subgroup. -/

noncomputable section

open Function Filter Set
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff Topology Pointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP

/-- At a point where its differential is surjective, a smooth map from
a finite-dimensional real Lie group admits a smooth local section. -/
private theorem exists_localSection_of_surjective_mfderiv_at_one
    {A G EA EG HA HG : Type*} [Group A] [Group G]
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [CompleteSpace EA]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace A] [TopologicalSpace G] [TopologicalSpace HA] [TopologicalSpace HG]
    {IA : ModelWithCorners ℝ EA HA} {IG : ModelWithCorners ℝ EG HG}
    [ChartedSpace HA A] [ChartedSpace HG G] [LieGroup IA ∞ A] [LieGroup IG ∞ G]
    [T2Space A] [BoundarylessManifold IA A]
    (f : A → G) (hf : ContMDiff IA IG ∞ f) (hf₀ : f 1 = 1)
    (hd : Function.Surjective (mfderiv IA IG f 1)) :
    ∃ s : G → A, ContMDiffAt IG IA ∞ s 1 ∧ (f ∘ s) =ᶠ[𝓝 1] id := by
  let D : EA →L[ℝ] EG := mfderiv IA IG f 1
  let : FiniteDimensional ℝ EG := FiniteDimensional.of_surjective D.toLinearMap hd
  obtain ⟨r, hr⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  let e (x : EG) : A := lieGroupExp (I := IA) (r x)
  have he : ContMDiff 𝓘(ℝ, EG) IA ∞ e :=
    contMDiff_lieGroupExp.comp r.toContinuousLinearMap.contMDiff
  have he₀ : e 0 = 1 := by simp only [e, map_zero, lieGroupExp_zero]
  have hdE (X : EG) : mfderiv 𝓘(ℝ, EG) IA e 0 X = r X := by
    let γ (t : ℝ) : EG := t • X
    have hγ : HasDerivAt γ X 0 := by
      simpa only [γ, id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const X
    have hγD : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EG) γ 0 (1 : ℝ) = X := by
      rw [mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv]
      exact one_smul ℝ X
    have hc := mfderiv_comp_apply_of_eq (0 : ℝ)
      (he.mdifferentiableAt (x := (0 : EG)) (by simp)) hγ.differentiableAt.mdifferentiableAt
      (show γ 0 = 0 by simp [γ]) (1 : ℝ)
    have hline : e ∘ γ = fun t : ℝ ↦ lieGroupExp (I := IA) (t • r X) :=
      funext fun t ↦ congrArg (lieGroupExp (I := IA) (G := A)) (map_smul r t X)
    rw [hline, mfderiv_lieGroupExp_smul_zero, hγD] at hc
    exact hc.symm
  let F := f ∘ e
  have hF := hf.comp he
  have hF₀ : F 0 = 1 := by
    change f (e 0) = 1
    rw [he₀, hf₀]
  have hD : (ContinuousLinearEquiv.refl ℝ EG).toContinuousLinearMap = mfderiv 𝓘(ℝ, EG) IG F 0 := by
    apply ContinuousLinearMap.ext
    intro X
    have hc := mfderiv_comp_apply_of_eq (0 : EG)
      (hf.mdifferentiableAt (x := (1 : A)) (by simp))
      (he.mdifferentiableAt (x := (0 : EG)) (by simp)) he₀ X
    rw [hdE X] at hc
    exact (DFunLike.congr_fun hr X).symm.trans hc.symm
  have hl := TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hF.contMDiffOn isOpen_univ
    (mem_univ (0 : EG)) BoundarylessManifold.isInteriorPoint (by simp) hD
  rw [← hF₀]
  exact ⟨e ∘ hl.localInverse, he.contMDiffAt.comp _ hl.localInverse_contMDiffAt,
    hl.localInverse_eventuallyEq_right⟩

/-- If the real tangent images of two smooth subgroup homomorphisms span
the ambient Lie algebra, their product admits smooth local factorizations
whenever the first image is closed and the second image is compact and
meets every connected component. -/
theorem hasContMDiffLocalSections_subgroup_mul
    {P K G EP EK EG HP HK HG : Type*} [Group P] [Group K] [Group G]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] [CompleteSpace EP]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [CompleteSpace EK]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace P] [TopologicalSpace K] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace HP] [TopologicalSpace HK] [TopologicalSpace HG]
    {IP : ModelWithCorners ℝ EP HP} {IK : ModelWithCorners ℝ EK HK} {IG : ModelWithCorners ℝ EG HG}
    [ChartedSpace HP P] [ChartedSpace HK K] [ChartedSpace HG G]
    [LieGroup IP ∞ P] [LieGroup IK ∞ K] [LieGroup IG ∞ G]
    [T2Space P] [T2Space K] [BoundarylessManifold IP P] [BoundarylessManifold IK K]
    (p : P →* G) (k : K →* G) (hp : ContMDiff IP IG ∞ p) (hk : ContMDiff IK IG ∞ k)
    (hpclosed : IsClosed (p.range : Set G)) (hkcompact : IsCompact (k.range : Set G))
    (hmeet : ∀ g : G, ∃ a : K, k a ∈ connectedComponent g)
    (hsum : Function.Surjective
      ((mfderiv IP IG p 1).coprod (mfderiv IK IG k 1))) :
    LieGroups.Manifold.HasContMDiffLocalSections (IP.prod IK) IG ∞
      (fun u : P × K ↦ p u.1 * k u.2) := by
  let f (u : P × K) := p u.1 * k u.2
  have hf : ContMDiff (IP.prod IK) IG ∞ f := (hp.comp contMDiff_fst).mul (hk.comp contMDiff_snd)
  have hf₀ : f 1 = 1 := by simp [f]
  have hd : Function.Surjective (mfderiv (IP.prod IK) IG f 1) := by
    have he (v : EP × EK) :
        mfderiv (IP.prod IK) IG f (1 : P × K) v =
          ((mfderiv IP IG p 1).coprod (mfderiv IK IG k 1)) v := by
      change mfderiv (IP.prod IK) IG f (1, 1) v = _
      rw [mfderiv_prod_eq_add_apply (hf.mdifferentiableAt (by simp))]
      have hp₁ : (fun a : P ↦ f (a, 1)) = p := funext fun a ↦ by simp [f]
      have hk₁ : (fun a : K ↦ f (1, a)) = k := funext fun a ↦ by simp [f]
      rw [hp₁, hk₁]
      rfl
    exact (funext he).symm ▸ hsum
  obtain ⟨s, hs, hfs⟩ := exists_localSection_of_surjective_mfderiv_at_one f hf hf₀ hd
  have hrange : range f = (p.range : Set G) * (k.range : Set G) := by
    ext g
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨p a, ⟨a, rfl⟩, k b, ⟨b, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
  have hclosed : IsClosed (range f) := hrange.symm ▸ hpclosed.mul_right_of_isCompact hkcompact
  have hloc : ∀ a : P, ∀ b : K, ∃ t : G → P × K,
      ContMDiffAt IG (IP.prod IK) ∞ t (f (a, b)) ∧
      (f ∘ t) =ᶠ[𝓝 (f (a, b))] id := by
    intro a b
    let z (y : G) := (p a)⁻¹ * y * (k b)⁻¹
    have hz : ContMDiff IG IG ∞ z := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have hz₀ : z (f (a, b)) = 1 := by dsimp [z, f]; group
    have hsz := hs.comp_of_eq hz.contMDiffAt hz₀
    refine ⟨fun y ↦ (a * (s (z y)).1, (s (z y)).2 * b),
      (contMDiffAt_const.mul hsz.fst).prodMk (hsz.snd.mul contMDiffAt_const), ?_⟩
    have ht : Tendsto z (𝓝 (f (a, b))) (𝓝 (1 : G)) :=
      hz₀ ▸ hz.continuous.continuousAt
    filter_upwards [hfs.comp_tendsto ht] with y hy
    change f (s (z y)) = z y at hy
    change f (a * (s (z y)).1, (s (z y)).2 * b) = y
    calc
      _ = p a * f (s (z y)) * k b := by simp only [f, map_mul, mul_assoc]
      _ = y := by rw [hy]; dsimp [z]; group
  have hopen : IsOpen (range f) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨t, _, ht⟩ := hloc a b
    filter_upwards [ht] with y hy
    exact ⟨t y, hy⟩
  intro y
  obtain ⟨a, ha⟩ := hmeet y
  have hka : k a ∈ range f := ⟨(1, a), by simp [f]⟩
  have hy : y ∈ range f :=
    IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ hka
      (by rw [← connectedComponent_eq ha]; exact mem_connectedComponent)
  obtain ⟨⟨b, c⟩, rfl⟩ := hy
  exact hloc b c

end ClassicalFPP
