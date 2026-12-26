import ClassicalFPP.CompactRootPairingSign
import ClassicalFPP.RestrictedSignedRootNorm
import ClassicalFPP.LowestTypeChamberGrading
import ClassicalFPP.FullCartanRootNorm
import ClassicalFPP.OrdinaryInductionPositiveSystem
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Filter LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Topology

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "W" => Module.Dual ℂ Q.C.h
local notation "i" => C.includeCompact
local notation "B₀" => D.weightForm
local notation "σ" => C.thetaRootPairingAut

/-- Dominance on the compact Cartan relative to a specified full root base. -/
def IsDominantFor (b : (R).Base) (ν : C.Weight) : Prop :=
  C.IsRealWeight ν ∧ ∀ α : Φ, b.IsPos α → 0 ≤ B₀ ν (C.root α)

/-- Orthogonal projection to the indicated closed positive chamber. -/
def IsProjectionFor (b : (R).Base) (ν «λ» : C.Weight) : Prop :=
  C.IsDominantFor b «λ» ∧
    ∀ z, C.IsDominantFor b z → B₀ (ν - «λ») (ν - «λ») ≤ B₀ (ν - z) (ν - z)

/-- Every real compact weight has a nearest point in the closed cone
defined by nonnegative pairings with a set of restricted roots. -/
theorem exists_min_weightForm_on_root_cone (roots : Φ → Prop)
    (ν : C.Weight) (hν : C.IsRealWeight ν) :
    ∃ «λ» : C.Weight, (C.IsRealWeight «λ» ∧ ∀ α : Φ, roots α → 0 ≤ B₀ «λ» (C.root α)) ∧
      ∀ z : C.Weight, (C.IsRealWeight z ∧ ∀ α : Φ, roots α → 0 ≤ B₀ z (C.root α)) →
        B₀ (ν - «λ») (ν - «λ») ≤ B₀ (ν - z) (ν - z) := by
  let E := C.realWeightSpace
  letI innerCore : InnerProductSpace.Core ℝ E :=
    { inner := fun x y ↦ B₀ x.val y.val
      conj_inner_symm := fun x y ↦ by
        change B₀ y.val x.val = B₀ x.val y.val
        exact D.symmetric.eq _ _
      re_inner_nonneg := fun x ↦ by
        change 0 ≤ B₀ x.val x.val
        by_cases h : x.val = 0
        · simp [h]
        · exact (D.positive _ h).le
      add_left := fun x y z ↦ by
        change B₀ (x.val + y.val) z.val = _
        rw [map_add, LinearMap.add_apply]
      smul_left := fun x y t ↦ by
        change B₀ (t • x.val) y.val = t * B₀ x.val y.val
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun x hx ↦ by
        apply Subtype.ext
        by_contra h
        exact (D.positive x.val h).ne' hx }
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Ψ := {α : Φ // roots α}
  let f (α : Ψ) : E →ₗ[ℝ] ℝ :=
    (D.weightForm.flip (C.root α.val)).comp E.subtype
  let K : Set E := {x | ∀ α : Ψ, 0 ≤ f α x}
  have hclosed : IsClosed K := by
    have hK : K = ⋂ α : Ψ, {x : E | 0 ≤ f α x} := by
      ext x
      simp only [K, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hK]
    exact isClosed_iInter fun α ↦ isClosed_le continuous_const (f α).continuous_of_finiteDimensional
  have hconvex : Convex ℝ K := by
    intro x hx y hy a c ha hc _
    intro α
    exact (by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx α)) (mul_nonneg hc (hy α)))
  have hne : K.Nonempty := ⟨0, fun α ↦ by simp⟩
  let u : E := ⟨ν, hν⟩
  obtain ⟨p, hp, he⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconvex u
  refine ⟨p.val, ⟨p.property, fun α hα ↦ hp ⟨α, hα⟩⟩, fun z hz ↦ ?_⟩
  let w : E := ⟨z, hz.1⟩
  have hw : w ∈ K := fun α ↦ hz.2 α.val α.property
  have hnorm : ‖u - p‖ ≤ ‖u - w‖ := by
    rw [he]
    exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : K)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (u - p),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (u - w)] at hsq
  exact hsq

/-- Every real compact weight has a nearest point in the indicated
closed positive chamber for the given invariant form. -/
theorem exists_isProjectionFor (b : (R).Base) (ν : C.Weight) (hν : C.IsRealWeight ν) :
    ∃ «λ», C.IsProjectionFor b ν «λ» :=
  C.exists_min_weightForm_on_root_cone b.IsPos ν hν

/-- The full half-sum associated to a root base, expressed using signs on
the full root system. -/
abbrev fullHalfSumFor (b : (R).Base) : W := by
  classical
  exact signedFullRootWeight (Q := Q) (fun α ↦ if b.IsPos α then 1 else -1)

/-- Extending a real compact weight by the compact projection gives a
weight in the real full root span, fixed by the Cartan involution. -/
theorem compactWeight_extension_real_and_fixed (x : C.Weight) (hx : C.IsRealWeight x) :
    x.comp C.projectCompact ∈ (R).rootSpan ℝ ∧
      σ • (x.comp C.projectCompact) = x.comp C.projectCompact := by
  have he (z : W) (hz : z ∈ (R).rootSpan ℝ) :
      (z.comp i).comp C.projectCompact ∈ (R).rootSpan ℝ := by
    rw [C.compact_project_weight_eq_mean,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    exact ((R).rootSpan ℝ).smul_mem (1 / 2 : ℝ)
      (((R).rootSpan ℝ).add_mem hz (C.theta_weight_in_rootSpan z hz))
  let f : C.Weight →ₗ[ℝ] W :=
    (LinearMap.lcomp ℂ ℂ C.projectCompact).restrictScalars ℝ
  have hmap : Submodule.span ℝ (Set.range C.root) ≤ ((R).rootSpan ℝ).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨α, rfl⟩
    exact he ((R).root α) (Submodule.subset_span ⟨α, rfl⟩)
  refine ⟨hmap (C.realWeight_mem_span_restricted_roots x hx), ?_⟩
  let y := x.comp C.projectCompact
  have hy : y.comp i = x := by
    ext H
    exact congrArg x (C.projectCompact_include H)
  change σ • (x.comp C.projectCompact) = x.comp C.projectCompact
  rw [← hy, C.compact_project_weight_eq_mean, smul_comm σ (1 / 2 : ℂ)]
  change (1 / 2 : ℂ) • (σ • y + σ • (σ • y)) = (1 / 2 : ℂ) • (y + σ • y)
  rw [C.theta_smul_theta_smul, add_comm]

/-- Every real compact weight belongs to the closed chamber of a full
positive system preserved by the Cartan involution. -/
theorem exists_isDominantFor_thetaStable_base (x : C.Weight) (hx : C.IsRealWeight x) :
    ∃ b : (R).Base, (∀ α : Φ, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α) ∧
      C.IsDominantFor b x := by
  let H₀ := (Module.evalEquiv ℂ Q.C.h).symm (C.form.form (x.comp C.projectCompact))
  let H := C.projectCompact H₀
  let Y := i H
  have hpair (α : Φ) : (α.1 Y).re = B₀ x (C.root α) := by
    rw [C.form_agrees x (C.root α) hx (C.isRealWeight_root α)]
    exact congrArg Complex.re (Module.apply_evalEquiv_symm_apply ℂ Q.C.h
      ((C.root α).comp C.projectCompact) _)
  obtain ⟨e, _, hreg, hsign⟩ := PositiveCartan.exists_refining_positiveElement
    Q.C.h Y Q.C.positiveElement (fun α _ ↦ Q.C.regular α)
  let A : PositiveCartan (ℂ ⊗[ℝ] g₀) :=
    { h := Q.C.h, positiveElement := Y + (e : ℂ) • Q.C.positiveElement, regular := hreg }
  have hpos (α : Φ) : A.rootBase.IsPos α ↔
      0 < (α.1 Y).re ∨ (α.1 Y).re = 0 ∧ Q.C.rootBase.IsPos α := by
    rw [A.rootBase_isPos_iff α, hsign α, Q.C.rootBase_isPos_iff α]
  refine ⟨A.rootBase, fun α ↦ ?_, hx, fun α hα ↦ ?_⟩
  · have hY : ((C.thetaRootPerm α).1 Y).re = (α.1 Y).re := by
      change ((R).root (C.thetaRootPerm α) Y).re = _
      rw [C.thetaRootPerm_weight, LinearMap.comp_apply, C.thetaCartan_include]
      rfl
    rw [hpos, hpos, hY, C.thetaRootPerm_isPos_iff]
  · rw [← hpair]
    exact ((hpos α).mp hα).elim le_of_lt (fun h ↦ h.1.ge)

private theorem exists_chamber_test_element (b : (R).Base) :
    ∃ H : Q.C.h, ∀ α : Φ, b.IsPos α → 0 < ((R).root α H).re := by
  let f : W →ₗ[ℂ] ℂ := b.toWeightBasis.constr ℂ (fun _ ↦ 1)
  let H := (Module.evalEquiv ℂ Q.C.h).symm f
  have h (x : W) : x H = f x := Module.apply_evalEquiv_symm_apply ℂ Q.C.h x f
  refine ⟨H, fun α hα ↦ ?_⟩
  have hsimple (j : Φ) (hj : j ∈ b.support) : 0 < ((R).root j H).re := by
    rw [h, ← b.toWeightBasis_apply ⟨j, hj⟩, Module.Basis.constr_basis]
    exact zero_lt_one
  apply hα.induction_on_add hsimple
  intro j k l hl hj hk
  rw [hl, LinearMap.add_apply, Complex.add_re]
  exact add_pos hj (hsimple k hk)

set_option maxHeartbeats 850000 in
/-- The test weight has a Weyl translate dominant on the specified
positive roots, with no decrease in pairing with a weight dominant on
those roots. -/
theorem exists_weyl_dominant_on_positive_roots_in_subgroup
    (b : (R).Base) (s : Set Φ) (hs : ∀ α ∈ s, b.IsPos α)
    (W₀ : Subgroup (R).weylGroup)
    (hW₀ : ∀ α ∈ s, RootPairing.weylGroup.ofIdx (R) α ∈ W₀)
    (p : C.Weight) (hp : ∀ α ∈ s, 0 ≤ B₀ p (C.root α))
    (x : W) (hx : x ∈ (R).rootSpan ℝ) :
    ∃ g : (R).weylGroup, g ∈ W₀ ∧ B₀ p (x.comp i) ≤ B₀ p ((g • x).comp i) ∧
      ∀ α ∈ s, 0 ≤ ((g • x) ((R).coroot α)).re := by
  classical
  letI : Finite (R).weylGroup := RootPairing.finite_weylGroup (R)
  letI : Fintype (R).weylGroup := Fintype.ofFinite _
  obtain ⟨H, hH⟩ := exists_chamber_test_element (Q := Q) b
  let cost (g : (R).weylGroup) := B₀ p ((g • x).comp i)
  let A := Finset.univ.filter (fun g ↦ g ∈ W₀ ∧ B₀ p (x.comp i) ≤ cost g)
  let z (g : (R).weylGroup) := ((g • x) H).re
  have h1 : (1 : (R).weylGroup) ∈ A := by simp [A, cost, W₀.one_mem]
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image A z ⟨1, h1⟩
  have hg' := (Finset.mem_filter.mp hg).2
  refine ⟨g, hg'.1, hg'.2, fun α hα ↦ ?_⟩
  by_contra! hneg
  let c := ((g • x) ((R).coroot α)).re
  let r := RootPairing.weylGroup.ofIdx (R) α
  have hc : ((g • x) ((R).coroot α)).im = 0 :=
    rootSpan_coroot_real (Q := Q) (weyl_weight_in_rootSpan (Q := Q) g x hx) α
  have he : (g • x) ((R).coroot α) = (c : ℂ) := Complex.ext rfl (hc.trans (Complex.ofReal_im c).symm)
  have hstep : (r * g) • x = g • x - (c : ℂ) • (R).root α := by
    calc
      (r * g) • x = r • (g • x) := mul_smul r g x
      _ = RootPairing.Equiv.reflection (R) α • (g • x) :=
        RootPairing.weylGroup.ofIdx_smul (R) α (g • x)
      _ = (R).reflection α (g • x) := RootPairing.Equiv.reflection_smul (R) α (g • x)
      _ = g • x - (c : ℂ) • (R).root α :=
        ((R).reflection_apply («i» := α) (g • x)).trans
          (congrArg (fun t : ℂ ↦ g • x - t • (R).root α) he)
  have hcost : cost (r * g) = cost g - c * B₀ p (C.root α) := by
    change B₀ p (((r * g) • x).comp i) = _
    rw [hstep]
    change B₀ p ((g • x).comp i - c • C.root α) = _
    simp only [cost, map_sub, map_smul, smul_eq_mul]
  have hn : r * g ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, W₀.mul_mem (hW₀ α hα) hg'.1, ?_⟩
    rw [hcost]
    have hm := mul_nonpos_of_nonpos_of_nonneg hneg.le (hp α hα)
    linarith
  have hz : z (r * g) = z g - c * ((R).root α H).re := by
    change (((r * g) • x) H).re = _
    rw [hstep, LinearMap.sub_apply, Complex.sub_re, LinearMap.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hzlt : z g < z (r * g) := by
    rw [hz]
    have hm := mul_neg_of_neg_of_pos hneg (hH α (hs α hα))
    linarith
  exact hzlt.not_ge (hmax _ hn)

/-- Reflect to a direction dominant on the indicated roots without
decreasing its pairing with the given reference weight. -/
theorem exists_weyl_dominant_on_positive_roots
    (b : (R).Base) (s : Set Φ) (hs : ∀ α ∈ s, b.IsPos α)
    (p : C.Weight) (hp : ∀ α ∈ s, 0 ≤ B₀ p (C.root α))
    (x : W) (hx : x ∈ (R).rootSpan ℝ) :
    ∃ g : (R).weylGroup, B₀ p (x.comp i) ≤ B₀ p ((g • x).comp i) ∧
      ∀ α ∈ s, 0 ≤ ((g • x) ((R).coroot α)).re := by
  obtain ⟨g, _, hg, hp⟩ := C.exists_weyl_dominant_on_positive_roots_in_subgroup
    b s hs ⊤ (fun _ _ ↦ Subgroup.mem_top _) p hp x hx
  exact ⟨g, hg, hp⟩

set_option maxHeartbeats 700000 in
/-- A direction pointing into every active chamber inequality has
nonpositive pairing with the difference from the chamber projection. -/
theorem weightForm_residual_nonpos_for_base
    (rootBase : (R).Base)
    (ν lambdaA v : C.Weight) (hproj : C.IsProjectionFor rootBase ν lambdaA)
    (hv : C.IsRealWeight v)
    (hactive : ∀ α, rootBase.IsPos α → D.weightForm lambdaA (C.root α) = 0 →
      0 ≤ D.weightForm v (C.root α)) :
    D.weightForm (ν - lambdaA) v ≤ 0 := by
  by_contra! hpos
  let b := D.weightForm
  let atTime (t : ℝ) : C.Weight := lambdaA + t • v
  have hpair (α : Q.C.h.root) (t : ℝ) :
      b (atTime t) (C.root α) = b lambdaA (C.root α) + t * b v (C.root α) := by
    simp only [atTime, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hwalls : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ α : {α : Q.C.h.root // rootBase.IsPos α ∧ 0 < b lambdaA (C.root α)},
        0 < b (atTime t) (C.root α.val) := by
    apply eventually_all.mpr
    intro α
    have hc : Continuous (fun t : ℝ ↦ b lambdaA (C.root α.val) + t * b v (C.root α.val)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hα : 0 < b lambdaA (C.root α.val) + 0 * b v (C.root α.val) := by
      simpa only [zero_mul, add_zero] using α.property.2
    have h := Filter.Tendsto.eventually hc.continuousAt (Ioi_mem_nhds hα)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun t ht ↦ (hpair α.val t).symm ▸ ht)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * b v v < 2 * b (ν - lambdaA) v := by
    have hc : Continuous (fun t : ℝ ↦ t * b v v) := continuous_id.mul continuous_const
    have hz : (0 : ℝ) * b v v < 2 * b (ν - lambdaA) v := by
      rw [zero_mul]
      exact mul_pos (by norm_num) hpos
    exact (Filter.Tendsto.eventually hc.continuousAt (Iio_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hsmall', hwall⟩ := (hpositive.and (hsmall.and hwalls)).exists
  have hdom : C.IsDominantFor rootBase (atTime t) := by
    refine ⟨?_, ?_⟩
    · intro H Y hY
      change (lambdaA H + (t : ℂ) * v H).im = 0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hproj.1.1 H Y hY, hv H Y hY, mul_zero, zero_mul, add_zero]
    · intro α hα
      by_cases hz : b lambdaA (C.root α) = 0
      · rw [hpair, hz, zero_add]
        exact mul_nonneg ht.le (hactive α hα hz)
      · have hαpos := lt_of_le_of_ne (hproj.1.2 α hα) (Ne.symm hz)
        exact (hwall ⟨α, hα, hαpos⟩).le
  have hdist := hproj.2 (atTime t) hdom
  let u := ν - lambdaA
  have he : ν - atTime t = u - t • v := by simp only [atTime, u, sub_add_eq_sub_sub]
  rw [he] at hdist
  change b u u ≤ b (u - t • v) (u - t • v) at hdist
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hdist
  have hsym : b v u = b u v := D.symmetric.eq v u
  rw [hsym] at hdist
  have hh : 0 < t * (2 * b u v - t * b v v) := mul_pos ht (sub_pos.mpr hsmall')
  nlinarith only [hdist, hh]




/-- A signed full-root sum is fixed by the Cartan involution when its
coefficients are invariant under the associated root permutation. -/
theorem signedFullRootWeight_fixed (ε : Φ → ℝ)
    (hε : ∀ α, ε (C.thetaRootPerm α) = ε α) :
    σ • signedFullRootWeight (Q := Q) ε = signedFullRootWeight (Q := Q) ε := by
  classical
  change σ • ((1 / 4 : ℂ) • ∑ α : Φ, (ε α : ℂ) • (R).root α) = _
  rw [smul_comm σ (1 / 4 : ℂ)]
  change (1 / 4 : ℂ) • ((σ).weightEquiv (R) (R))
    (∑ α : Φ, (ε α : ℂ) • (R).root α) =
    (1 / 4 : ℂ) • ∑ α : Φ, (ε α : ℂ) • (R).root α
  rw [map_sum]
  congr 1
  rw [← Fintype.sum_equiv C.thetaRootPerm
    (fun α ↦ (ε (C.thetaRootPerm α) : ℂ) • (R).root (C.thetaRootPerm α))
    (fun α ↦ (ε α : ℂ) • (R).root α) (fun _ ↦ rfl)]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_smul, hε]
  exact congrArg (fun β : W ↦ (ε α : ℂ) • β) (C.thetaRootPerm_weight α).symm

/-- The full positive half-sum is fixed by the Cartan involution for a
Cartan-stable positive system. -/
theorem fullHalfSumFor_fixed (b : (R).Base)
    (hb : ∀ α : Φ, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α) :
    σ • fullHalfSumFor (Q := Q) b = fullHalfSumFor (Q := Q) b := by
  classical
  unfold fullHalfSumFor
  exact C.signedFullRootWeight_fixed (fun α ↦ if b.IsPos α then 1 else -1)
    (fun α ↦ by simp only [hb α])

/-- Pairing with a dominant reference weight bounds the half-sum
correction in the projection from any Cartan-stable positive chamber.
The reference positive system is the one fixed by the Cartan datum. -/
theorem weightForm_shiftedProjection_ge
    (b : (R).Base) (hb : ∀ α : Φ, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    (a x «λ» : C.Weight) (ha : C.Dominant (fun _ ↦ True) a)
    (hx : C.IsDominantFor b x)
    («hλ» : C.IsProjectionFor b (x - (fullHalfSumFor (Q := Q) b).comp i) «λ») :
    B₀ a (x - C.rho (fun _ ↦ True)) ≤ B₀ a «λ» := by
  classical
  let a₀ := a.comp C.projectCompact
  let ρ' := fullHalfSumFor (Q := Q) b
  let p := x - «λ»
  let S := {α : Φ | b.IsPos α ∧ B₀ «λ» (C.root α) = 0}
  have hp (α : Φ) (hα : α ∈ S) : 0 ≤ B₀ p (C.root α) := by
    change 0 ≤ B₀ (x - «λ») (C.root α)
    rw [map_sub, LinearMap.sub_apply, hα.2, sub_zero]
    exact hx.2 α hα.1
  obtain ⟨ha₀, haθ⟩ := C.compactWeight_extension_real_and_fixed a ha.1
  have hres : a₀.comp i = a := by
    ext H
    exact congrArg a (C.projectCompact_include H)
  obtain ⟨g, hg, hpos⟩ := C.exists_weyl_dominant_on_positive_roots b S
    (fun α hα ↦ hα.1) p hp a₀ ha₀
  let y := g • a₀
  have hy := weyl_weight_in_rootSpan (Q := Q) g a₀ ha₀
  have hreal := C.rootSpan_restrict_real hy
  have hcoroot (α : Φ) (hα : α ∈ S) : 0 ≤ (((y.comp i).comp C.projectCompact)
      ((R).coroot α)).re := by
    have hθα : C.thetaRootPerm α ∈ S :=
      ⟨(hb α).mpr hα.1, by rw [C.root_thetaRootPerm]; exact hα.2⟩
    rw [C.compact_project_weight_eq_mean, LinearMap.smul_apply, LinearMap.add_apply]
    change 0 ≤ ((1 / 2 : ℂ) *
      (y ((R).coroot α) + y (C.thetaCartan ((R).coroot α)))).re
    rw [C.thetaCartan_coroot,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg (hpos α hα) (hpos _ hθα))
  have hr := C.weightForm_residual_nonpos_for_base b (x - ρ'.comp i) «λ» (y.comp i) «hλ» hreal
    (fun α hb hzero ↦ by
      rw [C.weightForm_root_eq_coroot _ hreal α (C.realWeight_extension_coroot_real _ hreal α)]
      exact mul_nonneg (C.restrictedRootCorootScale_pos α).le (hcoroot α ⟨hb, hzero⟩))
  have hr' : B₀ p (y.comp i) ≤ B₀ (ρ'.comp i) (y.comp i) := by
    change B₀ (x - «λ») (y.comp i) ≤ _
    simp only [map_sub, LinearMap.sub_apply] at hr ⊢
    linarith
  have hρspan : ρ' ∈ (R).rootSpan ℝ := signedFullRootWeight_mem_rootSpan (Q := Q) _
  have hρfix : σ • ρ' = ρ' := C.fullHalfSumFor_fixed b hb
  have hRef (α : Φ) (hα : Q.C.rootBase.IsPos α) :
      0 ≤ (C.thetaAveragedCartanForm ((R).root α) a₀).re := by
    rw [C.thetaAveragedCartanForm_re_eq_compact (Submodule.subset_span ⟨α, rfl⟩) ha₀ haθ,
      hres, D.symmetric.eq]
    exact ha.2 α trivial hα
  let ε (α : Φ) : ℝ := if b.IsPos ((R).weylGroupToPerm g α) then 1 else -1
  have hε (α : Φ) : |ε α| ≤ 1 := by
    unfold ε
    split <;> norm_num
  have hρbound : B₀ (ρ'.comp i) (y.comp i) ≤ B₀ a (C.rho (fun _ ↦ True)) := by
    rw [D.symmetric.eq (ρ'.comp i) (y.comp i), D.symmetric.eq a (C.rho (fun _ ↦ True))]
    rw [← C.thetaAveragedCartanForm_re_eq_compact hy hρspan hρfix,
      C.thetaAveragedCartanForm_symm, ← C.thetaAveragedCartanForm_weyl g⁻¹,
      show g⁻¹ • y = a₀ by simp [y]]
    have ht : g⁻¹ • ρ' = signedFullRootWeight (Q := Q) ε := by
      dsimp only [ρ', fullHalfSumFor, ε]
      rw [signedFullRootWeight_weyl]
      congr 1
    rw [ht]
    have he := C.thetaAveragedCartanForm_signed_le ε hε a₀ hRef
    rw [signedFullRootWeight_positive_eq_rho (Q := Q)] at he
    have hρ₀ : Q.C.rho ∈ (R).rootSpan ℝ := by
      rw [← signedFullRootWeight_positive_eq_rho (Q := Q)]
      exact signedFullRootWeight_mem_rootSpan (Q := Q) _
    rw [C.thetaAveragedCartanForm_re_eq_compact hρ₀ ha₀ haθ,
      C.rho_comp_includeCompact, hres] at he
    exact he
  rw [hres] at hg
  have h := hg.trans (hr'.trans hρbound)
  rw [D.symmetric.eq p a] at h
  simp only [p, map_sub, LinearMap.sub_apply] at h ⊢
  linarith


set_option maxHeartbeats 1050000 in
/-- An upper bound on the projected weight at the parabolic grading
gives the same upper bound on the actual compact highest weight.
The second projection may be taken in a different positive system. -/
theorem real_grading_le_of_projectedParameter_le
    (μ η «λ» «λ'» : C.Weight) (hμ : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (b : (R).Base) (hb : ∀ α : Q.C.h.root, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    (hη : C.IsDominantFor b (η + 2 • D.rho))
    («hλ'» : C.IsProjectionFor b
      (η + 2 • D.rho - (fullHalfSumFor (Q := Q) b).comp C.includeCompact) «λ'»)
    (hbound : («λ'» C.compactGrading).re ≤ («λ» C.compactGrading).re) :
    (η C.compactGrading).re ≤ (μ C.compactGrading).re := by
  let L : C.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ C.compactGrading).restrictScalars ℝ)
  have hroot (α : Q.C.h.root) : L (C.root α) = (α.1 Q.grading).re := by
    change ((Q.C.rootSystem.root α) (C.includeCompact C.compactGrading)).re = _
    simp only [C.grading_eq, LieAlgebra.IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply]
  obtain ⟨a, ha, hrepr⟩ := C.exists_realWeight_representing L
  have ha' : C.Dominant (fun _ ↦ True) a := by
    refine ⟨ha, fun α _ hp ↦ ?_⟩
    rw [D.symmetric.eq a _, hrepr _ (C.isRealWeight_root α), hroot α]
    exact Q.adapted α hp
  let ρ := C.rho (fun _ ↦ True)
  have hreal (ν : C.Weight) (hν : C.IsRealWeight (ν + 2 • D.rho)) :
      C.IsRealWeight (ν + 2 • D.rho - ρ) :=
    C.realWeightSpace.sub_mem hν C.isRealWeight_chamberRho
  have hbase := C.functional_eq_of_chamberProjection _ _ (hreal μ hμ.1.1)
    hμ.2 hq L (fun α hα ↦ (hroot α).trans hα)
  have htest := C.weightForm_shiftedProjection_ge b hb a (η + 2 • D.rho) «λ'» ha' hη «hλ'»
  change B₀ a (η + 2 • D.rho - ρ) ≤ B₀ a «λ'» at htest
  rw [D.symmetric.eq a (η + 2 • D.rho - ρ), D.symmetric.eq a «λ'»,
    hrepr _ (hreal η hη.1), hrepr _ «hλ'».1.1] at htest
  have h := htest.trans (hbound.trans_eq hbase.symm)
  simp only [map_add, map_sub] at h
  change L η ≤ L μ
  linarith

/-- The full positive half-sum of the roots orthogonal to the given compact
weight. -/
def activeFullHalfSumFor (b : (R).Base) («λ» : C.Weight) : W := by
  classical
  exact signedFullRootWeight (Q := Q)
    (fun α ↦ if B₀ «λ» (C.root α) = 0 then if b.IsPos α then 1 else -1 else 0)

private theorem signedFullRootWeight_add (ε ε' : Φ → ℝ) :
    signedFullRootWeight (Q := Q) (fun α ↦ ε α + ε' α) =
      signedFullRootWeight (Q := Q) ε + signedFullRootWeight (Q := Q) ε' := by
  simp only [signedFullRootWeight, Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
    smul_add]

set_option maxHeartbeats 1050000 in
/-- The residual of the full chamber projection, evaluated on a real compact
weight, is bounded by the absolute half-sum on the roots orthogonal to the
projection minus their positive half-sum. -/
theorem weightForm_chamberResidual_le_activeHalfSum
    (b : (R).Base) (hb : ∀ α : Φ, b.IsPos (C.thetaRootPerm α) ↔ b.IsPos α)
    (x «λ» a : C.Weight) (hx : C.IsDominantFor b x) (ha : C.IsRealWeight a)
    («hλ» : C.IsProjectionFor b (x - (fullHalfSumFor (Q := Q) b).comp i) «λ») :
    B₀ (x - (fullHalfSumFor (Q := Q) b).comp i - «λ») a ≤
      (1 / 4 : ℝ) * (∑ α : Φ,
        if B₀ «λ» (C.root α) = 0 then |B₀ (C.root α) a| else 0) -
      B₀ ((C.activeFullHalfSumFor b «λ»).comp i) a := by
  classical
  let degree (α : Φ) := B₀ «λ» (C.root α)
  let S := {α : Φ | b.IsPos α ∧ degree α = 0}
  let «λ₀» := «λ».comp C.projectCompact
  let a₀ := a.comp C.projectCompact
  let W₀ := MulAction.stabilizer (R).weylGroup «λ₀»
  let ρ := fullHalfSumFor (Q := Q) b
  let ρA := C.activeFullHalfSumFor b «λ»
  let εoff (α : Φ) : ℝ := if degree α = 0 then 0 else if b.IsPos α then 1 else -1
  let ρoff := signedFullRootWeight (Q := Q) εoff
  obtain ⟨«hλ₀», «hλθ»⟩ := C.compactWeight_extension_real_and_fixed «λ» «hλ».1.1
  obtain ⟨ha₀, haθ⟩ := C.compactWeight_extension_real_and_fixed a ha
  have hres : a₀.comp i = a := by
    ext H
    exact congrArg a (C.projectCompact_include H)
  have «hλres» : «λ₀».comp i = «λ» := by
    ext H
    exact congrArg «λ» (C.projectCompact_include H)
  have hreflection (α : Φ) (hα : α ∈ S) :
      RootPairing.weylGroup.ofIdx (R) α ∈ W₀ := by
    have he := C.weightForm_root_eq_coroot «λ» «hλ».1.1 α
      (C.realWeight_extension_coroot_real _ «hλ».1.1 α)
    have hre : («λ₀» ((R).coroot α)).re = 0 := by
      have hzero : B₀ «λ» (C.root α) = 0 := hα.2
      rw [hzero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (C.restrictedRootCorootScale_pos α).ne'
    have him := C.realWeight_extension_coroot_real _ «hλ».1.1 α
    have hz : «λ₀» ((R).coroot α) = 0 := Complex.ext hre him
    change RootPairing.weylGroup.ofIdx (R) α • «λ₀» = «λ₀»
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply]
    change «λ₀» - «λ₀» ((R).coroot α) • (R).root α = «λ₀»
    rw [hz, zero_smul, sub_zero]
  have hdegree (g : (R).weylGroup) (hg : g ∈ W₀) (α : Φ) :
      degree ((R).weylGroupToPerm g α) = degree α := by
    have hval (β : Φ) :
        (C.thetaAveragedCartanForm ((R).root β) «λ₀»).re = degree β := by
      have hh : (C.thetaAveragedCartanForm ((R).root β) «λ₀»).re =
          B₀ (C.root β) («λ₀».comp i) :=
        C.thetaAveragedCartanForm_re_eq_compact (Submodule.subset_span ⟨β, rfl⟩) «hλ₀» «hλθ»
      rw [«hλres»] at hh
      exact hh.trans (D.symmetric.eq (C.root β) «λ»)
    have hfix : g • «λ₀» = «λ₀» := MulAction.mem_stabilizer_iff.mp hg
    have he := C.thetaAveragedCartanForm_weyl g ((R).root α) «λ₀»
    rw [(R).weylGroup_apply_root g α, hfix] at he
    simpa only [hval] using congrArg Complex.re he
  have hρ : ρ = ρA + ρoff := by
    dsimp only [ρ, ρA, ρoff, fullHalfSumFor, activeFullHalfSumFor]
    rw [← signedFullRootWeight_add (Q := Q)]
    congr 1
    funext α
    by_cases hα : B₀ «λ» (C.root α) = 0 <;> simp [degree, εoff, hα]
  have hpos_iff (α : Φ) (hα : degree α ≠ 0) : b.IsPos α ↔ 0 < degree α := by
    refine ⟨fun h ↦ lt_of_le_of_ne («hλ».1.2 α h) hα.symm, fun h ↦ ?_⟩
    by_contra hneg
    let _ := (R).indexNeg
    have hn := «hλ».1.2 (-α) ((RootPairing.Base.IsPos.neg_iff_not b α).mpr hneg)
    have hnroot : C.root (-α) = -C.root α := by
      change ((R).root (-α)).comp i = -((R).root α).comp i
      rw [show (R).root (-α) = -(R).root α from (R).root_eq_neg_iff.mpr rfl]
      rfl
    rw [hnroot, map_neg, neg_nonneg] at hn
    exact h.not_ge hn
  obtain ⟨g, hg₀, hpair, hpos⟩ := C.exists_weyl_dominant_on_positive_roots_in_subgroup
    b S (fun α hα ↦ hα.1) W₀ hreflection (x - «λ»)
    (fun α hα ↦ by
      have hzero : B₀ «λ» (C.root α) = 0 := hα.2
      rw [map_sub, LinearMap.sub_apply, hzero, sub_zero]
      exact hx.2 α hα.1) a₀ ha₀
  let y := g • a₀
  have hy := weyl_weight_in_rootSpan (Q := Q) g a₀ ha₀
  have hreal := C.rootSpan_restrict_real hy
  have hcoroot (α : Φ) (hα : α ∈ S) :
      0 ≤ (((y.comp i).comp C.projectCompact) ((R).coroot α)).re := by
    have hθα : C.thetaRootPerm α ∈ S :=
      ⟨(hb α).mpr hα.1, by simpa only [degree, C.root_thetaRootPerm] using hα.2⟩
    rw [C.compact_project_weight_eq_mean, LinearMap.smul_apply, LinearMap.add_apply]
    change 0 ≤ ((1 / 2 : ℂ) *
      (y ((R).coroot α) + y (C.thetaCartan ((R).coroot α)))).re
    rw [C.thetaCartan_coroot,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg (hpos α hα) (hpos _ hθα))
  have hproj := C.weightForm_residual_nonpos_for_base b (x - ρ.comp i) «λ»
    (y.comp i) «hλ» hreal (fun α hα hzero ↦ by
      rw [C.weightForm_root_eq_coroot _ hreal α (C.realWeight_extension_coroot_real _ hreal α)]
      exact mul_nonneg (C.restrictedRootCorootScale_pos α).le (hcoroot α ⟨hα, hzero⟩))
  have htransport (ρ' : W) (hspan : ρ' ∈ (R).rootSpan ℝ) (hθ : σ • ρ' = ρ') :
      B₀ (ρ'.comp i) (y.comp i) = (C.thetaAveragedCartanForm (g⁻¹ • ρ') a₀).re := by
    rw [D.symmetric.eq (ρ'.comp i) (y.comp i),
      ← C.thetaAveragedCartanForm_re_eq_compact hy hspan hθ,
      C.thetaAveragedCartanForm_symm, ← C.thetaAveragedCartanForm_weyl g⁻¹,
      show g⁻¹ • y = a₀ by simp [y]]
  have hθoff : σ • ρoff = ρoff :=
    C.signedFullRootWeight_fixed εoff (fun α ↦ by
      simp only [εoff, degree, C.root_thetaRootPerm, hb α])
  have hθA : σ • ρA = ρA := by
    unfold ρA activeFullHalfSumFor
    exact C.signedFullRootWeight_fixed _ (fun α ↦ by simp only [C.root_thetaRootPerm, hb α])
  have hinvcoeff (α : Φ) :
      εoff ((R).weylGroupToPerm g α) = εoff α := by
    have he := hdegree g hg₀ α
    by_cases hα : degree α = 0
    · have hβ : degree ((R).weylGroupToPerm g α) = 0 := he.trans hα
      simp only [εoff, if_pos hβ, if_pos hα]
    · have hβ : degree ((R).weylGroupToPerm g α) ≠ 0 := by simpa only [he] using hα
      simp only [εoff, if_neg hα, if_neg hβ,
        hpos_iff _ hβ, hpos_iff _ hα, he]
  have hoff : B₀ (ρoff.comp i) (y.comp i) = B₀ (ρoff.comp i) a := by
    rw [htransport ρoff (signedFullRootWeight_mem_rootSpan (Q := Q) _) hθoff]
    have hgρ : g⁻¹ • ρoff = ρoff := by
      unfold ρoff
      rw [signedFullRootWeight_weyl]
      congr 1
      funext α
      have he : ((R).weylGroupToPerm g⁻¹).symm = (R).weylGroupToPerm g := by
        rw [map_inv]
        rfl
      rw [he, hinvcoeff]
    rw [hgρ, C.thetaAveragedCartanForm_re_eq_compact
      (signedFullRootWeight_mem_rootSpan (Q := Q) _) ha₀ haθ, hres]
  let ε (α : Φ) : ℝ :=
    if degree α = 0 then if b.IsPos ((R).weylGroupToPerm g α) then 1 else -1 else 0
  have hbound : B₀ (ρA.comp i) (y.comp i) ≤
      (1 / 4 : ℝ) * (∑ α : Φ, if degree α = 0 then |B₀ (C.root α) a| else 0) := by
    rw [htransport ρA (signedFullRootWeight_mem_rootSpan (Q := Q) _) hθA]
    have hgρ : g⁻¹ • ρA = signedFullRootWeight (Q := Q) ε := by
      unfold ρA activeFullHalfSumFor
      rw [signedFullRootWeight_weyl]
      congr 1
      funext α
      change (if degree (((R).weylGroupToPerm g⁻¹).symm α) = 0 then
        if b.IsPos (((R).weylGroupToPerm g⁻¹).symm α) then 1 else -1 else 0) = ε α
      have he : ((R).weylGroupToPerm g⁻¹).symm = (R).weylGroupToPerm g := by
        rw [map_inv]
        rfl
      rw [he, hdegree g hg₀ α]
    rw [hgρ, C.thetaAveragedCartanForm_signed]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro α _
    rw [C.thetaAveragedCartanForm_re_eq_compact (Submodule.subset_span ⟨α, rfl⟩)
      ha₀ haθ, hres]
    by_cases hα : degree α = 0
    · simp only [ε, hα, if_true]
      split
      · rw [one_mul]
        change B₀ (C.root α) a ≤ |B₀ (C.root α) a|
        exact le_abs_self _
      · rw [neg_one_mul]
        change -B₀ (C.root α) a ≤ |B₀ (C.root α) a|
        exact neg_le_abs _
    · simp [ε, hα]
  change B₀ (x - «λ») (a₀.comp i) ≤ B₀ (x - «λ») (y.comp i) at hpair
  rw [hres] at hpair
  change B₀ (x - ρ.comp i - «λ») a ≤ _
  rw [hρ] at hproj ⊢
  change B₀ (x - ((ρA + ρoff).comp i) - «λ») (y.comp i) ≤ 0 at hproj
  simp only [LinearMap.add_comp, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at hproj hpair ⊢
  linarith only [hproj, hpair, hoff, hbound]



/-- The active-root support estimate for the positive system and normalized
chamber projection in the statement of Theorem 2.3. -/
theorem weightForm_lambdaResidual_le_activeHalfSum
    (μ «λ» a : C.Weight) («hλ» : C.IsLambdaA μ «λ») (ha : C.IsRealWeight a) :
    B₀ (μ + 2 • D.rho - C.rho (fun _ ↦ True) - «λ») a ≤
      (1 / 4 : ℝ) * (∑ α : Φ,
        if B₀ «λ» (C.root α) = 0 then |B₀ (C.root α) a| else 0) -
      B₀ ((C.activeFullHalfSumFor Q.C.rootBase «λ»).comp i) a := by
  classical
  have hρ : (fullHalfSumFor (Q := Q) Q.C.rootBase).comp i = C.rho (fun _ ↦ True) := by
    rw [show fullHalfSumFor (Q := Q) Q.C.rootBase = Q.C.rho from
      signedFullRootWeight_positive_eq_rho (Q := Q), C.rho_comp_includeCompact]
  have hx : C.IsDominantFor Q.C.rootBase (μ + 2 • D.rho) :=
    ⟨«hλ».1.1, fun α hα ↦ «hλ».1.2 α trivial hα⟩
  have hp : C.IsProjectionFor Q.C.rootBase
      (μ + 2 • D.rho - (fullHalfSumFor (Q := Q) Q.C.rootBase).comp i) «λ» := by
    rw [hρ]
    refine ⟨⟨«hλ».2.1.1, fun α hα ↦ «hλ».2.1.2 α trivial hα⟩, fun z hz ↦ ?_⟩
    exact «hλ».2.2 z ⟨hz.1, fun α _ hα ↦ hz.2 α hα⟩
  simpa only [hρ] using C.weightForm_chamberResidual_le_activeHalfSum
    Q.C.rootBase C.thetaRootPerm_isPos_iff (μ + 2 • D.rho) «λ» a hx ha hp

end ClassicalFPP.BottomLayerCartan
