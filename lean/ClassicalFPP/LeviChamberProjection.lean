import ClassicalFPP.ExternalBottomLayer
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Filter Langlands.RealCoveringGroups
open scoped TensorProduct Topology

namespace ClassicalFPP.BottomLayerCartan

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

set_option maxHeartbeats 650000 in
/-- Removing positive-root inequalities that are strict at the chamber
projection preserves its minimizing property. -/
theorem isProjection_of_omitting_strict_inequalities
    (roots : Q.C.h.root → Prop) (ν lambdaA : C.Weight)
    (hproj : C.IsProjection (fun _ ↦ True) ν lambdaA)
    (hstrict : ∀ α, Q.C.rootBase.IsPos α → ¬ roots α → 0 < D.weightForm lambdaA (C.root α)) :
    C.IsProjection roots ν lambdaA := by
  refine ⟨⟨hproj.1.1, fun α _ hα ↦ hproj.1.2 α trivial hα⟩, ?_⟩
  intro η hη
  by_contra! hlt
  let y (t : ℝ) : C.Weight := (1 - t) • lambdaA + t • η
  have hlin (α : Q.C.h.root) (t : ℝ) :
      D.weightForm (y t) (C.root α) =
        (1 - t) * D.weightForm lambdaA (C.root α) + t * D.weightForm η (C.root α) := by
    simp only [y, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ α : {α : Q.C.h.root // Q.C.rootBase.IsPos α ∧ ¬ roots α},
        0 < D.weightForm (y t) (C.root α) := by
    apply eventually_all.mpr
    intro α
    have hc : Continuous (fun t : ℝ ↦
        (1 - t) * D.weightForm lambdaA (C.root α.val) + t * D.weightForm η (C.root α.val)) := by
      fun_prop
    have hpos : 0 < (1 - (0 : ℝ)) * D.weightForm lambdaA (C.root α.val) +
        0 * D.weightForm η (C.root α.val) := by
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using hstrict α.val α.property.1 α.property.2
    have hp : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 <
        (1 - t) * D.weightForm lambdaA (C.root α.val) + t * D.weightForm η (C.root α.val) :=
      Filter.Tendsto.eventually hc.continuousAt (Ioi_mem_nhds hpos)
    exact (hp.filter_mono nhdsWithin_le_nhds).mono (fun t ht ↦ (hlin α.val t).symm ▸ ht)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨t, ht, hwalls⟩ := (hsmall.and hnear).exists
  have hfull : C.Dominant (fun _ ↦ True) (y t) := by
    refine ⟨?_, ?_⟩
    · intro H Z hZ
      change (((1 - t : ℝ) : ℂ) * lambdaA H + (t : ℂ) * η H).im = 0
      simp [Complex.add_im, Complex.mul_im, hproj.1.1 H Z hZ, hη.1 H Z hZ]
    · intro α _ hα
      by_cases hα' : roots α
      · rw [hlin]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hproj.1.2 α trivial hα))
          (mul_nonneg ht.1.le (hη.2 α hα' hα))
      · exact (hwalls ⟨α, hα, hα'⟩).le
  let b := D.weightForm
  let v := ν - lambdaA
  let w := ν - η
  have hvw : 0 ≤ b (v - w) (v - w) := by
    by_cases hz : v - w = 0
    · simp [hz, b]
    · exact (D.positive _ hz).le
  have hdiff : ν - y t = (1 - t) • v + t • w := by
    simp only [v, w, y, smul_sub, sub_add_eq_add_sub]
    module
  have hnorm : b (ν - y t) (ν - y t) =
      (1 - t) * b v v + t * b w w - t * (1 - t) * b (v - w) (v - w) := by
    rw [hdiff]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hmin := hproj.2 (y t) hfull
  change b v v ≤ b (ν - y t) (ν - y t) at hmin
  change b w w < b v v at hlt
  rw [hnorm] at hmin
  have hpos := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hg := mul_pos ht.1 (sub_pos.mpr hlt)
  have hz := mul_nonneg hpos.le hvw
  nlinarith

/-- The ambient projection onto the dominant chamber also minimizes
distance over the unshifted Levi chamber determined by the parabolic. -/
theorem isProjection_unshiftedLeviChamber (ν lambdaA : C.Weight)
    (hproj : C.IsProjection (fun _ ↦ True) ν lambdaA)
    (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    C.IsProjection (fun α ↦ (α.1 Q.grading).re = 0) ν lambdaA := by
  apply C.isProjection_of_omitting_strict_inequalities _ ν lambdaA hproj
  intro α hα hn
  have h : 0 ≤ D.weightForm lambdaA (C.root α) := hproj.1.2 α trivial hα
  refine lt_of_le_of_ne h ?_
  intro hz
  let β := Q.C.rootSystem.reflectionPerm α α
  have hb : Q.C.rootSystem.root β = -Q.C.rootSystem.root α :=
    (Q.C.rootSystem.root_eq_neg_iff).mpr rfl
  have he : C.root β = -C.root α := by
    apply LinearMap.ext
    intro T
    exact congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w (C.includeCompact T)) hb
  have hβ := hcontains β (by rw [he, map_neg, ← hz, neg_zero])
  have hnβ : β.1 Q.grading = -(α.1 Q.grading) :=
    congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w Q.grading) hb
  rw [hnβ, Complex.neg_re] at hβ
  exact hn (le_antisymm (neg_nonneg.mp hβ) (hcontains α h))

/-- Translation by a real weight orthogonal to the Levi roots preserves
the Levi chamber projection. -/
theorem isProjection_shiftedLeviChamber (ν lambdaA ω : C.Weight)
    (hproj : C.IsProjection (fun _ ↦ True) ν lambdaA)
    (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hω : C.IsRealWeight ω)
    (hortho : ∀ α, (α.1 Q.grading).re = 0 → D.weightForm ω (C.root α) = 0) :
    C.IsProjection (fun α ↦ (α.1 Q.grading).re = 0) (ν - ω) (lambdaA - ω) := by
  have h := C.isProjection_unshiftedLeviChamber ν lambdaA hproj hcontains
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro H Z hZ
    change (lambdaA H - ω H).im = 0
    rw [Complex.sub_im, h.1.1 H Z hZ, hω H Z hZ, sub_zero]
  · intro α hα hp
    rw [map_sub, LinearMap.sub_apply, hortho α hα, sub_zero]
    exact h.1.2 α hα hp
  · intro η hη
    have hd : C.Dominant (fun α ↦ (α.1 Q.grading).re = 0) (η + ω) := by
      refine ⟨?_, ?_⟩
      · intro H Z hZ
        change (η H + ω H).im = 0
        rw [Complex.add_im, hη.1 H Z hZ, hω H Z hZ, add_zero]
      · intro α hα hp
        rw [map_add, LinearMap.add_apply, hortho α hα, add_zero]
        exact hη.2 α hα hp
    rw [sub_sub_sub_cancel_right, sub_sub, add_comm ω η]
    exact h.2 (η + ω) hd

private theorem positive_parabolic_grading_iff {lambdaA : C.Weight}
    (hdom : C.Dominant (fun _ ↦ True) lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (α : Q.C.h.root) :
    0 < (α.1 Q.grading).re ↔ Q.C.rootBase.IsPos α ∧ (α.1 Q.grading).re ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, h.ne'⟩
    by_contra hn
    let β := Q.C.rootSystem.reflectionPerm α α
    have hb : Q.C.rootBase.IsPos β := (RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α).mpr hn
    have he : Q.C.rootSystem.root β = -Q.C.rootSystem.root α :=
      (Q.C.rootSystem.root_eq_neg_iff).mpr rfl
    have hbgrade : β.1 Q.grading = -(α.1 Q.grading) :=
      congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w Q.grading) he
    have hβ := hcontains β (hdom.2 β trivial hb)
    rw [hbgrade, Complex.neg_re] at hβ
    exact h.not_ge (neg_nonneg.mp hβ)
  · rintro ⟨hα, hne⟩
    exact lt_of_le_of_ne (hcontains α (hdom.2 α trivial hα)) hne.symm

/-- The ambient positive half-sum is the sum of the Levi positive
half-sum and the nilradical half-sum on the chosen compact Cartan. -/
theorem rho_eq_leviRho_add_rhoU {lambdaA : C.Weight}
    (hdom : C.Dominant (fun _ ↦ True) lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    C.rho (fun _ ↦ True) =
      C.rho (fun α ↦ (α.1 Q.grading).re = 0) + Q.rhoU.comp C.includeCompact := by
  classical
  have he : Q.rhoU.comp C.includeCompact = (1 / 2 : ℂ) •
      ∑ α ∈ Finset.univ.filter (fun α : Q.C.h.root ↦ 0 < (α.1 Q.grading).re), C.root α := by
    apply LinearMap.ext
    intro H
    simp only [ProperThetaStableParabolic.rhoU, BottomLayerCartan.root,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [he]
  unfold BottomLayerCartan.rho
  rw [← smul_add]
  congr 1
  simp only [Finset.sum_filter, true_and]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  have he' := C.positive_parabolic_grading_iff hdom hcontains α
  by_cases hp : Q.C.rootBase.IsPos α
  · by_cases hgrade : (α.1 Q.grading).re = 0
    · simp [hp, hgrade]
    · simp [hp, hgrade, he'.mpr ⟨hp, hgrade⟩]
  · simp [hp, he']


set_option maxHeartbeats 700000 in
/-- A direction pointing into every active chamber inequality has
nonpositive pairing with the difference from the chamber projection. -/
theorem weightForm_residual_nonpos_of_active_walls_for
    (roots : Q.C.h.root → Prop)
    (ν lambdaA v : C.Weight) (hproj : C.IsProjection roots ν lambdaA)
    (hv : C.IsRealWeight v)
    (hactive : ∀ α, roots α → Q.C.rootBase.IsPos α → D.weightForm lambdaA (C.root α) = 0 →
      0 ≤ D.weightForm v (C.root α)) :
    D.weightForm (ν - lambdaA) v ≤ 0 := by
  by_contra! hpos
  let b := D.weightForm
  let atTime (t : ℝ) : C.Weight := lambdaA + t • v
  have hpair (α : Q.C.h.root) (t : ℝ) :
      b (atTime t) (C.root α) = b lambdaA (C.root α) + t * b v (C.root α) := by
    simp only [atTime, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hwalls : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ α : {α : Q.C.h.root // roots α ∧ Q.C.rootBase.IsPos α ∧ 0 < b lambdaA (C.root α)},
        0 < b (atTime t) (C.root α.val) := by
    apply eventually_all.mpr
    intro α
    have hc : Continuous (fun t : ℝ ↦ b lambdaA (C.root α.val) + t * b v (C.root α.val)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hα : 0 < b lambdaA (C.root α.val) + 0 * b v (C.root α.val) := by
      simpa only [zero_mul, add_zero] using α.property.2.2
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
  have hdom : C.Dominant roots (atTime t) := by
    refine ⟨?_, ?_⟩
    · intro H Y hY
      change (lambdaA H + (t : ℂ) * v H).im = 0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hproj.1.1 H Y hY, hv H Y hY, mul_zero, zero_mul, add_zero]
    · intro α hr hα
      by_cases hz : b lambdaA (C.root α) = 0
      · rw [hpair, hz, zero_add]
        exact mul_nonneg ht.le (hactive α hr hα hz)
      · have hαpos := lt_of_le_of_ne (hproj.1.2 α hr hα) (Ne.symm hz)
        exact (hwall ⟨α, hr, hα, hαpos⟩).le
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


/-- The active-wall estimate for the full fixed positive chamber. -/
theorem weightForm_residual_nonpos_of_active_walls
    (ν lambdaA v : C.Weight) (hproj : C.IsProjection (fun _ ↦ True) ν lambdaA)
    (hv : C.IsRealWeight v)
    (hactive : ∀ α, Q.C.rootBase.IsPos α → D.weightForm lambdaA (C.root α) = 0 →
      0 ≤ D.weightForm v (C.root α)) :
    D.weightForm (ν - lambdaA) v ≤ 0 :=
  C.weightForm_residual_nonpos_of_active_walls_for _ ν lambdaA v hproj hv
    (fun α _ ↦ hactive α)

/-- A chamber projection preserves the pairing in its own direction
and increases the pairing with every dominant direction. -/
theorem projection_weightForm_support
    (roots : Q.C.h.root → Prop) (x p : C.Weight) (hp : C.IsProjection roots x p) :
    D.weightForm p x = D.weightForm p p ∧
      ∀ q : C.Weight, C.Dominant roots q → D.weightForm q x ≤ D.weightForm q p := by
  have hpp := C.weightForm_residual_nonpos_of_active_walls_for roots x p p hp hp.1.1
    (fun α hr hpos _ ↦ hp.1.2 α hr hpos)
  have hm : C.IsRealWeight (-p) := by
    intro T Y hY
    rw [LinearMap.neg_apply, Complex.neg_im, hp.1.1 T Y hY, neg_zero]
  have hmp := C.weightForm_residual_nonpos_of_active_walls_for roots x p (-p) hp hm
    (fun α _ _ h ↦ by simp only [map_neg, LinearMap.neg_apply, h, neg_zero, le_refl])
  have hEq : D.weightForm (x - p) p = 0 := by
    simp only [map_neg, LinearMap.neg_apply, neg_nonpos] at hmp
    exact le_antisymm hpp hmp
  have hs (q : C.Weight) (hq : C.Dominant roots q) : D.weightForm q x ≤ D.weightForm q p := by
    have h := C.weightForm_residual_nonpos_of_active_walls_for roots x p q hp hq.1
      (fun α hr hpos _ ↦ hq.2 α hr hpos)
    rw [D.symmetric.eq (x - p) q, map_sub] at h
    exact sub_nonpos.mp h
  rw [D.symmetric.eq (x - p) p, map_sub, sub_eq_zero] at hEq
  exact ⟨hEq, hs⟩

/-- The change in projected squared norm is bounded below by twice the
original pairing in the prescribed direction plus the squared distance
between the projections. -/
theorem projection_norm_difference_ge
    (roots : Q.C.h.root → Prop) (x y p q : C.Weight)
    (hp : C.IsProjection roots x p) (hq : C.IsProjection roots y q) :
    2 * D.weightForm p (y - x) + D.weightForm (q - p) (q - p) ≤
      D.weightForm q q - D.weightForm p p := by
  have hx := (C.projection_weightForm_support roots x p hp).1
  have hy := (C.projection_weightForm_support roots y q hq).2 p hp.1
  have hnorm : D.weightForm q q - D.weightForm p p =
      2 * (D.weightForm p q - D.weightForm p p) + D.weightForm (q - p) (q - p) := by
    simp only [map_sub, LinearMap.sub_apply, D.symmetric.eq p q]
    ring
  rw [hnorm, map_sub, hx]
  linarith

/-- A nonnegative pairing of the highest-weight difference with the
prescribed parameter gives a projected norm comparison in the Levi
chamber. Equality determines the other projected parameter. -/
theorem leviProjectedNorm_le_of_weightForm_nonneg
    (ξ ζ p q : C.Weight) (hp : C.IsLeviLambdaA ξ p) (hq : C.IsLeviLambdaA ζ q)
    (hΔ : 0 ≤ D.weightForm (ζ - ξ) p) :
    D.weightForm p p ≤ D.weightForm q q ∧
      (D.weightForm q q = D.weightForm p p → q = p) := by
  let roots : Q.C.h.root → Prop := fun α ↦ (α.1 Q.grading).re = 0
  let x := ξ + 2 • C.leviRhoCompact - C.rho roots
  let y := ζ + 2 • C.leviRhoCompact - C.rho roots
  have h := C.projection_norm_difference_ge roots x y p q hp.2 hq.2
  have he : y - x = ζ - ξ := by dsimp only [x, y]; abel
  rw [he, D.symmetric.eq p (ζ - ξ)] at h
  have hsq : 0 ≤ D.weightForm (q - p) (q - p) := by
    by_cases hz : q - p = 0
    · simp [hz]
    · exact (D.positive _ hz).le
  refine ⟨by linarith, fun heq ↦ ?_⟩
  by_contra hne
  have hpos := D.positive _ (sub_ne_zero.mpr hne)
  linarith

end ClassicalFPP.BottomLayerCartan
