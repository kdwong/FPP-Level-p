import ClassicalFPP.SectionFourOriginalBottomCartan
import ClassicalFPP.SectionFourOriginalCompactRho
import ClassicalFPP.SectionFourOriginalShiftedDominance
import ClassicalFPP.SectionFourLocalShiftedSites

/-! Compact positive-root half-sums of the actual original content Levi. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem local_positive_pair_coordinate_sum (m : ℕ) (k : Fin m) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i < j then ((if i = k then 1 else 0) - (if j = k then 1 else 0) : ℂ) else 0) =
        (m : ℂ) - 1 - 2 * k.val := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp [Fin.sum_univ_succ]
    · have hz : (0 : Fin (m + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [Fin.sum_univ_succ, ih, hz]
      ring

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "𝔱" => originalNativeCompactCartan n
local notation "W" => Module.Dual ℂ 𝔱
local notation "D" => originalNativeCompactWeightData n
local notation "ψ" => originalNativeCompactWeightCoordinates n

/-- The original compact root vanishes on the content grading precisely
when its two original indices lie in the same signed content level. -/
theorem originalNativeCompact_root_parameter_zero_iff
    (c : Fin n → ℝ) (α : (𝔱).root) :
    α.1 (originalNativeCompactCartanParameter n c) = 0 ↔
      c (originalNativeCompactRootPair n α).val.1 =
        c (originalNativeCompactRootPair n α).val.2 := by
  rw [(originalNativeCompactRootPair n α).property.2,
    originalNativeCompactLieEquiv_parameter]
  simp only [Matrix.diagonal_apply_eq, sub_eq_zero, Complex.ofReal_inj]

theorem compact_levi_root_coordinate_sum (c : Fin n → ℝ) (k : Fin n) :
    (∑ α ∈ Finset.univ.filter (fun α : (𝔱).root ↦
      0 < (α.1 (originalNativeCompactPositiveElement n)).re ∧
        α.1 (originalNativeCompactCartanParameter n c) = 0),
          ψ α.1.toLinear k) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ c i = c j then
          ((if i = k then 1 else 0) - (if j = k then 1 else 0) : ℂ) else 0 := by
  let f (p : Fin n × Fin n) : ℂ :=
    (if p.1 = k then 1 else 0) - (if p.2 = k then 1 else 0)
  have hs :
      (∑ α ∈ Finset.univ.filter (fun α : (𝔱).root ↦
        0 < (α.1 (originalNativeCompactPositiveElement n)).re ∧
          α.1 (originalNativeCompactCartanParameter n c) = 0), ψ α.1.toLinear k) =
      ∑ α : OriginalPositiveCompactRoot n,
        if α.val.1 (originalNativeCompactCartanParameter n c) = 0 then ψ α.val.1.toLinear k else 0 := by
    calc
      _ = ∑ α ∈ Finset.univ.filter (fun α : (𝔱).root ↦
          0 < (α.1 (originalNativeCompactPositiveElement n)).re),
          if α.1 (originalNativeCompactCartanParameter n c) = 0 then ψ α.1.toLinear k else 0 := by
        simp only [Finset.sum_filter, ite_and]
      _ = _ := Finset.sum_subtype
        (p := fun α : (𝔱).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re)
        _ (by simp) (fun α : (𝔱).root ↦
          if α.1 (originalNativeCompactCartanParameter n c) = 0 then ψ α.1.toLinear k else 0)
  have he :
      (∑ α : OriginalPositiveCompactRoot n,
        if α.val.1 (originalNativeCompactCartanParameter n c) = 0 then ψ α.val.1.toLinear k else 0) =
      ∑ p : OriginalPositiveCompactPair n,
        if c p.val.1 = c p.val.2 then f p.val else 0 := by
    apply Fintype.sum_equiv (originalPositiveCompactRootEquiv n)
    intro α
    change (if α.val.1 (originalNativeCompactCartanParameter n c) = 0 then
      ψ α.val.1.toLinear k else 0) =
        if c (originalNativeCompactRootPair n α.val).val.1 =
          c (originalNativeCompactRootPair n α.val).val.2 then
            f (originalNativeCompactRootPair n α.val).val else 0
    have hv : ψ α.val.1.toLinear k = f (originalNativeCompactRootPair n α.val).val := by
      have hv₀ := congrFun (originalNativeCompactWeightCoordinates_root n α.val) k
      simpa [f, Pi.single_apply, eq_comm] using hv₀
    exact if_congr (originalNativeCompact_root_parameter_zero_iff n c α.val) hv rfl
  have hp :
      (∑ p : OriginalPositiveCompactPair n,
        if c p.val.1 = c p.val.2 then f p.val else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        if c p.1 = c p.2 then f p else 0 :=
    (Finset.sum_subtype (p := fun p : Fin n × Fin n ↦ p.1 < p.2)
      _ (by simp) (fun p : Fin n × Fin n ↦
        if c p.1 = c p.2 then f p else 0)).symm
  have hf : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      if c p.1 = c p.2 then f p else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ c i = c j then
          ((if i = k then 1 else 0) - (if j = k then 1 else 0) : ℂ) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [ite_and, f]
  exact hs.trans (he.trans (hp.trans hf))

private theorem sum_content_level (c : Fin n → ℝ) (a : ℝ) (f : Fin n → ℂ) :
    (∑ i ∈ contentLevelIndexSet c a, f i) =
      ∑ t : Fin (contentLevelIndexSet c a).card, f (contentLevelIndex c a t) := by
  let s := contentLevelIndexSet c a
  let e := s.orderIsoOfFin rfl
  have hs : (∑ i ∈ s, f i) = ∑ i : s, f i.val := Finset.sum_subtype _ (by simp) _
  exact hs.trans (e.toEquiv.sum_comp (fun i : s ↦ f i.val)).symm

private theorem content_pair_coordinate_sum (c : Fin n → ℝ) (a : ℝ)
    (t : Fin (contentLevelIndexSet c a).card) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ c i = c j then
        ((if i = contentLevelIndex c a t then 1 else 0) -
          (if j = contentLevelIndex c a t then 1 else 0) : ℂ) else 0) =
        ((contentLevelIndexSet c a).card : ℂ) - 1 - 2 * t.val := by
  let e := contentLevelIndex c a
  let k := e t
  have hk : c k = a := contentLevelIndex_level c a t
  let f (i j : Fin n) : ℂ :=
    if i < j then (if i = k then 1 else 0) - (if j = k then 1 else 0) else 0
  have hterm (i j : Fin n) :
      (if i < j ∧ c i = c j then
        ((if i = k then 1 else 0) - (if j = k then 1 else 0) : ℂ) else 0) =
      if c i = a then if c j = a then f i j else 0 else 0 := by
    by_cases hi : i = k
    · subst i
      simp only [hk, ↓reduceIte]
      by_cases hj : c j = a
      · simp [hj, f, hk]
      · simp [hj, Ne.symm hj, f, hk]
    · by_cases hj : j = k
      · subst j
        simp only [hk, ↓reduceIte]
        by_cases hi' : c i = a <;> simp [hi', f, hk, hi]
      · simp [hi, hj, f]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, if c i = a then if c j = a then f i j else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ ↦ hterm i j)
    _ = ∑ i ∈ contentLevelIndexSet c a, ∑ j ∈ contentLevelIndexSet c a, f i j := by
      simp only [contentLevelIndexSet, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp_all
    _ = ∑ u : Fin (contentLevelIndexSet c a).card,
        ∑ v : Fin (contentLevelIndexSet c a).card, f (e u) (e v) := by
      rw [sum_content_level]
      apply Finset.sum_congr rfl
      intro u _
      exact sum_content_level n c a (f (e u))
    _ = ∑ u : Fin (contentLevelIndexSet c a).card,
        ∑ v : Fin (contentLevelIndexSet c a).card,
          if u < v then ((if u = t then 1 else 0) - (if v = t then 1 else 0) : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      simp only [f, k, e.lt_iff_lt, e.injective.eq_iff]
    _ = _ := local_positive_pair_coordinate_sum _ t

/-- The compact Levi root sum on an actual content fibre has the ordinary
type-A half-sum coordinates in increasing original index order. -/
theorem originalNativeCompact_leviRootSum_level_coordinates
    (c : Fin n → ℝ) (a : ℝ) (t : Fin (contentLevelIndexSet c a).card) :
    (∑ α ∈ Finset.univ.filter (fun α : (𝔱).root ↦
      0 < (α.1 (originalNativeCompactPositiveElement n)).re ∧
        α.1 (originalNativeCompactCartanParameter n c) = 0),
          ψ α.1.toLinear (contentLevelIndex c a t)) =
      ((contentLevelIndexSet c a).card : ℂ) - 1 - 2 * t.val := by
  rw [compact_levi_root_coordinate_sum]
  exact content_pair_coordinate_sum n c a t

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc
variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (originalContentParabolic n μ hμ hc))

/-- The grading in every Cartan supplied for the original content
parabolic is the actual original signed-content Cartan element. -/
theorem originalContentCartan_compactGrading_eq :
    C.compactGrading = originalNativeCompactCartanParameter n (signedContent μ) := by
  apply Subtype.ext
  apply Subtype.ext
  have he := congrArg (fun T : (Q).C.h ↦ (T : ℂ ⊗[ℝ]
    LieAlgebra.Symplectic.sp (Fin n) ℝ)) C.grading_eq
  rw [C.include_eq] at he
  exact he

/-- Twice the actual compact Levi half-sum has the standard type-A
coordinates on each increasingly enumerated original content fibre. -/
theorem originalContentCartan_leviRhoCompact_level_coordinates
    (a : ℝ) (t : Fin (contentLevelIndexSet (signedContent μ) a).card) :
    ψ ((2 : ℕ) • C.leviRhoCompact) (contentLevelIndex (signedContent μ) a t) =
      ((contentLevelIndexSet (signedContent μ) a).card : ℂ) - 1 - 2 * t.val := by
  have hhalf (w : W) : (2 : ℕ) • ((1 / 2 : ℂ) • w) = w := by module
  change ψ ((2 : ℕ) • ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : (𝔱).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re ∧
      α.1 C.compactGrading = 0), α.1.toLinear)) _ = _
  rw [hhalf, originalContentCartan_compactGrading_eq]
  simpa only [map_sum, Finset.sum_apply] using
    originalNativeCompact_leviRootSum_level_coordinates n (signedContent μ) a t

/-- On decreasingly enumerated negative axes the native compact Levi
half-sum is the negative of the local bottom-row half-sum. -/
theorem originalContentCartan_leviRhoCompact_negative_coordinates
    (a : ℝ) (t : Fin (contentLevelIndexSet (signedContent μ) (-a)).card) :
    ψ ((2 : ℕ) • C.leviRhoCompact) (contentNegativeLevelIndex (signedContent μ) a t) =
      -(((contentLevelIndexSet (signedContent μ) (-a)).card : ℂ) - 1 - 2 * t.val) := by
  have he := originalContentCartan_leviRhoCompact_level_coordinates n μ hμ hc C (-a) t.rev
  change ψ ((2 : ℕ) • C.leviRhoCompact) (contentLevelIndex (signedContent μ) (-a) t.rev) = _
  rw [he]
  have hr : t.rev.val + t.val + 1 = (contentLevelIndexSet (signedContent μ) (-a)).card := by
    simp only [Fin.val_rev]
    omega
  have hrC : (t.rev.val : ℂ) + (t.val : ℂ) + 1 =
      ((contentLevelIndexSet (signedContent μ) (-a)).card : ℂ) := by exact_mod_cast hr
  linear_combination -2 * hrC

/-- Canonical original Cartan specialization of the compact Levi coordinate formula. -/
theorem originalContentBottomLayerCartan_leviRhoCompact_level_coordinates
    (a : ℝ) (t : Fin (contentLevelIndexSet (signedContent μ) a).card) :
    ψ ((2 : ℕ) • (originalContentBottomLayerCartan n μ hμ hc).leviRhoCompact)
      (contentLevelIndex (signedContent μ) a t) =
        ((contentLevelIndexSet (signedContent μ) a).card : ℂ) - 1 - 2 * t.val :=
  originalContentCartan_leviRhoCompact_level_coordinates n μ hμ hc
    (originalContentBottomLayerCartan n μ hμ hc) a t

end ClassicalFPP.SectionFour
