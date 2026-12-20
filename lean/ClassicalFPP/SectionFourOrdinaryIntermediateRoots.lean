import ClassicalFPP.SectionFourMovingIntermediateParabolic
import ClassicalFPP.SectionFourOrdinaryFlagGradedBlocks

/-! Root crossings of the intermediate flag for the prescribed ordinary datum. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "hC" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "xCartan" x => (⟨(1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x,
  centralRealSplit_mem_commonCartan s hs x⟩ : hC)

/-- A real split grading has its given diagonal row in the common Cartan. -/
theorem centralCommonCartanCoordinates_of_realSplit (x : centralSplitFunctions s hs) (k : Fin r) :
    z (xCartan x) k = (x.val k : ℂ) := by
  rw [centralCommonCartanCoordinates_apply]
  change (centralCommonCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)).val
    (.inl k) (.inl k) = _
  rw [centralCommonCoordinates_realSplit, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]

/-- For the datum of Lemma 4.4, every strict comparison in the moving
grading is a strict comparison in the grading of the chosen ordinary
parabolic, provided the discrete planes lie below the cutoff. -/
theorem centralOrdinaryGrading_refines_moving_of_plane_bound
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs) (hx : J.ordinaryGrading.val = (xCartan x).val)
    (h : ℝ) (hh : 0 < h)
    (hnonneg : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q < h) :
    let E := (Finset.univ : Finset Line).filter
      (fun q ↦ h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val)
    ∀ i j : Fin r ⊕ Fin r,
      w (centralMovingLineSplitFunctions hs E).val i < w (centralMovingLineSplitFunctions hs E).val j →
        w x.val i < w x.val j := by
  intro E i j hij
  let u := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν
  let xν := centralOrdinaryParameterRow hs hpos η hη hlen hform J ν
  have hu (i : Fin r) : xν i = u (centralSplitAxis s hs i) :=
    congrFun (centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J ν) i
  have hnon (i : Fin r) : 0 ≤ xν i := by
    rw [hu]
    exact hnonneg (centralSplitAxis s hs i)
  have hE : (centralMovingLineSplitFunctions hs E).val = fun i ↦ if h ≤ xν i then 1 else 0 := by
    simpa only [hu] using centralMovingLineSplitFunctions_eq_cutoff_of_plane_bound hs u h hplane
  exact centralOrdinaryGrading_strict_of_parameterRow hs hpos η hη hlen hform J ν hν x hx i j
    (centralMovingLine_signed_lt_of_cutoff hs E xν hnon h hh hE i j hij)

/-- The moving lines can be placed first in an associated ordinary flag
without a bound on plane exponents. Every reversed comparison involves
one plane and one moving line. Comparisons of two line blocks and of two
plane blocks are preserved. -/
theorem centralOrdinary_sorting_crossings_plane_line
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs) (hx : J.ordinaryGrading.val = (xCartan x).val)
    (h : ℝ) (hh : 0 < h)
    (hnonneg : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q) :
    let E := (Finset.univ : Finset Line).filter
      (fun q ↦ h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val)
    let d := centralMovingLineSplitFunctions hs E
    let y := centralMovingSortedSplit hs x E
    let a : Fin r ⊕ Fin r → Fin (r - s) :=
      Sum.elim (centralSplitAxis s hs) (centralSplitAxis s hs)
    (∀ i j, w x.val i = w x.val j → w d.val i = w d.val j) ∧
    (∀ i j, w y.val i = w y.val j ↔ w x.val i = w x.val j) ∧
    ∀ i j, w x.val i < w x.val j → w y.val j < w y.val i →
      (((a i).val < s ∧ (a j) ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩) ∨
        ((a j).val < s ∧ (a i) ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  classical
  intro E d y a
  let u := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν
  let u₀ (q : Fin (r - s)) := if q.val < s then (0 : ℝ) else u q
  let t₀ (i : Fin r) := u₀ (centralSplitAxis s hs i)
  let t := centralOrdinaryParameterRow hs hpos η hη hlen hform J ν
  have hE : (Finset.univ : Finset Line).filter (fun q ↦ h ≤ u₀ q.val) = E := by
    apply Finset.filter_congr
    intro q _
    simp only [u₀, if_neg (not_lt_of_ge q.property), u]
  have hd : d.val = fun i ↦ if h ≤ t₀ i then 1 else 0 := by
    have hc := centralMovingLineSplitFunctions_eq_cutoff_of_plane_bound hs u₀ h
      (fun q hq ↦ by simpa only [u₀, if_pos hq] using hh)
    rw [hE] at hc
    exact hc
  have hgrade (i j : Fin r ⊕ Fin r) (hij : w x.val i = w x.val j) :
      w d.val i = w d.val j := by
    have hb := (centralOrdinaryGrading_signed_eq_iff hs hpos η hη hlen hform J x hx i j).mp hij
    rw [hd]
    rcases i with i | i <;> rcases j with j | j
    · change centralSplitAxis s hs i = centralSplitAxis s hs j at hb
      simp only [OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl, Algebra.algebraMap_self_apply,
        t₀, hb]
    · exact False.elim hb
    · exact False.elim hb
    · change centralSplitAxis s hs i = centralSplitAxis s hs j at hb
      simp only [OrdinaryInduction.splitDiagonalWeights, Sum.elim_inr, Algebra.algebraMap_self_apply,
        t₀, hb]
  have hcut (k : Fin r ⊕ Fin r)
      (hk : a k ∉ E.map ⟨Subtype.val, Subtype.val_injective⟩) : w d.val k = 0 := by
    rcases k with k | k
    · change (if centralSplitAxis s hs k ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩
        then (1 : ℝ) else 0) = 0
      exact if_neg hk
    · change -(if centralSplitAxis s hs k ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩
        then (1 : ℝ) else 0) = 0
      change centralSplitAxis s hs k ∉ E.map ⟨Subtype.val, Subtype.val_injective⟩ at hk
      rw [if_neg hk, neg_zero]
  have hplane (k : Fin r ⊕ Fin r) (hk : (a k).val < s) :
      a k ∉ E.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro hm
    obtain ⟨q, _, he⟩ := Finset.mem_map.mp hm
    have hv : q.val.val = (a k).val := congrArg Fin.val he
    have hq : s ≤ q.val.val := q.property
    omega
  have ht (k : Fin r) (hk : s ≤ (centralSplitAxis s hs k).val) : t₀ k = t k := by
    change u₀ (centralSplitAxis s hs k) = _
    simp only [u₀, if_neg (not_lt_of_ge hk)]
    exact (congrFun (centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J ν) k).symm
  have hw (k : Fin r ⊕ Fin r) (hk : s ≤ (a k).val) : w t₀ k = w t k := by
    rcases k with k | k
    · exact ht k hk
    · exact congrArg Neg.neg (ht k hk)
  have ht₀ (k : Fin r) : 0 ≤ t₀ k := by
    dsimp only [t₀, u₀]
    split_ifs
    · exact le_rfl
    · exact hnonneg _
  refine ⟨hgrade, centralMovingSorted_signed_eq hs x E hgrade, ?_⟩
  intro i j hij hji
  have hdji : w d.val j < w d.val i :=
    ((centralMovingSorted_signed_lt hs x E j i).mp hji).resolve_right
      (fun hl ↦ (not_lt_of_ge hij.le) hl.2)
  by_cases hi : (a i).val < s
  · exact Or.inl ⟨hi, by
      by_contra hj
      rw [hcut i (hplane i hi), hcut j hj] at hdji
      exact (lt_irrefl 0) hdji⟩
  · by_cases hj : (a j).val < s
    · exact Or.inr ⟨hj, by
        by_contra hi'
        rw [hcut i hi', hcut j (hplane j hj)] at hdji
        exact (lt_irrefl 0) hdji⟩
    · have hrev := centralMovingLine_signed_lt_of_cutoff hs E t₀ ht₀ h hh hd j i hdji
      rw [hw j (Nat.le_of_not_gt hj), hw i (Nat.le_of_not_gt hi)] at hrev
      exact ((not_lt_of_ge hij.le)
        (centralOrdinaryGrading_strict_of_parameterRow hs hpos η hη hlen hform J ν hν x hx j i hrev)).elim

private theorem root_real_on_split (β : (hC).root) :
    ∃ i j : Fin r ⊕ Fin r, ∀ x : centralSplitFunctions s hs,
      (β.1 (xCartan x)).re = w x.val i - w x.val j := by
  obtain ⟨u, hu, hβ⟩ := centralCommon_root_integerWord s hs β
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨i, j, fun x ↦ ?_⟩
  have hw (k : Fin r ⊕ Fin r) : (nativeSignedDiagonal (z (xCartan x)) k).re = w x.val k := by
    cases k <;> simp [nativeSignedDiagonal, OrdinaryInduction.splitDiagonalWeights,
      centralCommonCartanCoordinates_of_realSplit hs x]
  rw [hβ, integerCoordinateFunctional_root, Complex.sub_re, hw, hw]

/-- A restricted wall separating the prescribed ordinary chamber from the
sorted chamber is a plane--moving-line wall. The assertion uses the
grading of the actual parabolic, including when its parameter is on a wall. -/
theorem centralOrdinary_sorting_reversed_root_plane_line
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs) (hx : J.ordinaryGrading.val = (xCartan x).val)
    (h : ℝ) (hh : 0 < h)
    (hnonneg : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (β : (hC).root) (hβ : 0 < (β.1 J.ordinaryGrading).re) :
    let E := (Finset.univ : Finset Line).filter
      (fun q ↦ h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val)
    let y := centralMovingSortedSplit hs x E
    let a : Fin r ⊕ Fin r → Fin (r - s) :=
      Sum.elim (centralSplitAxis s hs) (centralSplitAxis s hs)
    (β.1 (xCartan y)).re < 0 →
    ∃ i j : Fin r ⊕ Fin r,
      (∀ t : centralSplitFunctions s hs, (β.1 (xCartan t)).re = w t.val i - w t.val j) ∧
      (((a i).val < s ∧ (a j) ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩) ∨
        ((a j).val < s ∧ (a i) ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  intro E y a hy
  obtain ⟨i, j, hroot⟩ := root_real_on_split hs β
  have hEq : J.ordinaryGrading = xCartan x := Subtype.ext hx
  rw [hEq, hroot x] at hβ
  rw [hroot y] at hy
  have hcross := (centralOrdinary_sorting_crossings_plane_line hs hpos η hη hlen hform
    J ν hν x hx h hh hnonneg).2.2 j i (sub_pos.mp hβ) (sub_neg.mp hy)
  exact ⟨i, j, hroot, or_comm.mp hcross⟩

/-- In the chosen ordinary induction, the first part of the long
operator crosses exactly the positive roots of zero moving grade.
The complementary part crosses exactly the roots of positive moving
grade. The intermediate flag has the same ordinary Levi. -/
theorem centralOrdinaryIntermediate_root_crossings
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (x : centralSplitFunctions s hs) (hx : J.ordinaryGrading.val = (xCartan x).val)
    (h : ℝ) (hh : 0 < h)
    (hnonneg : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q < h) :
    let E := (Finset.univ : Finset Line).filter
      (fun q ↦ h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val)
    let d := centralMovingLineSplitFunctions hs E
    let y := centralMovingIntermediateSplit hs x E
    centralRealSplitFlagParabolic hs y.val ≤ centralMovingLineParabolicGroup hs E ∧
    (centralRealSplitFlagParabolic hs y.val ⊓ centralRealSplitFlagParabolic hs (fun i ↦ -y.val i) =
      centralRealSplitFlagParabolic hs x.val ⊓ centralRealSplitFlagParabolic hs (fun i ↦ -x.val i)) ∧
    lemma47SplitLeviMatrixLie (S := ℂ) y.val = lemma47SplitLeviMatrixLie (S := ℂ) x.val ∧
    ∀ β : (hC).root, 0 < (β.1 J.ordinaryGrading).re →
      ((β.1 (xCartan y)).re < 0 ↔ (β.1 (xCartan d)).re = 0) ∧
      (0 < (β.1 (xCartan y)).re ↔ 0 < (β.1 (xCartan d)).re) := by
  intro E d y
  have href := centralOrdinaryGrading_refines_moving_of_plane_bound hs hpos η hη hlen hform
    J ν hν x hx h hh hnonneg hplane
  refine ⟨?_, centralMovingIntermediate_realLevi_eq hs x E href,
    centralMovingIntermediate_levi_eq hs x E href, ?_⟩
  · exact centralRealSplitFlagParabolic_le_of_signedComparisons hs y.val d.val
      (fun i j hij ↦ (centralMovingIntermediate_signed_lt hs x E i j).mpr (Or.inl hij))
  · intro β hβ
    obtain ⟨i, j, he⟩ := root_real_on_split hs β
    have hX : (J.ordinaryGrading : hC) = xCartan x := Subtype.ext hx
    have hvalue : (β.1 J.ordinaryGrading).re = w x.val i - w x.val j :=
      (congrArg (fun H : hC ↦ (β.1 H).re) hX).trans (he x)
    have hij : w x.val j < w x.val i := sub_pos.mp (hvalue ▸ hβ)
    simp only [he y, he d, sub_neg, sub_eq_zero, sub_pos]
    obtain ⟨hB, hComplement⟩ := centralMovingIntermediate_crossings hs x E href j i hij
    exact ⟨hB.trans eq_comm, hComplement⟩

/-- The real pairing with the projected coroot in the ordinary inducing
parameter is the pairing with the normalized integer coroot row. -/
theorem centralOrdinaryProjectedCoroot_eq_word
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (β : (hC).root)
    (u : Fin r → ℤ) (hu : ∀ H : hC, β.1 H = integerCoordinateFunctional z u H) :
    0 < (∑ i, (u i : ℝ) ^ 2) ∧
      ∀ ν : Module.Dual ℂ (G).splitSpace,
        (ν (J.splitProjection (IsKilling.coroot β.1).val)).re =
          (2 / ∑ i, (u i : ℝ) ^ 2) *
            ∑ i, (u i : ℝ) * centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i := by
  have hn : ∃ i, u i ≠ 0 := by
    by_contra! hn
    apply (hC).isNonZero_coe_root β
    funext H
    rw [hu H, integerCoordinateFunctional_apply]
    simp [hn]
  obtain ⟨i, hi⟩ := hn
  have hdenom : 0 < ∑ i, (u i : ℝ) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩
  let c : ℝ := 2 / ∑ i, (u i : ℝ) ^ 2
  have hco : IsKilling.coroot β.1 = (z).symm (fun i ↦ ((c * (u i : ℝ) : ℝ) : ℂ)) := by
    apply (z).injective
    rw [(z).apply_symm_apply, centralCommonCartan_coroot_coordinates s hs i β u hu]
    funext k
    dsimp only [c]
    push_cast
    rfl
  refine ⟨hdenom, fun ν ↦ ?_⟩
  change _ = c * _
  rw [hco, centralOrdinaryParameterRow_apply hs hpos η hη hlen hform, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The real projected coroot pairing changes by the moving root grade
times the positive coroot normalization. In particular, on the roots
crossed by the first step it is constant throughout the deformation. -/
theorem centralOrdinaryProjectedCoroot_moving_increment
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (β : (hC).root) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (ν : Module.Dual ℂ (G).splitSpace) (E : Finset Line) (t : ℝ),
        let ν' := ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
        let Hβ := (IsKilling.coroot β.1).val
        (ν' (J.splitProjection Hβ)).re - (ν (J.splitProjection Hβ)).re =
          c * (t * (β.1 (xCartan (centralMovingLineSplitFunctions hs E))).re) := by
  obtain ⟨u, _, hu⟩ := centralCommon_root_integerWord s hs β
  obtain ⟨hdenom, hpair₀⟩ := centralOrdinaryProjectedCoroot_eq_word hs hpos η hη hlen hform J β u hu
  let c : ℝ := 2 / ∑ i, (u i : ℝ) ^ 2
  have hpair (ν : Module.Dual ℂ (G).splitSpace) :
      (ν (J.splitProjection (IsKilling.coroot β.1).val)).re =
        c * ∑ i, (u i : ℝ) * centralOrdinaryParameterRow hs hpos η hη hlen hform J ν i := hpair₀ ν
  refine ⟨c, div_pos (by norm_num) hdenom, ?_⟩
  intro ν E t ν' Hβ
  let D := xCartan (centralMovingLineSplitFunctions hs E)
  have hD : (β.1 D).re = ∑ i, (u i : ℝ) * (centralMovingLineSplitFunctions hs E).val i := by
    rw [hu D, integerCoordinateFunctional_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [D, centralCommonCartanCoordinates_of_realSplit, Complex.mul_re]
  change (ν' (J.splitProjection (IsKilling.coroot β.1).val)).re -
    (ν (J.splitProjection (IsKilling.coroot β.1).val)).re = c * (t * (β.1 D).re)
  rw [hpair ν', hpair ν, ← mul_sub, ← Finset.sum_sub_distrib, hD]
  apply congrArg (fun t : ℝ ↦ c * t)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (u k : ℝ) * centralOrdinaryParameterRow hs hpos η hη hlen hform J
      (ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E) k - _ = _
  rw [centralOrdinaryParameterRow_add_movingLineDirection hs hpos η hη hlen hform, Complex.ofReal_re]
  ring

/-- For the prescribed ordinary datum, one intermediate parabolic factors
the long operator at every regular parameter supplied by the Knapp--Stein
cocycle. The projected coroot pairings of the first step are constant, and
those of the complementary step increase under a positive increment. -/
theorem centralOrdinary_movingLong_factor_and_coroots
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (hν : J.IsDominant ν)
    (h : ℝ) (hh : 0 < h)
    (hnonneg : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q < h)
    (regular : Set ℝ) (A : ℝ → (Fin r → ℝ) → (Fin r → ℝ) → V →ₗ[ℂ] V)
    (hKS : ∀ t ∈ regular, ∀ x₁ x₂ x₃ : Fin r → ℝ,
      (centralRealSplitFlagParabolic hs x₂ ⊓ centralRealSplitFlagParabolic hs (-x₂) =
        centralRealSplitFlagParabolic hs x₁ ⊓ centralRealSplitFlagParabolic hs (-x₁)) →
      (centralRealSplitFlagParabolic hs x₃ ⊓ centralRealSplitFlagParabolic hs (-x₃) =
        centralRealSplitFlagParabolic hs x₁ ⊓ centralRealSplitFlagParabolic hs (-x₁)) →
      A t x₃ x₁ = (A t x₃ x₂).comp (A t x₂ x₁)) :
    let E := (Finset.univ : Finset Line).filter
      (fun q ↦ h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val)
    ∃ x : centralSplitFunctions s hs, J.ordinaryGrading.val = (xCartan x).val ∧
      let y := centralMovingIntermediateSplit hs x E
      (∀ t ∈ regular, A t (-x.val) x.val = (A t (-x.val) y.val).comp (A t y.val x.val)) ∧
      ∀ β : (hC).root, 0 < (β.1 J.ordinaryGrading).re → ∀ t : ℝ,
        let ν' := ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
        let Hβ := J.splitProjection (IsKilling.coroot β.1).val
        ((β.1 (xCartan y)).re < 0 → (ν' Hβ).re = (ν Hβ).re) ∧
        (0 < (β.1 (xCartan y)).re → 0 < t → (ν Hβ).re < (ν' Hβ).re) := by
  intro E
  obtain ⟨x, hx⟩ := centralOrdinaryGrading_exists_realSplit hs hpos η hη hlen hform J
  have href := centralOrdinaryGrading_refines_moving_of_plane_bound hs hpos η hη hlen hform
    J ν hν x hx h hh hnonneg hplane
  obtain ⟨_, _, _, hcross⟩ := centralOrdinaryIntermediate_root_crossings hs hpos η hη hlen hform
    J ν hν x hx h hh hnonneg hplane
  refine ⟨x, hx, (fun t ht ↦ centralMovingLong_factor_of_knappStein hs x E href (A t) (hKS t ht)), ?_⟩
  intro β hβ t ν' Hβ
  obtain ⟨hfirst, hsecond⟩ := hcross β hβ
  obtain ⟨c, hc, he⟩ := centralOrdinaryProjectedCoroot_moving_increment hs hpos η hη hlen hform J β
  have hdiff := he ν E t
  refine ⟨fun hn ↦ ?_, fun hp ht ↦ ?_⟩
  · have hz := hfirst.mp hn
    exact sub_eq_zero.mp (hdiff.trans ((congrArg (fun a : ℝ ↦ c * (t * a)) hz).trans (by simp)))
  · exact sub_pos.mp (hdiff.symm ▸ mul_pos hc (mul_pos ht (hsecond.mp hp)))

end ClassicalFPP.SectionFour
