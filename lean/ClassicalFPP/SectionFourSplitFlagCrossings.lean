import Mathlib.GroupTheory.CosetCover
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import ClassicalFPP.SectionFourLemma47ParabolicTangent

/-! Separate crossings in a finite real arrangement of parabolic walls. -/

noncomputable section

open Filter Set
open scoped Topology

namespace ClassicalFPP.SectionFour

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [Finite I]

/-- In a finite family of nonzero linear forms, a point avoids all the
kernels. -/
private theorem exists_outside_linear_kernels (F : I → V →ₗ[ℝ] ℝ) (hF : ∀ i, F i ≠ 0) :
    ∃ z, ∀ i, F i z ≠ 0 := by
  by_contra! hn
  have hcover : (⋃ i, (LinearMap.ker (F i) : Set V)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := hn x
    exact mem_iUnion.mpr ⟨i, LinearMap.mem_ker.mpr hi⟩
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  exact hF i (LinearMap.ker_eq_top.mp hi)

/-- Along a segment, a real linear form vanishes at exactly one interior
parameter if its endpoint values have opposite signs. -/
theorem linearForm_segment_has_crossing_iff (F : V →ₗ[ℝ] ℝ) (x y : V)
    (hx : F x ≠ 0) (hy : F y ≠ 0) :
    (∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ F ((1 - t) • x + t • y) = 0) ↔ F x * F y < 0 := by
  have he (t : ℝ) : F ((1 - t) • x + t • y) = F x + t * (F y - F x) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, _⟩
    rw [he] at ht'
    rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with h' | h'
    · exfalso
      have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) h
      have h₂ := mul_neg_of_pos_of_neg ht.1 h'
      nlinarith
    · exact mul_neg_of_neg_of_pos h h'
    · exact mul_neg_of_pos_of_neg h h'
    · exfalso
      have h₁ := mul_pos (sub_pos.mpr ht.2) h
      have h₂ := mul_pos ht.1 h'
      nlinarith
  · intro h
    let t := F x / (F x - F y)
    have hxy : F x - F y ≠ 0 := by
      intro hxy
      rw [(sub_eq_zero.mp hxy)] at h
      exact (not_lt_of_ge (mul_self_nonneg _)) h
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨div_pos h₁ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      · exact ⟨div_pos_of_neg_of_neg h₁ (by linarith), (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
    have ht' : F ((1 - t) • x + t • y) = 0 := by
      rw [he]
      dsimp only [t]
      field_simp
      <;> ring
    refine ⟨t, ⟨ht, ht'⟩, fun s hs ↦ ?_⟩
    have hs' := hs.2
    rw [he] at hs'
    change s = F x / (F x - F y)
    apply (eq_div_iff hxy).mpr
    linarith

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- Keep the endpoint in its chamber and separate the times at which
two distinct walls are crossed. The index family contains one defining
linear form per wall. -/
theorem exists_splitFlag_endpoint_with_distinct_crossings
    (F : I → V →ₗ[ℝ] ℝ) (hF : ∀ i, Continuous (F i)) (x y : V)
    (hx : ∀ i, F i x ≠ 0) (hy : ∀ i, F i y ≠ 0)
    (hij : ∀ i j, i ≠ j → F i x • F j ≠ F j x • F i) :
    ∃ z, (∀ i, 0 < F i z * F i y) ∧
      ∀ i j, i ≠ j → ∀ t : ℝ,
        F i ((1 - t) • x + t • z) = 0 → F j ((1 - t) • x + t • z) ≠ 0 := by
  let J := {p : I × I // p.1 ≠ p.2}
  let D (p : J) := F p.val.1 x • F p.val.2 - F p.val.2 x • F p.val.1
  obtain ⟨u, hu⟩ := exists_outside_linear_kernels D
    (fun p ↦ sub_ne_zero.mpr (hij p.val.1 p.val.2 p.property))
  let L := 𝓝[>] (0 : ℝ)
  let z (s : ℝ) := y + s • u
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hz₀ : z 0 = y := by simp [z]
  have hsign : ∀ᶠ s in L, ∀ i, 0 < F i (z s) * F i y := by
    apply Filter.eventually_all.mpr
    intro i
    have h : Continuous fun s ↦ F i (z s) * F i y := ((hF i).comp hz).mul continuous_const
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (isOpen_lt continuous_const h).mem_nhds
      (show 0 < F i (z 0) * F i y by rw [hz₀]; exact mul_self_pos.mpr (hy i))
  have havoid : ∀ᶠ s in L, ∀ p : J, D p (z s) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro p
    by_cases hp : D p y = 0
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
      change D p (y + s • u) ≠ 0
      rw [map_add, hp, zero_add, map_smul, smul_eq_mul]
      exact mul_ne_zero (ne_of_gt hs) (hu p)
    · have h : Continuous fun s ↦ D p (z s) := by
        change Continuous fun s ↦ F p.val.1 x * F p.val.2 (z s) - F p.val.2 x * F p.val.1 (z s)
        exact (continuous_const.mul ((hF _).comp hz)).sub (continuous_const.mul ((hF _).comp hz))
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact (isOpen_ne_fun h continuous_const).mem_nhds (show D p (z 0) ≠ 0 by rwa [hz₀])
  obtain ⟨s, hs, hk⟩ := (hsign.and havoid).exists
  refine ⟨z s, hs, fun i j hne t hi hj ↦ ?_⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact hx i (by simpa using hi)
  have ha (k : I) : F k ((1 - t) • x + t • z s) = (1 - t) * F k x + t * F k (z s) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [ha] at hi hj
  apply hk ⟨(i, j), hne⟩
  change F i x * F j (z s) - F j x * F i (z s) = 0
  apply (mul_eq_zero.mp (show t * (F i x * F j (z s) - F j x * F i (z s)) = 0 by
    linear_combination F i x * hj - F j x * hi)).resolve_left ht

/-- The defining forms of a split flag may list proportional roots.
Normalize them at the starting flag. Two forms then vanish together
only if they define the same wall, with no choice of representatives. -/
theorem exists_splitFlag_endpoint_for_signed_roots
    (F : I → V →ₗ[ℝ] ℝ) (hF : ∀ i, Continuous (F i)) (x y : V)
    (hx : ∀ i, F i x ≠ 0) (hy : ∀ i, F i y ≠ 0) :
    ∃ z, (∀ i, 0 < F i z * F i y) ∧
      ∀ i j, (F i x)⁻¹ • F i ≠ (F j x)⁻¹ • F j → ∀ t : ℝ,
        F i ((1 - t) • x + t • z) = 0 → F j ((1 - t) • x + t • z) ≠ 0 := by
  let G (i : I) := (F i x)⁻¹ • F i
  let J := Set.range G
  letI : Finite J := (Set.finite_range G).to_subtype
  let H (j : J) : V →ₗ[ℝ] ℝ := j.val
  let k (i : I) : J := ⟨G i, i, rfl⟩
  have hG (i : I) (v : V) : G i v = (F i x)⁻¹ * F i v := rfl
  have hHx (j : J) : H j x = 1 := by
    obtain ⟨i, hi⟩ := j.property
    change j.val x = 1
    rw [← hi, hG]
    exact inv_mul_cancel₀ (hx i)
  have hHy (j : J) : H j y ≠ 0 := by
    obtain ⟨i, hi⟩ := j.property
    change j.val y ≠ 0
    rw [← hi, hG]
    exact mul_ne_zero (inv_ne_zero (hx i)) (hy i)
  have hc (j : J) : Continuous (H j) := by
    obtain ⟨i, hi⟩ := j.property
    change Continuous j.val
    rw [← hi]
    exact continuous_const.mul (hF i)
  obtain ⟨z, hz, hcross⟩ := exists_splitFlag_endpoint_with_distinct_crossings H hc x y
    (fun j ↦ (hHx j).trans_ne one_ne_zero) hHy (fun i j hij ↦ by
      rw [hHx, hHx, one_smul, one_smul]
      intro h
      apply hij
      symm
      exact Subtype.ext h)
  refine ⟨z, ?_, ?_⟩
  · intro i
    have h := hz (k i)
    change 0 < G i z * G i y at h
    rw [hG, hG, mul_mul_mul_comm] at h
    have hs : 0 < (F i x)⁻¹ * (F i x)⁻¹ := mul_self_pos.mpr (inv_ne_zero (hx i))
    exact pos_of_mul_pos_right h (le_of_lt hs)
  · intro i j hij t hi hj
    apply hcross (k i) (k j) (fun h ↦ hij (congrArg Subtype.val h)) t
    · change G i ((1 - t) • x + t • z) = 0
      rw [hG, hi, mul_zero]
    · change G j ((1 - t) • x + t • z) = 0
      rw [hG, hj, mul_zero]

section SignedAxes

variable {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Idx → Fin n)

/-- Regularity is a property of the signed chamber. -/
theorem signedFlag_injective_of_same_order {x y : Fin n → ℝ}
    (hx : Function.Injective (w x)) (h : ∀ i j, w x i < w x j ↔ w y i < w y j) :
    Function.Injective (w y) := by
  intro i j he
  apply hx
  exact le_antisymm
    (le_of_not_gt (fun hij ↦ (ne_of_gt ((h j i).mp hij)) he))
    (le_of_not_gt (fun hij ↦ (ne_of_lt ((h i j).mp hij)) he))

/-- Reversing the order inside each block of a coarse flag produces
another regular flag refining the same coarse flag. The assertion
applies to arbitrary real coarse exponents, including equal exponents. -/
theorem exists_signedFlag_opposite_refinement (x c : Fin n → ℝ) (hx : Function.Injective (w x)) :
    ∃ y : Fin n → ℝ, Function.Injective (w y) ∧
      ∀ p q : Idx, w y p < w y q ↔ w c p < w c q ∨ w c p = w c q ∧ w x q < w x p := by
  classical
  let weight (a : Idx × Idx) := |w x a.1 - w x a.2| / |w c a.1 - w c a.2|
  let M := 1 + ∑ a, weight a
  let y := M • c - x
  have hy (p : Idx) : w y p = M * w c p - w x p := by
    rcases p with p | p
    · rfl
    · change -(M * c p - x p) = M * (-c p) - (-x p)
      ring
  have hstrict (p q : Idx) (hpq : w c p < w c q) : w y p < w y q := by
    have hnon (a : Idx × Idx) : 0 ≤ weight a := div_nonneg (abs_nonneg _) (abs_nonneg _)
    have hw : weight (q, p) ≤ ∑ a, weight a :=
      Finset.single_le_sum (fun a _ ↦ hnon a) (Finset.mem_univ (q, p))
    have hlt : weight (q, p) < M := by dsimp only [M]; linarith
    have hprod : |w x q - w x p| < M * (w c q - w c p) := by
      change |w x q - w x p| / |w c q - w c p| < M at hlt
      rw [abs_of_pos (sub_pos.mpr hpq)] at hlt
      exact (div_lt_iff₀ (sub_pos.mpr hpq)).mp hlt
    rw [hy, hy]
    nlinarith only [hprod, le_abs_self (w x q - w x p)]
  have hord (p q : Idx) : w y p < w y q ↔
      w c p < w c q ∨ w c p = w c q ∧ w x q < w x p := by
    rcases lt_trichotomy (w c p) (w c q) with hl | he | hg
    · simp [hl, hstrict p q hl]
    · rw [hy, hy, he, sub_lt_sub_iff_left]
      simp
    · simp [not_lt_of_gt hg, ne_of_gt hg, not_lt_of_gt (hstrict q p hg)]
  refine ⟨y, ?_, hord⟩
  intro p q hpq
  by_contra hn
  have heq : w c p = w c q := by
    apply le_antisymm
    · exact le_of_not_gt (fun h ↦ (ne_of_gt (hstrict q p h)) hpq)
    · exact le_of_not_gt (fun h ↦ (ne_of_lt (hstrict p q h)) hpq)
  rw [hy, hy, heq] at hpq
  exact hx.ne hn (by linarith)

private def signedAxisEvaluation : Idx → (Fin n → ℝ) →ₗ[ℝ] ℝ
  | .inl i => LinearMap.proj i
  | .inr i => -LinearMap.proj i

private def signedAxisWall (p q : Idx) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  signedAxisEvaluation p - signedAxisEvaluation q

private theorem signedAxisWall_apply (p q : Idx) (x : Fin n → ℝ) :
    signedAxisWall p q x = w x p - w x q := by
  rcases p with i | i <;> rcases q with j | j <;> rfl

/-- The existing equality blocks are excluded from the crossing times.
The remaining walls of a straight segment have a finite enumeration,
valid also when the endpoint flags already have discrete-plane blocks. -/
theorem signedFlagWall_ordered_parameters (x y : Fin n → ℝ) :
    ∃ (l : ℕ) (t : Fin l ↪o ℝ), ∀ u : ℝ,
      (∃ i, t i = u) ↔ u ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ p q : Idx, w x p ≠ w x q ∧
          w ((1 - u) • x + u • y) p = w ((1 - u) • x + u • y) q := by
  classical
  let root (p : Idx × Idx) := signedAxisWall p.1 p.2
  let time (p : Idx × Idx) := root p x / (root p x - root p y)
  let U := (Finset.univ.filter fun p : Idx × Idx ↦
    root p x ≠ 0 ∧ time p ∈ Set.Ioo (0 : ℝ) 1).image time
  refine ⟨U.card, U.orderEmbOfFin rfl, fun u ↦ ?_⟩
  have hr : (∃ i, U.orderEmbOfFin rfl i = u) ↔ u ∈ U := by
    change u ∈ Set.range (U.orderEmbOfFin rfl) ↔ u ∈ U
    rw [Finset.range_orderEmbOfFin]
    rfl
  have he (p : Idx × Idx) (u : ℝ) :
      root p ((1 - u) • x + u • y) = root p x - u * (root p x - root p y) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hr]
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp₀, hp₁⟩ := (Finset.mem_filter.mp hp).2
    have hden : root p x - root p y ≠ 0 := by
      intro hh
      have ht : time p = 0 := by rw [show time p = root p x / _ from rfl, hh, div_zero]
      exact (ne_of_gt hp₁.1) ht
    refine ⟨hp₁, p.1, p.2, ?_, ?_⟩
    · exact sub_ne_zero.mp (by simpa only [root, signedAxisWall_apply] using hp₀)
    · have hh : root p ((1 - time p) • x + time p • y) = 0 := by
        rw [he, show time p = root p x / _ from rfl, div_mul_cancel₀ _ hden, sub_self]
      exact sub_eq_zero.mp (by simpa only [root, signedAxisWall_apply] using hh)
  · rintro ⟨hu, i, j, hij, hh⟩
    let p : Idx × Idx := (i, j)
    have hp₀ : root p x ≠ 0 := by
      simpa only [root, p, signedAxisWall_apply, sub_ne_zero] using hij
    have hr₀ : root p ((1 - u) • x + u • y) = 0 := by
      simp only [root, p, signedAxisWall_apply, hh, sub_self]
    rw [he] at hr₀
    have hd : root p x - root p y ≠ 0 := by
      intro h
      rw [h, mul_zero, sub_zero] at hr₀
      exact hp₀ hr₀
    have ht : time p = u := (div_eq_iff hd).mpr (sub_eq_zero.mp hr₀)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀, ht.symm ▸ hu⟩, ht⟩

/-- A wall met in the interior has the opposite orientation at the
two endpoints. The strict inequality at the final endpoint fixes which
orientation occurs at the starting endpoint. -/
theorem signedFlagWall_crossing_oriented (y z : Fin n → ℝ) (p q : Idx) (t : ℝ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hz : w z q < w z p)
    (hw : w ((1 - t) • y + t • z) p = w ((1 - t) • y + t • z) q) :
    w y p < w y q := by
  let F := signedAxisWall p q
  have he₀ : F ((1 - t) • y + t • z) = 0 := by
    rw [signedAxisWall_apply, sub_eq_zero]
    exact hw
  have he : (1 - t) * (w y p - w y q) + t * (w z p - w z q) = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      signedAxisWall_apply, signedAxisWall_apply] at he₀
    exact he₀
  by_contra! hn
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hn)
  have h₂ := mul_pos ht.1 (sub_pos.mpr hz)
  linarith

/-- At a collision, the signs of the two adjacent refinements are
the signs at the corresponding endpoints of the segment. -/
theorem signedFlagWall_order_on_both_sides (y z : Fin n → ℝ) (p q : Idx)
    {u t v : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hu : u < t) (hv : t < v)
    (hc : w ((1 - t) • y + t • z) p = w ((1 - t) • y + t • z) q) :
    (w ((1 - u) • y + u • z) p < w ((1 - u) • y + u • z) q ↔ w y p < w y q) ∧
      (w ((1 - v) • y + v • z) p < w ((1 - v) • y + v • z) q ↔ w z p < w z q) := by
  let F := signedAxisWall p q
  let a (s : ℝ) := (1 - s) • y + s • z
  have he (s : ℝ) : F (a s) = (1 - s) * F y + s * F z := by
    change F ((1 - s) • y + s • z) = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hz : (1 - t) * F y + t * F z = 0 := by
    rw [← he, show F (a t) = w (a t) p - w (a t) q from signedAxisWall_apply p q (a t)]
    exact sub_eq_zero.mpr hc
  have h₁ : t * F (a u) = (t - u) * F y := by
    rw [he]
    linear_combination u * hz
  have h₂ : (1 - t) * F (a v) = (v - t) * F z := by
    rw [he]
    linear_combination (1 - v) * hz
  have hmul {b x : ℝ} (hb : 0 < b) : b * x < 0 ↔ x < 0 := by
    exact ⟨fun h ↦ lt_of_not_ge (fun hx ↦ (not_lt_of_ge (mul_nonneg hb.le hx)) h),
      mul_neg_of_pos_of_neg hb⟩
  have hs₁ : F (a u) < 0 ↔ F y < 0 := by
    calc
      F (a u) < 0 ↔ t * F (a u) < 0 := (hmul ht.1).symm
      _ ↔ F y < 0 := h₁ ▸ hmul (sub_pos.mpr hu)
  have hs₂ : F (a v) < 0 ↔ F z < 0 := by
    calc
      F (a v) < 0 ↔ (1 - t) * F (a v) < 0 := (hmul (sub_pos.mpr ht.2)).symm
      _ ↔ F z < 0 := h₂ ▸ hmul (sub_pos.mpr hv)
  change (signedAxisWall p q (a u) < 0 ↔ signedAxisWall p q y < 0) at hs₁
  change (signedAxisWall p q (a v) < 0 ↔ signedAxisWall p q z < 0) at hs₂
  simpa only [signedAxisWall_apply, sub_neg, a] using And.intro hs₁ hs₂

private theorem signedFlag_lt_iff_of_no_collision (x z : Fin n → ℝ) (p q : Idx)
    {u v : ℝ} (huv : u ≤ v)
    (hne : ∀ b ∈ Set.Icc u v,
      w ((1 - b) • x + b • z) p ≠ w ((1 - b) • x + b • z) q) :
    w ((1 - u) • x + u • z) p < w ((1 - u) • x + u • z) q ↔
      w ((1 - v) • x + v • z) p < w ((1 - v) • x + v • z) q := by
  let row (b : ℝ) := (1 - b) • x + b • z
  let F (b : ℝ) := signedAxisWall p q (row b)
  have hF (b : ℝ) : F b = w (row b) p - w (row b) q := signedAxisWall_apply p q _
  have hc : Continuous F := by
    have he : F = fun b : ℝ ↦ (1 - b) * signedAxisWall p q x + b * signedAxisWall p q z := by
      funext b
      simp only [F, row, map_add, map_smul, smul_eq_mul]
    rw [he]
    fun_prop
  have hn (b : ℝ) (hb : b ∈ Set.Icc u v) : F b ≠ 0 := by
    rw [hF, sub_ne_zero]
    exact hne b hb
  have hsign : F u < 0 ↔ F v < 0 := by
    constructor
    · intro hu
      by_contra! hv
      obtain ⟨b, hb, he⟩ := intermediate_value_Icc huv hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (F u) (F v) from ⟨hu.le, hv⟩)
      exact hn b hb he
    · intro hv
      by_contra! hu
      obtain ⟨b, hb, he⟩ := intermediate_value_Icc' huv hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (F v) (F u) from ⟨hv.le, hu⟩)
      exact hn b hb he
  simpa only [hF, sub_neg, row] using hsign

/-- An ordered enumeration of all interior collisions yields one regular
flag in each complementary interval. The two neighboring flags refine
the wall flag and agree in signed order with any regular refinements
that retain its strict comparisons on the respective sides. -/
theorem signedFlagWall_chambers (x z : Fin n → ℝ)
    (hx : Function.Injective (w x)) (hz : Function.Injective (w z))
    {l : ℕ} (t : Fin l ↪o ℝ)
    (ht : ∀ u : ℝ, (∃ i, t i = u) ↔ u ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ p q : Idx, w x p ≠ w x q ∧
        w ((1 - u) • x + u • z) p = w ((1 - u) • x + u • z) q) :
    let row (u : ℝ) := (1 - u) • x + u • z
    ∃ a : Fin (l + 1) → ℝ,
      (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1 ∧ Function.Injective (w (row (a i)))) ∧
      (∀ p q, w (row (a 0)) p < w (row (a 0)) q ↔ w x p < w x q) ∧
      (∀ p q, w (row (a (Fin.last l))) p < w (row (a (Fin.last l))) q ↔ w z p < w z q) ∧
      ∀ i : Fin l, a i.castSucc < t i ∧ t i < a i.succ ∧
        (∀ p q, w (row (t i)) p < w (row (t i)) q →
          w (row (a i.castSucc)) p < w (row (a i.castSucc)) q ∧
          w (row (a i.succ)) p < w (row (a i.succ)) q) := by
  intro row
  let lo (i : Fin (l + 1)) : ℝ := if h : 0 < i.val then t ⟨i.val - 1, by omega⟩ else 0
  let hi (i : Fin (l + 1)) : ℝ := if h : i.val < l then t ⟨i.val, h⟩ else 1
  have ht01 (i : Fin l) : t i ∈ Set.Ioo (0 : ℝ) 1 := ((ht _).mp ⟨i, rfl⟩).1
  have hlo (i : Fin (l + 1)) : 0 ≤ lo i := by
    unfold lo
    split
    · exact (ht01 _).1.le
    · exact le_rfl
  have hhi (i : Fin (l + 1)) : hi i ≤ 1 := by
    unfold hi
    split
    · exact (ht01 _).2.le
    · exact le_rfl
  have hlt (i : Fin (l + 1)) : lo i < hi i := by
    unfold lo hi
    split <;> split
    · apply t.strictMono
      change i.val - 1 < i.val
      omega
    · exact (ht01 _).2
    · exact (ht01 _).1
    · norm_num
  have hloSucc (i : Fin l) : lo i.succ = t i := by
    have hpos : 0 < i.succ.val := Nat.succ_pos i.val
    unfold lo
    rw [dif_pos hpos] <;> exact congrArg t (Fin.ext (by simp))
  have hhiCast (i : Fin l) : hi i.castSucc = t i := by
    have hlt : i.castSucc.val < l := i.isLt
    unfold hi
    rw [dif_pos hlt]
    exact congrArg t (Fin.ext (Fin.val_castSucc i))
  have hnone (i : Fin (l + 1)) (u : ℝ) (hu : lo i < u) (hu' : u < hi i) :
      Function.Injective (w (row u)) := by
    intro p q hpq
    by_contra hp
    obtain ⟨j, hj⟩ := (ht u).mpr
      ⟨⟨(hlo i).trans_lt hu, hu'.trans_le (hhi i)⟩, p, q, hx.ne hp, hpq⟩
    by_cases h : j.val < i.val
    · have hpos : 0 < i.val := by omega
      have hle : t j ≤ lo i := by
        unfold lo
        rw [dif_pos hpos]
        apply t.monotone
        change j.val ≤ i.val - 1
        omega
      exact (not_lt_of_ge hle) (hj.symm ▸ hu)
    · have hlt' : i.val < l := by omega
      have hle : hi i ≤ t j := by
        unfold hi
        rw [dif_pos hlt']
        apply t.monotone
        exact Nat.le_of_not_gt h
      exact (not_lt_of_ge hle) (hj.symm ▸ hu')
  let a (i : Fin (l + 1)) := (lo i + hi i) / 2
  have ha₁ (i : Fin (l + 1)) : lo i < a i := by dsimp [a]; linarith [hlt i]
  have ha₂ (i : Fin (l + 1)) : a i < hi i := by dsimp [a]; linarith [hlt i]
  have ha01 (i : Fin (l + 1)) : a i ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(hlo i).trans_lt (ha₁ i), (ha₂ i).trans_le (hhi i)⟩
  have hrow₀ : row 0 = x := by simp [row]
  have hrow₁ : row 1 = z := by simp [row]
  refine ⟨a, fun i ↦ ⟨ha01 i, hnone i _ (ha₁ i) (ha₂ i)⟩, ?_, ?_, ?_⟩
  · intro p q
    by_cases hpq : p = q
    · subst q; simp
    have hh := signedFlag_lt_iff_of_no_collision x z p q (ha01 0).1.le (by
      intro b hb
      by_cases h : b = 0
      · subst b
        change w (row 0) p ≠ w (row 0) q
        rw [hrow₀]
        exact hx.ne hpq
      · have hb' : lo 0 < b := by simpa [lo] using lt_of_le_of_ne hb.1 (Ne.symm h)
        exact (hnone 0 b hb' (hb.2.trans_lt (ha₂ 0))).ne hpq)
    change w (row 0) p < w (row 0) q ↔ w (row (a 0)) p < w (row (a 0)) q at hh
    rw [hrow₀] at hh
    exact hh.symm
  · intro p q
    by_cases hpq : p = q
    · subst q; simp
    have hh := signedFlag_lt_iff_of_no_collision x z p q (ha01 (Fin.last l)).2.le (by
      intro b hb
      by_cases h : b = 1
      · subst b
        change w (row 1) p ≠ w (row 1) q
        rw [hrow₁]
        exact hz.ne hpq
      · have hb' : b < hi (Fin.last l) := by
          simpa [hi] using lt_of_le_of_ne hb.2 h
        exact (hnone (Fin.last l) b ((ha₁ _).trans_le hb.1) hb').ne hpq)
    change w (row (a (Fin.last l))) p < w (row (a (Fin.last l))) q ↔
      w (row 1) p < w (row 1) q at hh
    rw [hrow₁] at hh
    exact hh
  · intro i
    have hleft : a i.castSucc < t i := hhiCast i ▸ ha₂ i.castSucc
    have hright : t i < a i.succ := hloSucc i ▸ ha₁ i.succ
    refine ⟨hleft, hright, fun p q hpq ↦ ?_⟩
    have hne : p ≠ q := fun he ↦ (ne_of_lt hpq) (congrArg (w (row (t i))) he)
    constructor
    · apply (signedFlag_lt_iff_of_no_collision x z p q hleft.le ?_).mpr hpq
      intro b hb
      by_cases he : b = t i
      · subst b; exact ne_of_lt hpq
      · have hbi : b < hi i.castSucc := hhiCast i ▸ lt_of_le_of_ne hb.2 he
        exact (hnone i.castSucc b ((ha₁ _).trans_le hb.1) hbi).ne hne
    · apply (signedFlag_lt_iff_of_no_collision x z p q hright.le ?_).mp hpq
      intro b hb
      by_cases he : b = t i
      · subst b; exact ne_of_lt hpq
      · have hbi : lo i.succ < b := hloSucc i ▸ lt_of_le_of_ne hb.1 (Ne.symm he)
        exact (hnone i.succ b hbi (hb.2.trans_lt (ha₂ _))).ne hne

/-- At a wall with a single unsigned support, the signed equality
class of either of the crossing coordinates consists of precisely
the two crossing coordinates. For two distinct unsigned axes their
common signed grade is nonzero. -/
theorem signedFlagWall_collision_class (x : Fin n → ℝ) (p q : Idx) (hpq : p ≠ q)
    (hpqEq : w x p = w x q)
    (hs : ∀ a b : Idx, a ≠ b → w x a = w x b →
      ∀ k, (k = ax p ∨ k = ax q) ↔ (k = ax a ∨ k = ax b)) :
    (∀ z : Idx, w x z = w x p ↔ z = p ∨ z = q) ∧
      (ax p ≠ ax q → w x p ≠ 0) := by
  have hsign (a b : Idx) (h : ax a = ax b) : a = b ∨ a = b.swap := by
    cases a <;> cases b <;> simpa using h
  have hswap (a : Idx) : w x a.swap = -w x a := by
    cases a <;> simp [OrdinaryInduction.splitDiagonalWeights]
  have hneSwap (a : Idx) : a ≠ a.swap := by cases a <;> simp
  have hnonzero (h : ax p ≠ ax q) : w x p ≠ 0 := by
    intro hp
    have he : w x p = w x p.swap := by simp [hswap, hp]
    rcases (hs p p.swap (hneSwap p) he (ax q)).mp (Or.inr rfl) with hq | hq
    · exact h hq.symm
    · have hAxis (a : Idx) : ax a.swap = ax a := by cases a <;> rfl
      exact h ((hq.trans (hAxis p)).symm)
  refine ⟨fun z ↦ ⟨fun hz ↦ ?_, ?_⟩, hnonzero⟩
  · by_cases hz₀ : z = p
    · exact Or.inl hz₀
    have hax := (hs z p hz₀ hz (ax z)).mpr (Or.inl rfl)
    by_cases hh : ax p = ax q
    · have hq : q = p.swap := (hsign q p hh.symm).resolve_left hpq.symm
      have hz' : ax z = ax p := hax.elim id (fun e ↦ e.trans hh.symm)
      exact Or.inr (((hsign z p hz').resolve_left hz₀).trans hq.symm)
    · have hp := hnonzero hh
      rcases hax with hax | hax
      · have he := (hsign z p hax).resolve_left hz₀
        rw [he, hswap] at hz
        exact False.elim (hp (by linarith))
      · rcases hsign z q hax with he | he
        · exact Or.inr he
        · rw [he, hswap, ← hpqEq] at hz
          exact False.elim (hp (by linarith))
  · rintro (rfl | rfl)
    · rfl
    · exact hpqEq.symm

/-- If a signed grade is obtained on exactly two blocks, its axes
are the disjoint union of the axes of those blocks. -/
def signedFlagWall_fibreEquiv {I : Type} (x : Fin n → ℝ) (a : ℝ) (axis : Idx → I)
    (p q : I) (hpq : p ≠ q)
    (h : ∀ k, w x k = a ↔ axis k = p ∨ axis k = q) :
    ({k // axis k = p} ⊕ {k // axis k = q}) ≃ {k // w x k = a} := by
  let l (k : {k // axis k = p}) : {k // w x k = a} :=
    ⟨k.val, (h k.val).mpr (Or.inl k.property)⟩
  let r (k : {k // axis k = q}) : {k // w x k = a} :=
    ⟨k.val, (h k.val).mpr (Or.inr k.property)⟩
  refine Equiv.ofBijective (Sum.elim l r) ⟨?_, ?_⟩
  · rintro (i | i) (j | j) he
    · have he' := congrArg (fun k : {k // w x k = a} ↦ k.val) he
      exact congrArg Sum.inl (Subtype.ext he')
    · have he' : i.val = j.val := congrArg Subtype.val he
      exact False.elim (hpq (i.property.symm.trans ((congrArg axis he').trans j.property)))
    · have he' : i.val = j.val := congrArg Subtype.val he
      exact False.elim (hpq (j.property.symm.trans ((congrArg axis he'.symm).trans i.property)))
    · have he' := congrArg (fun k : {k // w x k = a} ↦ k.val) he
      exact congrArg Sum.inr (Subtype.ext he')
  · intro k
    rcases (h k.val).mp k.property with hk | hk
    · exact ⟨.inl ⟨k.val, hk⟩, Subtype.ext rfl⟩
    · exact ⟨.inr ⟨k.val, hk⟩, Subtype.ext rfl⟩

/-- Refinements on the same side of one wall define the same signed
order if both retain every strict comparison of the wall flag. -/
theorem signedFlagWall_same_side_order (x z : Fin n → ℝ)
    {t u v : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hside : (u < t ∧ v < t) ∨ (t < u ∧ t < v)) :
    let row (b : ℝ) := (1 - b) • x + b • z
    (∀ p q, w (row t) p < w (row t) q →
      w (row u) p < w (row u) q ∧ w (row v) p < w (row v) q) →
    ∀ p q, w (row u) p < w (row u) q ↔ w (row v) p < w (row v) q := by
  intro row hkeep p q
  rcases lt_trichotomy (w (row t) p) (w (row t) q) with hpq | hpq | hpq
  · exact iff_of_true (hkeep p q hpq).1 (hkeep p q hpq).2
  · rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (signedFlagWall_order_on_both_sides x z p q ht hu ht.2 hpq).1.trans
        (signedFlagWall_order_on_both_sides x z p q ht hv ht.2 hpq).1.symm
    · exact (signedFlagWall_order_on_both_sides x z p q ht ht.1 hu hpq).2.trans
        (signedFlagWall_order_on_both_sides x z p q ht ht.1 hv hpq).2.symm
  · exact iff_of_false (not_lt_of_gt (hkeep q p hpq).1) (not_lt_of_gt (hkeep q p hpq).2)

/-- A wall has regular signed refinements on both sides. Every strict
comparison at the wall is retained by both nearby flags. -/
theorem signedFlagWall_exists_refinements (x z : Fin n → ℝ) (t : ℝ)
    (hx : Function.Injective (w x)) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let row (s : ℝ) := (1 - s) • x + s • z
    ∃ u v : ℝ, 0 < u ∧ u < t ∧ t < v ∧ v < 1 ∧
      Function.Injective (w (row u)) ∧ Function.Injective (w (row v)) ∧
      ∀ p q, w (row t) p < w (row t) q →
        w (row u) p < w (row u) q ∧ w (row v) p < w (row v) q := by
  intro row
  have hrow : Continuous row := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  have hcont (p : Idx) : Continuous fun s ↦ w (row s) p := by
    rcases p with i | i
    · exact (continuous_apply i).comp hrow
    · exact ((continuous_apply i).comp hrow).neg
  have hstrict : ∀ᶠ s in 𝓝 t, ∀ p q, w (row t) p < w (row t) q → w (row s) p < w (row s) q := by
    apply Filter.eventually_all.mpr
    intro p
    apply Filter.eventually_all.mpr
    intro q
    by_cases hp : w (row t) p < w (row t) q
    · have hnear : ∀ᶠ s in 𝓝 t, w (row s) p < w (row s) q :=
        (isOpen_lt (hcont p) (hcont q)).mem_nhds hp
      exact hnear.mono (fun _ h _ ↦ h)
    · exact Filter.Eventually.of_forall (fun _ h ↦ (hp h).elim)
  have hregular (s : ℝ) (hs : s ≠ t) (hkeep : ∀ p q,
      w (row t) p < w (row t) q → w (row s) p < w (row s) q) : Function.Injective (w (row s)) := by
    intro p q hpq
    by_contra hne
    have he : w (row t) p = w (row t) q := by
      exact le_antisymm (le_of_not_gt (fun hh ↦ (ne_of_gt (hkeep q p hh)) hpq))
        (le_of_not_gt (fun hh ↦ (ne_of_lt (hkeep p q hh)) hpq))
    let F := signedAxisWall p q
    have hF : F x ≠ 0 := by rw [signedAxisWall_apply]; exact sub_ne_zero.mpr (hx.ne hne)
    have hf (a : ℝ) : F (row a) = (1 - a) * F x + a * F z := by
      change F ((1 - a) • x + a • z) = _
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h₁ : (1 - t) * F x + t * F z = 0 := by
      rw [← hf, signedAxisWall_apply, he, sub_self]
    have h₂ : (1 - s) * F x + s * F z = 0 := by
      rw [← hf, signedAxisWall_apply, hpq, sub_self]
    have h₃ : (s - t) * (F z - F x) = 0 := by linear_combination h₂ - h₁
    have hz : F z = F x := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hs))
    exact hF (by rw [hz] at h₁; linarith)
  have hmem : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
  have hleft : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (0 : ℝ) 1 ∧ s < t ∧
      ∀ p q, w (row t) p < w (row t) q → w (row s) p < w (row s) q := by
    have hside : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    exact (hmem.filter_mono nhdsWithin_le_nhds).and
      (hside.and (hstrict.filter_mono nhdsWithin_le_nhds))
  have hright : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo (0 : ℝ) 1 ∧ t < s ∧
      ∀ p q, w (row t) p < w (row t) q → w (row s) p < w (row s) q := by
    have hside : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    exact (hmem.filter_mono nhdsWithin_le_nhds).and
      (hside.and (hstrict.filter_mono nhdsWithin_le_nhds))
  obtain ⟨u, hu, hut, hU⟩ := hleft.exists
  obtain ⟨v, hv, htv, hV⟩ := hright.exists
  exact ⟨u, v, hu.1, hut, htv, hv.2, hregular u (ne_of_lt hut) hU,
    hregular v (ne_of_gt htv) hV, fun p q h ↦ ⟨hU p q h, hV p q h⟩⟩

private theorem signedAxisWall_support (p q : Idx) (hpq : p ≠ q) (k : Fin n) :
    signedAxisWall p q (Pi.single k 1) ≠ 0 ↔ k = ax p ∨ k = ax q := by
  rcases p with i | i <;> rcases q with j | j <;>
    by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp_all [signedAxisWall, signedAxisEvaluation, Pi.single_apply, eq_comm] <;> norm_num

/-- For the line-only split flag, each crossing is confined to one
ordinary axis or to two ordinary axes. The signed pairs on the negative
partners may describe the same wall. -/
theorem exists_fineSplitFlag_endpoint_with_single_wall
    (x y : Fin n → ℝ) (hx : Function.Injective (w x)) (hy : Function.Injective (w y)) :
    ∃ z : Fin n → ℝ, (∀ p q, w z p < w z q ↔ w y p < w y q) ∧
      ∀ (t : ℝ) (p q a b : Idx), p ≠ q → a ≠ b →
        let v := (1 - t) • x + t • z
        w v p = w v q → w v a = w v b →
        ∀ k, (k = ax p ∨ k = ax q) ↔ (k = ax a ∨ k = ax b) := by
  let I := {p : Idx × Idx // p.1 ≠ p.2}
  let F (p : I) := signedAxisWall p.val.1 p.val.2
  have hF (p : I) : Continuous (F p) := by
    rcases p with ⟨⟨i | i, j | j⟩, h⟩ <;>
      simp only [F, signedAxisWall, signedAxisEvaluation, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.proj_apply] <;> fun_prop
  have hne (a : Fin n → ℝ) (ha : Function.Injective (w a)) (p : I) : F p a ≠ 0 := by
    rw [show F p a = w a p.val.1 - w a p.val.2 from signedAxisWall_apply _ _ _]
    exact sub_ne_zero.mpr (ha.ne p.property)
  obtain ⟨z, hz, hwall⟩ := exists_splitFlag_endpoint_for_signed_roots F hF x y (hne x hx) (hne y hy)
  refine ⟨z, ?_, ?_⟩
  · intro p q
    by_cases hpq : p = q
    · simp [hpq]
    · have hs := hz ⟨(p, q), hpq⟩
      change 0 < signedAxisWall p q z * signedAxisWall p q y at hs
      rw [signedAxisWall_apply, signedAxisWall_apply] at hs
      rcases mul_pos_iff.mp hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact iff_of_false (not_lt_of_ge (le_of_lt (sub_pos.mp h₁)))
          (not_lt_of_ge (le_of_lt (sub_pos.mp h₂)))
      · exact iff_of_true (sub_neg.mp h₁) (sub_neg.mp h₂)
  · intro t p q a b hpq hab v hp ha k
    let j : I := ⟨(p, q), hpq⟩
    let j' : I := ⟨(a, b), hab⟩
    have h : (F j x)⁻¹ • F j = (F j' x)⁻¹ • F j' := by
      by_contra hh
      apply hwall j j' hh t
      · change signedAxisWall p q v = 0
        rwa [signedAxisWall_apply, sub_eq_zero]
      · change signedAxisWall a b v = 0
        rwa [signedAxisWall_apply, sub_eq_zero]
    have he := LinearMap.congr_fun h (Pi.single k 1)
    change (F j x)⁻¹ * signedAxisWall p q (Pi.single k 1) =
      (F j' x)⁻¹ * signedAxisWall a b (Pi.single k 1) at he
    rw [← signedAxisWall_support p q hpq, ← signedAxisWall_support a b hab]
    have h₀ : (F j x)⁻¹ ≠ 0 := inv_ne_zero (hne x hx j)
    have h₁ : (F j' x)⁻¹ ≠ 0 := inv_ne_zero (hne x hx j')
    calc
      signedAxisWall p q (Pi.single k 1) ≠ 0 ↔
          (F j x)⁻¹ * signedAxisWall p q (Pi.single k 1) ≠ 0 := (mul_ne_zero_iff_left h₀).symm
      _ ↔ (F j' x)⁻¹ * signedAxisWall a b (Pi.single k 1) ≠ 0 := by rw [he]
      _ ↔ signedAxisWall a b (Pi.single k 1) ≠ 0 := mul_ne_zero_iff_left h₁

/-- Reversing the sign of a signed split axis. -/
def oppositeSignedSplitAxis : Idx → Idx
  | .inl i => .inr i
  | .inr i => .inl i

local notation "opp" => oppositeSignedSplitAxis

private theorem signedAxis_same_axis {p q : Idx} :
    ax p = ax q ↔ p = q ∨ p = opp q := by
  cases p <;> cases q <;> simp [oppositeSignedSplitAxis]

private theorem signedAxis_opposite_ne (p : Idx) : p ≠ opp p := by
  cases p <;> simp [oppositeSignedSplitAxis]

private theorem signedAxis_opposite_weight (a : Fin n → ℝ) (p : Idx) :
    w a (opp p) = -w a p := by
  cases p <;> simp [oppositeSignedSplitAxis, OrdinaryInduction.splitDiagonalWeights]

private theorem signedAxis_opposite_axis (p : Idx) : ax (opp p) = ax p := by
  cases p <;> rfl

private theorem signedAxis_abs_weight (c : Fin n → ℝ) (p : Idx) :
    |w c p| = |c (ax p)| := by
  cases p <;> simp [OrdinaryInduction.splitDiagonalWeights]

/-- With a single collision support, the zero block and the repeated
absolute grades are completely determined by the two colliding signed
axes. These are the indices of the compact wall factors. -/
theorem signedFlagWall_absolute_blocks {c : Fin n → ℝ} {p q : Idx}
    (hpq : p ≠ q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k, (k = ax p ∨ k = ax q) ↔ (k = ax u ∨ k = ax v)) :
    (∀ k, c k = 0 ↔ ax p = ax q ∧ k = ax p) ∧
      ∀ i j, |c i| = |c j| ↔ i = j ∨ (i = ax p ∧ j = ax q) ∨ (i = ax q ∧ j = ax p) := by
  have haxis : |c (ax p)| = |c (ax q)| := by
    rw [← signedAxis_abs_weight c p, ← signedAxis_abs_weight c q, hc]
  constructor
  · intro k
    constructor
    · intro hk
      have hcollision : w c (.inl k) = w c (.inr k) := by
        change c k = -c k
        rw [hk, neg_zero]
      have h := hs (.inl k) (.inr k) (by simp) hcollision
      have hp : ax p = k := by simpa using (h (ax p)).mp (Or.inl rfl)
      have hq : ax q = k := by simpa using (h (ax q)).mp (Or.inr rfl)
      exact ⟨hp.trans hq.symm, hp.symm⟩
    · rintro ⟨he, rfl⟩
      have hq : q = opp p := (signedAxis_same_axis.mp he.symm).resolve_left hpq.symm
      rw [hq, signedAxis_opposite_weight] at hc
      have hz : w c p = 0 := by linarith
      exact abs_eq_zero.mp ((signedAxis_abs_weight c p).symm.trans (by rw [hz, abs_zero]))
  · intro i j
    constructor
    · intro he
      by_cases hij : i = j
      · exact Or.inl hij
      have hsupport : ∀ k, (k = ax p ∨ k = ax q) ↔ (k = i ∨ k = j) := by
        rcases abs_eq_abs.mp he with h | h
        · exact hs (.inl i) (.inl j) (fun e ↦ hij (Sum.inl.inj e)) h
        · exact hs (.inl i) (.inr j) (by simp) h
      have hi := (hsupport i).mpr (Or.inl rfl)
      have hj := (hsupport j).mpr (Or.inr rfl)
      rcases hi with hip | hiq <;> rcases hj with hjp | hjq
      · exact (hij (hip.trans hjp.symm)).elim
      · exact Or.inr (Or.inl ⟨hip, hjq⟩)
      · exact Or.inr (Or.inr ⟨hiq, hjp⟩)
      · exact (hij (hiq.trans hjq.symm)).elim
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact haxis
      · exact haxis.symm

/-- Every absolute-grade fiber of a single line-only wall has at most
two axes. -/
theorem signedFlagWall_absolute_fiber_card_le_two {c : Fin n → ℝ} {p q : Idx}
    (hpq : p ≠ q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k, (k = ax p ∨ k = ax q) ↔ (k = ax u ∨ k = ax v))
    (t : ℝ) [Fintype {i : Fin n // |c i| = t}] :
    Fintype.card {i : Fin n // |c i| = t} ≤ 2 := by
  classical
  let F := {i : Fin n // |c i| = t}
  have hAbs := (signedFlagWall_absolute_blocks hpq hc hs).2
  by_cases hn : Nonempty F
  · obtain ⟨i⟩ := hn
    by_cases hi : i.val = ax p ∨ i.val = ax q
    · have hmem (j : F) : j.val = ax p ∨ j.val = ax q := by
        rcases (hAbs j.val i.val).mp (j.property.trans i.property.symm) with h | h | h
        · exact h.symm ▸ hi
        · exact Or.inl h.1
        · exact Or.inr h.1
      have hmap : Function.Injective (fun j : F ↦ decide (j.val = ax p)) := by
        intro u v h
        rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
        · exact Subtype.ext (hu.trans hv.symm)
        · have he : v.val = ax p := by simpa [hu] using h.symm
          exact Subtype.ext (hu.trans he.symm)
        · have he : u.val = ax p := by simpa [hv] using h
          exact Subtype.ext (he.trans hv.symm)
        · exact Subtype.ext (hu.trans hv.symm)
      simpa only [Fintype.card_bool] using Fintype.card_le_of_injective _ hmap
    · have huniq (j : F) : j = i := by
        rcases (hAbs j.val i.val).mp (j.property.trans i.property.symm) with h | h | h
        · exact Subtype.ext h
        · exact (hi (Or.inr h.2)).elim
        · exact (hi (Or.inl h.2)).elim
      exact (Fintype.card_le_one_iff.mpr (fun j k : F ↦
        (huniq j).trans (huniq k).symm)).trans (by decide)
  · letI : IsEmpty F := not_nonempty_iff.mp hn
    simp [F]

/-- At a wall with one support, the ordered collisions in a regular
refinement consist of a root and its negative-half matrix partner.
For an end root the two ordered pairs coincide. -/
theorem signedFlagWall_ordered_collision {c a : Fin n → ℝ} {p q i j : Idx}
    (hpq : w a p < w a q) (hij : w a i < w a j)
    (hwall : w c p = w c q) (hc : w c i = w c j)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k, (k = ax p ∨ k = ax q) ↔ (k = ax u ∨ k = ax v)) :
    (i = p ∧ j = q) ∨ (i = opp q ∧ j = opp p) := by
  have hn : i ≠ j := fun h ↦ (ne_of_lt hij) (congrArg (w a) h)
  have hni := (hs i j hn hc (ax i)).mpr (Or.inl rfl)
  have hnj := (hs i j hn hc (ax j)).mpr (Or.inr rfl)
  have hp := signedAxis_opposite_weight a p
  have hq := signedAxis_opposite_weight a q
  by_cases he : ax p = ax q
  · have he' : q = opp p := ((signedAxis_same_axis).mp he.symm).resolve_left
      (fun h ↦ (ne_of_lt hpq) (congrArg (w a) h.symm))
    have hi : i = p ∨ i = q := by
      rw [← he, or_self] at hni
      simpa only [← he'] using (signedAxis_same_axis.mp hni)
    have hj : j = p ∨ j = q := by
      rw [← he, or_self] at hnj
      simpa only [← he'] using (signedAxis_same_axis.mp hnj)
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact (lt_asymm hpq hij).elim
      | exact (lt_irrefl _ hij).elim
  · have hzero : w c p ≠ 0 := by
      intro hz
      have hpo : w c p = w c (opp p) := by rw [signedAxis_opposite_weight, hz, neg_zero]
      have hh := (hs p (opp p) (signedAxis_opposite_ne p) hpo (ax q)).mp (Or.inr rfl)
      rw [signedAxis_opposite_axis, or_self] at hh
      exact he hh.symm
    have hmix₁ : w c (opp p) ≠ w c q := by
      rw [signedAxis_opposite_weight, ← hwall]
      intro h
      exact hzero (by linarith)
    have hmix₂ : w c p ≠ w c (opp q) := by
      rw [signedAxis_opposite_weight, ← hwall]
      intro h
      exact hzero (by linarith)
    have haxes : (ax i = ax p ∧ ax j = ax q) ∨ (ax i = ax q ∧ ax j = ax p) := by
      rcases hni with hpi | hqi <;> rcases hnj with hpj | hqj
      · have hh := (hs i j hn hc (ax q)).mp (Or.inr rfl)
        rw [hpi, hpj, or_self] at hh
        exact (he hh.symm).elim
      · exact Or.inl ⟨hpi, hqj⟩
      · exact Or.inr ⟨hqi, hpj⟩
      · have hh := (hs i j hn hc (ax p)).mp (Or.inl rfl)
        rw [hqi, hqj, or_self] at hh
        exact (he hh).elim
    rcases haxes with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rcases signedAxis_same_axis.mp hi with rfl | rfl <;>
        rcases signedAxis_same_axis.mp hj with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (hmix₂ hc).elim
      · exact (hmix₁ hc).elim
      · rw [hp, hq] at hij
        exact (lt_asymm hpq (neg_lt_neg_iff.mp hij)).elim
    · rcases signedAxis_same_axis.mp hi with rfl | rfl <;>
        rcases signedAxis_same_axis.mp hj with rfl | rfl
      · exact (lt_asymm hpq hij).elim
      · exact (hmix₁ hc.symm).elim
      · exact (hmix₂ hc.symm).elim
      · exact Or.inr ⟨rfl, rfl⟩

end SignedAxes

end ClassicalFPP.SectionFour
