import ClassicalFPP.SectionFourOrdinaryIntermediateRoots

/-! Projected coroot parameters of the complementary ordinary exchanges. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "ax" i:arg => Sum.elim id id i

private theorem squared_sum_two_axes {r : ℕ} (i j : Fin r) (hne : i ≠ j) (a b : ℤ) :
    (∑ k, (((Pi.single i a + Pi.single j b : Fin r → ℤ) k : ℝ)) ^ 2) =
      (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  classical
  have h (k : Fin r) :
      (((Pi.single i a + Pi.single j b : Fin r → ℤ) k : ℝ)) ^ 2 =
        (if k = i then (a : ℝ) ^ 2 else 0) + (if k = j then (b : ℝ) ^ 2 else 0) := by
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem squared_sum_single_axis {r : ℕ} (i : Fin r) (a : ℤ) :
    (∑ k, (((Pi.single i a : Fin r → ℤ) k : ℤ) : ℝ) ^ 2) = (a : ℝ) ^ 2 := by
  classical
  have h (k : Fin r) :
      (((Pi.single i a : Fin r → ℤ) k : ℤ) : ℝ) ^ 2 = if k = i then (a : ℝ) ^ 2 else 0 := by
    by_cases hk : k = i <;> simp [hk]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The squared coordinate norm of a type-$C$ root is two for distinct
axes and four for the two opposite signs of one axis. -/
theorem integerSymplecticRoot_squared_sum {r : ℕ} (p q : Fin r ⊕ Fin r) (hpq : p ≠ q) :
    (∑ i, ((integerSymplecticRoot p q i : ℤ) : ℝ) ^ 2) =
      if (ax p) = (ax q) then 4 else 2 := by
  classical
  by_cases he : (ax p) = (ax q)
  · rw [if_pos he]
    rcases p with i | i <;> rcases q with j | j <;> change i = j at he <;> subst j
    · exact (hpq rfl).elim
    · have h : integerSymplecticRoot (Sum.inl i) (Sum.inr i) = Pi.single i (2 : ℤ) := by
        funext k
        by_cases hk : k = i <;> simp [integerSymplecticRoot, hk]
      rw [h, squared_sum_single_axis]
      norm_num
    · have h : integerSymplecticRoot (Sum.inr i) (Sum.inl i) = Pi.single i (-2 : ℤ) := by
        funext k
        by_cases hk : k = i <;> simp [integerSymplecticRoot, hk]
      rw [h, squared_sum_single_axis]
      norm_num
    · exact (hpq rfl).elim
  · rw [if_neg he]
    rw [integerSymplecticRoot, squared_sum_two_axes _ _ he]
    cases p <;> cases q <;> norm_num

private theorem signed_cutoff_difference {r : ℕ} (x : Fin r → ℝ) (ℓ h : ℝ)
    (hℓ : 0 ≤ ℓ) (hh : ℓ + 1 < h) (hn : ∀ i, 0 ≤ x i)
    (hgap : ∀ i, x i ≤ ℓ ∨ h ≤ x i) (p q : Fin r ⊕ Fin r)
    (hpq : w (fun i ↦ if h ≤ x i then 1 else 0) q < w (fun i ↦ if h ≤ x i then 1 else 0) p) :
    1 < w x p - w x q ∧ ((ax p) = (ax q) → 2 < w x p - w x q) := by
  classical
  let d (i : Fin r) : ℝ := if h ≤ x i then 1 else 0
  have hd (i : Fin r) : 0 ≤ d i := by dsimp [d]; split <;> norm_num
  have hl (i : Fin r) (hi : ¬ h ≤ x i) : x i ≤ ℓ := (hgap i).resolve_right hi
  have hh' : 1 < h := by linarith
  change w d q < w d p at hpq
  rcases p with p | p <;> rcases q with q | q
  · change d q < d p at hpq
    have hp : h ≤ x p := by
      by_contra! hp
      have hzero : d p = 0 := if_neg (not_le_of_gt hp)
      linarith [hd q]
    have hq : ¬ h ≤ x q := by
      intro hq
      simp [d, hp, hq] at hpq
    change 1 < x p - x q ∧ (p = q → 2 < x p - x q)
    refine ⟨by linarith [hl q hq], fun e ↦ (hq (e ▸ hp)).elim⟩
  · change -d q < d p at hpq
    have hor : h ≤ x p ∨ h ≤ x q := by
      by_contra! hno
      simp [d, not_le_of_gt hno.1, not_le_of_gt hno.2] at hpq
    change 1 < x p - (-x q) ∧ (p = q → 2 < x p - (-x q))
    constructor
    · rcases hor with hp | hq <;> linarith [hn p, hn q]
    · rintro rfl
      have hp := hor.elim id id
      linarith
  · change d q < -d p at hpq
    exfalso
    linarith [hd p, hd q]
  · change -d q < -d p at hpq
    have hq : h ≤ x q := by
      by_contra! hq
      have hzero : d q = 0 := if_neg (not_le_of_gt hq)
      linarith [hd p]
    have hp : ¬ h ≤ x p := by
      intro hp
      simp [d, hp, hq] at hpq
    change 1 < -x p - (-x q) ∧ (p = q → 2 < -x p - (-x q))
    refine ⟨by linarith [hl p hp], fun e ↦ (hp (e.symm ▸ hq)).elim⟩

/-- The initial gap remains a gap after a nonnegative common shift
above the cutoff. A strict comparison in the signed moving grading
therefore gives the indicated estimates on the entire signed ray. -/
theorem signed_cutoff_ray_difference {r : ℕ} (x : Fin r → ℝ) (ℓ h v : ℝ)
    (hℓ : 0 ≤ ℓ) (hh : ℓ + 1 < h) (hv : 0 ≤ v) (hn : ∀ i, 0 ≤ x i)
    (hgap : ∀ i, x i ≤ ℓ ∨ h ≤ x i) (p q : Fin r ⊕ Fin r) :
    let d : Fin r → ℝ := fun i ↦ if h ≤ x i then 1 else 0
    let y : Fin r → ℝ := fun i ↦ x i + v * d i
    w d q < w d p → 1 < w y p - w y q ∧ ((ax p) = (ax q) → 2 < w y p - w y q) := by
  intro d y hpq
  have hh' (i : Fin r) : h ≤ y i ↔ h ≤ x i := by
    by_cases hi : h ≤ x i
    · have hy : y i = x i + v := by simp [y, d, hi]
      rw [hy]
      exact iff_of_true (by linarith) hi
    · have hy : y i = x i := by simp [y, d, hi]
      rw [hy]
  have hd : (fun i ↦ if h ≤ y i then (1 : ℝ) else 0) = d :=
    funext fun i ↦ if_congr (hh' i) rfl rfl
  have hy₀ (i : Fin r) : 0 ≤ y i := by
    dsimp [y, d]
    split_ifs <;> simp only [mul_one, mul_zero, add_zero] <;> linarith [hn i]
  have hygap (i : Fin r) : y i ≤ ℓ ∨ h ≤ y i := by
    by_cases hi : h ≤ x i
    · exact Or.inr ((hh' i).mpr hi)
    · exact Or.inl (by simpa [y, d, hi] using (hgap i).resolve_right hi)
  exact signed_cutoff_difference y ℓ h hℓ hh hy₀ hygap p q (hd.symm ▸ hpq)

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
local notation "xCartan" x => (Subtype.mk ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
  (centralRealSplit_mem_commonCartan s hs x) : hC)

private theorem nativeSignedDiagonal_ofReal_re (x : Fin r → ℝ) (p : Fin r ⊕ Fin r) :
    (nativeSignedDiagonal (fun i ↦ (x i : ℂ)) p).re = w x p := by
  cases p <;> simp [nativeSignedDiagonal, OrdinaryInduction.splitDiagonalWeights]

/-- Every projected coroot parameter in a positive moving direction
exceeds one along the deformation, once the actual inducing exponents
satisfy the prescribed gap and the discrete planes are below the cutoff.
This includes the long roots with the coroot normalization of the end. -/
theorem centralOrdinaryProjectedCoroot_gt_one_of_moving_grade
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hh : ℓ + 1 < h)
    (hn : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hgap : ∀ q, centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q ≤ ℓ ∨
      h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q < h)
    (β : (hC).root) (t : ℝ) (ht : 0 ≤ t) :
    let E := (Finset.univ : Finset Line).filter
      (fun q ↦ h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val)
    let d := centralMovingLineSplitFunctions hs E
    let ν' := ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
    0 < (β.1 (xCartan d)).re → 1 < (ν' (J.splitProjection (IsKilling.coroot β.1).val)).re := by
  intro E d ν' hβ
  let x := centralOrdinaryParameterRow hs hpos η hη hlen hform J ν
  let x' := centralOrdinaryParameterRow hs hpos η hη hlen hform J ν'
  let u := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν
  have hx (i : Fin r) : x i = u (centralSplitAxis s hs i) :=
    congrFun (centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J ν) i
  have hd : d.val = fun i ↦ if h ≤ x i then 1 else 0 := by
    simpa only [hx] using centralMovingLineSplitFunctions_eq_cutoff_of_plane_bound hs u h hplane
  have hx' (i : Fin r) : x' i = x i + t * d.val i := by
    change centralOrdinaryParameterRow hs hpos η hη hlen hform J
      (ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E) i = _
    rw [centralOrdinaryParameterRow_add_movingLineDirection hs hpos η hη hlen hform J, Complex.ofReal_re]
  have hn' (i : Fin r) : 0 ≤ x' i := by
    have hxi : 0 ≤ x i := hx i ▸ hn (centralSplitAxis s hs i)
    rw [hx', hd]
    change 0 ≤ x i + t * (if h ≤ x i then 1 else 0)
    split <;> linarith
  have hgap' (i : Fin r) : x' i ≤ ℓ ∨ h ≤ x' i := by
    have hxi : x i ≤ ℓ ∨ h ≤ x i := hx i ▸ hgap (centralSplitAxis s hs i)
    rw [hx', hd]
    change x i + t * (if h ≤ x i then 1 else 0) ≤ ℓ ∨
      h ≤ x i + t * (if h ≤ x i then 1 else 0)
    split_ifs with hhigh
    · exact Or.inr (by linarith)
    · exact Or.inl (by simpa using hxi.resolve_right hhigh)
  have hd' : d.val = fun i ↦ if h ≤ x' i then 1 else 0 := by
    funext i
    rw [hx', hd]
    by_cases hi : h ≤ x i
    · simp [hi, show h ≤ x i + t by linarith]
    · simp [hi]
  obtain ⟨uβ, huβ, hb⟩ := centralCommon_root_integerWord s hs β
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp huβ
  let v := integerSymplecticRoot p q
  have hne : p ≠ q := (Finset.mem_offDiag.mp hpq).2.2
  have hgrade : w d.val q < w d.val p := by
    have he (i : Fin r ⊕ Fin r) : (nativeSignedDiagonal (z (xCartan d)) i).re = w d.val i := by
      rw [show z (xCartan d) = (fun k ↦ (d.val k : ℂ)) from
        funext (centralCommonCartanCoordinates_of_realSplit hs d)]
      exact nativeSignedDiagonal_ofReal_re d.val i
    have hb' := congrArg Complex.re ((hb (xCartan d)).trans (integerCoordinateFunctional_root z p q (xCartan d)))
    rw [Complex.sub_re, he, he] at hb'
    exact sub_pos.mp (hb' ▸ hβ)
  have hgrade' : w (fun i ↦ if h ≤ x' i then 1 else 0) q < w (fun i ↦ if h ≤ x' i then 1 else 0) p :=
    hd' ▸ hgrade
  obtain ⟨hshort, hlong⟩ := signed_cutoff_difference x' ℓ h hℓ hh hn' hgap' p q hgrade'
  have hv : (∑ i, (v i : ℝ) * x' i) = w x' p - w x' q := by
    have h := congrArg Complex.re
      (integerCoordinateFunctional_root z p q ((z).symm (fun i ↦ (x' i : ℂ))))
    simpa only [integerCoordinateFunctional_apply, LinearEquiv.apply_symm_apply, Complex.re_sum,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, nativeSignedDiagonal_ofReal_re] using h
  have he : (ν' (J.splitProjection (IsKilling.coroot β.1).val)).re =
      (2 / (if (ax p) = (ax q) then 4 else 2 : ℝ)) * (w x' p - w x' q) := by
    calc
      _ = (2 / ∑ i, (v i : ℝ) ^ 2) * ∑ i, (v i : ℝ) * x' i :=
        (centralOrdinaryProjectedCoroot_eq_word hs hpos η hη hlen hform J β v hb).2 ν'
      _ = _ := by rw [integerSymplecticRoot_squared_sum p q hne, hv]
  rw [he]
  by_cases hsame : (ax p) = (ax q)
  · rw [if_pos hsame]
    linarith [hlong hsame]
  · rw [if_neg hsame, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    exact hshort


/-- Along the nonnegative deformation ray, the prescribed parameter row
keeps the order of its signed entries, including all equality walls. -/
theorem centralOrdinary_signed_order_along_moving_ray
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (ν : Module.Dual ℂ (G).splitSpace) (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t)
    (hn : ∀ q, 0 ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q)
    (hplane : ∀ q : Fin (r - s), q.val < s →
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q < h) :
    let u := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν
    let E := (Finset.univ : Finset Line).filter (fun q ↦ h ≤ u q.val)
    let ν' := ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
    let x := centralOrdinaryParameterRow hs hpos η hη hlen hform J ν
    let x' := centralOrdinaryParameterRow hs hpos η hη hlen hform J ν'
    ∀ p q : Fin r ⊕ Fin r, w x' p < w x' q ↔ w x p < w x q := by
  intro u E ν' x x' p q
  let f (a : ℝ) := a + t * (if h ≤ a then 1 else if a ≤ -h then -1 else 0)
  have hf : StrictMono f := by
    intro a b hab
    dsimp only [f]
    split_ifs <;> linarith
  have hx (i : Fin r) : x i = u (centralSplitAxis s hs i) :=
    congrFun (centralOrdinaryParameterRow_eq_factorExponent hs hpos η hη hlen hform J ν) i
  have hd : (centralMovingLineSplitFunctions hs E).val = fun i ↦ if h ≤ x i then 1 else 0 := by
    simpa only [hx] using centralMovingLineSplitFunctions_eq_cutoff_of_plane_bound hs u h hplane
  have hshift (i : Fin r) : x' i = x i + t * (if h ≤ x i then 1 else 0) := by
    change centralOrdinaryParameterRow hs hpos η hη hlen hform J
      (ν + (t : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E) i = _
    rw [centralOrdinaryParameterRow_add_movingLineDirection hs hpos η hη hlen hform J,
      Complex.ofReal_re, hd]
  have hpoint (k : Fin r ⊕ Fin r) : w x' k = f (w x k) := by
    cases k with
    | inl i =>
      change x' i = f (x i)
      have hi : 0 ≤ x i := hx i ▸ hn (centralSplitAxis s hs i)
      rw [hshift]
      simp only [f, if_neg (show ¬ x i ≤ -h by linarith)]
    | inr i =>
      change -x' i = f (-x i)
      have hi : 0 ≤ x i := hx i ▸ hn (centralSplitAxis s hs i)
      rw [hshift]
      simp only [f, if_neg (show ¬ h ≤ -x i by linarith), neg_le_neg_iff]
      split_ifs <;> ring
  rw [hpoint p, hpoint q, hf.lt_iff_lt]


/-- The initial plane bound and spectral gap put both moving line–plane
parameters strictly above the plane threshold along the whole ray. -/
theorem centralOrdinary_moving_line_plane_parameters
    (ν : Module.Dual ℂ (G).splitSpace) (ℓ h v : ℝ)
    (hgap : ℓ + 1 < h) (hv : 0 ≤ v)
    (i : Line) (k : Fin (r - s)) (hk : k.val < s)
    (hi : h ≤ centralOrdinaryFactorExponent hs hpos η hη hlen hform ν i.val)
    (hplane : |centralOrdinaryFactorExponent hs hpos η hη hlen hform ν k| + 1 / 2 ≤ ℓ) :
    let u := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν
    let E := (Finset.univ : Finset Line).filter (fun j ↦ h ≤ u j.val)
    let ν' := ν + (v : ℂ) • centralMovingLineDirection hs hpos η hη hlen hform E
    let u' := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν'
    3 / 2 < u' i.val - u' k ∧ 3 / 2 < u' i.val + u' k := by
  intro u E ν' u'
  let e : Line ↪ Fin (r - s) := ⟨Subtype.val, Subtype.val_injective⟩
  have hiE : i.val ∈ E.map e :=
    Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hkE : k ∉ E.map e := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    change j.val = k at hj
    exact (not_lt_of_ge j.property) (hj.symm ▸ hk)
  have hi' : u' i.val = u i.val + v := by
    change centralOrdinaryFactorExponent hs hpos η hη hlen hform ν' i.val = _
    rw [centralOrdinaryFactorExponent_add_movingLineDirection, if_pos hiE, Complex.ofReal_re]
  have hk' : u' k = u k := by
    change centralOrdinaryFactorExponent hs hpos η hη hlen hform ν' k = _
    rw [centralOrdinaryFactorExponent_add_movingLineDirection, if_neg hkE, add_zero]
  rw [hi', hk']
  change h ≤ u i.val at hi
  change |u k| + 1 / 2 ≤ ℓ at hplane
  constructor
  · linarith [le_abs_self (u k)]
  · linarith [neg_le_abs (u k)]

end ClassicalFPP.SectionFour
