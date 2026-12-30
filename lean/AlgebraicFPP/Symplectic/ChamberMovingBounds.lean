import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionFiveExchangeSignedDegree
import ClassicalFPP.SectionFiveDeformation
import ClassicalFPP.SplitCompactCentralizer

/-! Strict bounds at the additional exchange and end roots of the deformation. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing


abbrev exchangeThreshold (k l : ℕ) (θ : Weight 2) : ℝ :=
  (exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ) -
    exchangeCasimir (max k l : ℕ) (min k l : ℕ)) / 2

theorem hThresholdDifference (a b c d x : ℝ) (hx : a - b = x)
    (h : (a : ℂ) - b + ((c : ℂ) - d) / 2 = 0) :
    Complex.ofReal ((d - c) / 2) - x = 0 := by
  subst x
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_sub]
  apply sub_eq_zero.mpr
  symm
  simpa only [← neg_div, neg_sub] using eq_neg_of_add_eq_zero_left h

theorem hExchangeAdditional (k l : ℕ) (θ : Weight 2) (hdom : θ 1 ≤ θ 0)
    (hrows : (k = 0 ∧ ((θ 0 = l ∧ θ 1 = 0) ∨ (θ 0 = l + 1 ∧ θ 1 = 1))) ∨
      (k = 1 ∧ ((θ 0 = l ∧ θ 1 = 1) ∨ (θ 0 = l + 1 ∧ θ 1 = 0))))
    (v : ℝ) (hv : (if k = 0 then ((l : ℝ) + 4) / 2 else ((l : ℝ) + 1) / 2) < v) :
    (θ 0 = max k l ∧ θ 1 = min k l) ∨
      (((exchangeThreshold k l θ : ℝ) : ℂ) - v) /
        (exchangeThreshold k l θ + v) ≠ 0 := by
  rcases hrows with ⟨rfl, hrows⟩ | ⟨rfl, hrows⟩
  · rcases hrows with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inl (by simpa only [zero_max, zero_min] using And.intro hA hB)
    · right
      have hκ : exchangeThreshold 0 l θ = ((l : ℝ) + 4) / 2 := by
        simp only [exchangeThreshold, hA, hB, zero_max, zero_min,
          Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        exact (exchange_constants (l : ℝ)).1
      rw [hκ]
      exact (end_scalar (by positivity) (by simpa using hv)).2.2
  · rcases hrows with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hl : 1 ≤ l := by simpa only [hA, hB] using hdom
      exact Or.inl (by simpa only [max_eq_right hl, min_eq_left hl] using And.intro hA hB)
    · by_cases hl : l = 0
      · exact Or.inl (by simpa [hl] using And.intro hA hB)
      · right
        have hl' : 1 ≤ l := by omega
        have hκ : exchangeThreshold 1 l θ = ((l : ℝ) + 1) / 2 := by
          simp only [exchangeThreshold, hA, hB, max_eq_right hl', min_eq_left hl',
            Nat.cast_add, Nat.cast_one, Nat.cast_zero]
          exact (exchange_constants (l : ℝ)).2
        rw [hκ]
        exact (end_scalar (by positivity) (by simpa using hv)).2.2


variable {s m : ℕ} {lam : Weight s} (F : QuaternionicDeformationParameters s m lam)
  (σ : Fin s ⊕ Fin s) (t : Set.Ici (0 : ℝ))
    (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
      (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))

include hDetectingShiftCases in
theorem hMovingOneNegative {i : Fin s} (hi : i ∈ F.moving) (hk : lam i = 1) :
    minusculeShiftDegree σ = -1 := by
  rcases hDetectingShiftCases with h | h
  · exact h.1
  · have hz := h.2 i hi
    omega

include hDetectingShiftCases in
theorem hPositiveMovingZero (hσ : minusculeShiftDegree σ = 1)
    {i : Fin s} (hi : i ∈ F.moving) : lam i = 0 := by
  rcases hDetectingShiftCases with h | h
  · omega
  · exact h.2 i hi

theorem hFixedExchangeBounds {i j : Fin s} (hi : i ∈ F.moving) (hj : j ∉ F.moving) :
    let κ := if lam i = 0 then ((lam j : ℝ) + 4) / 2 else ((lam j : ℝ) + 1) / 2
    κ < F.exponentsAt t.val i - F.exponentsAt t.val j ∧
      κ < F.exponentsAt t.val i + F.exponentsAt t.val j := by
  by_cases hk : lam i = 0
  · simpa only [hk, if_pos] using (F.zero_line_walls t.property hi hk hj).2
  · have hk' : lam i = 1 := by have hd := F.moving_degree i hi; omega
    simpa only [hk, if_false] using
      And.intro (F.one_line_walls t.property hi hk' hj).2.1
        (F.one_line_walls t.property hi hk' hj).2.2.1

include hDetectingShiftCases in
theorem hMovingExchangeSum (hσ : minusculeShiftDegree σ = 1) {i j : Fin s}
    (hi : i ∈ F.moving) (hj : j ∈ F.moving) :
    ((lam j : ℝ) + 4) / 2 < F.exponentsAt t.val i + F.exponentsAt t.val j := by
  have hki := hPositiveMovingZero F σ hDetectingShiftCases hσ hi
  have hkj := hPositiveMovingZero F σ hDetectingShiftCases hσ hj
  simpa only [hkj, Nat.cast_zero, zero_add, show (4 : ℝ) / 2 = 2 by norm_num] using
    F.zero_moving_sum t.property hi hj hki hkj

theorem hMovingOneSum {i j : Fin s} (hi : i ∈ F.moving) (hj : j ∈ F.moving)
    (hki : lam i = 1) (hkj : lam j = 1) :
    ((lam j : ℝ) + 1) / 2 < F.exponentsAt t.val i + F.exponentsAt t.val j := by
  simpa only [hkj, Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
    F.one_moving_sum t.property hi hj hki hkj

include hDetectingShiftCases in
theorem hMovingExchangeRegular {i j : Fin s} (hi : i ∈ F.moving) (hj : j ∈ F.moving)
    (θ : Weight 2) (hdom : θ 1 ≤ θ 0)
    (hrows : (lam i = 0 ∧ ((θ 0 = lam j ∧ θ 1 = 0) ∨ (θ 0 = lam j + 1 ∧ θ 1 = 1))) ∨
      (lam i = 1 ∧ ((θ 0 = lam j ∧ θ 1 = 1) ∨ (θ 0 = lam j + 1 ∧ θ 1 = 0))))
    (hminus : lam i = 0 → minusculeShiftDegree σ = -1 → θ 0 = lam j ∧ θ 1 = 0) :
    (θ 0 = max (lam i) (lam j) ∧ θ 1 = min (lam i) (lam j)) ∨
      (((exchangeThreshold (lam i) (lam j) θ : ℝ) : ℂ) -
          (F.exponentsAt t.val i + F.exponentsAt t.val j)) /
        (exchangeThreshold (lam i) (lam j) θ +
          (F.exponentsAt t.val i + F.exponentsAt t.val j)) ≠ 0 := by
  rw [← Complex.ofReal_add]
  by_cases hk : lam i = 0
  · by_cases hneg : minusculeShiftDegree σ = -1
    · exact Or.inl (by simpa only [hk, zero_max, zero_min] using hminus hk hneg)
    · have hpos : minusculeShiftDegree σ = 1 := by
        rcases hDetectingShiftCases with h | h
        · exact False.elim (hneg h.1)
        · exact h.1
      apply hExchangeAdditional (lam i) (lam j) θ hdom hrows
        (F.exponentsAt t.val i + F.exponentsAt t.val j)
      simpa only [hk, if_pos] using hMovingExchangeSum F σ t hDetectingShiftCases hpos hi hj
  · have hk' : lam i = 1 := by have hd := F.moving_degree i hi; omega
    by_cases hl : lam j = 0
    · left
      rcases hrows with ⟨hzero, _⟩ | ⟨_, hrows⟩
      · exact False.elim (hk hzero)
      · rcases hrows with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · omega
        · simpa [hk', hl] using And.intro hA hB
    · have hl' : lam j = 1 := by have hd := F.moving_degree j hj; omega
      apply hExchangeAdditional (lam i) (lam j) θ hdom hrows
        (F.exponentsAt t.val i + F.exponentsAt t.val j)
      simpa only [hk, if_false] using hMovingOneSum F t hi hj hk' hl'

theorem hEndScalar {i : Fin s} (hi : i ∈ F.moving) :
    let κ := if lam i = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
    ((κ : ℂ) - F.exponentsAt t.val i) / (κ + F.exponentsAt t.val i) ≠ 0 := by
  by_cases hk : lam i = 0
  · simpa only [hk, if_pos] using
      (end_scalar (by positivity) (F.zero_line_end_wall t.property hi hk)).2.2
  · have hk' : lam i = 1 := by have hd := F.moving_degree i hi; omega
    simpa only [hk, if_false] using
      (end_scalar (Nat.cast_nonneg m) (F.one_line_end_wall t.property hi hk')).2.2

abbrev activeDiagonal : Fin s ⊕ Fin s → ℝ := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
  (fun i : Fin s ↦ if i ∈ F.moving then 1 else 0)

theorem hActiveRootCases (p q : Fin s ⊕ Fin s) (hζ : activeDiagonal F p < activeDiagonal F q) :
    (∃ i j, p = Sum.inl i ∧ q = Sum.inl j ∧ i ∉ F.moving ∧ j ∈ F.moving) ∨
      (∃ i j, p = Sum.inr i ∧ q = Sum.inr j ∧ i ∈ F.moving ∧ j ∉ F.moving) ∨
      (∃ i j, p = Sum.inr i ∧ q = Sum.inl j ∧ (i ∈ F.moving ∨ j ∈ F.moving)) := by
  rcases p with i | i <;> rcases q with j | j
  · have h : i ∉ F.moving ∧ j ∈ F.moving := by
      by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        norm_num [activeDiagonal, OrdinaryInduction.splitDiagonalWeights, hi, hj] at hζ <;> simp [hi, hj]
    exact Or.inl ⟨i, j, rfl, rfl, h⟩
  · exfalso
    by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
      norm_num [activeDiagonal, OrdinaryInduction.splitDiagonalWeights, hi, hj] at hζ
  · right
    right
    refine ⟨i, j, rfl, rfl, ?_⟩
    by_contra! h
    simp [activeDiagonal, OrdinaryInduction.splitDiagonalWeights, h.1, h.2] at hζ
  · have h : i ∈ F.moving ∧ j ∉ F.moving := by
      by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        norm_num [activeDiagonal, OrdinaryInduction.splitDiagonalWeights, hi, hj] at hζ <;> simp [hi, hj]
    exact Or.inr (Or.inl ⟨i, j, rfl, rfl, h⟩)

theorem hActiveParameter (p q : Fin s ⊕ Fin s) (hpq : activeDiagonal F p < activeDiagonal F q) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) p ≤
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) q := by
  rcases hActiveRootCases F p q hpq with
    ⟨i, j, rfl, rfl, hi, hj⟩ | ⟨i, j, rfl, rfl, hi, hj⟩ | ⟨i, j, rfl, rfl, _⟩
  · exact (F.moving_above_fixed t.property hj hi).le
  · exact neg_le_neg (F.moving_above_fixed t.property hi hj).le
  · exact (neg_nonpos.mpr (F.exponentsAt_nonnegative t.property i)).trans
      (F.exponentsAt_nonnegative t.property j)

end ClassicalFPP.SectionFive.Chamber
