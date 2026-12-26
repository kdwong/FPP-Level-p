import ClassicalFPP.SectionSixAxisDetection
import ClassicalFPP.SectionSixColumnChange

/-! The connected highest weights of the changed columns. -/

noncomputable section
open Module
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {s u ε δ : ℕ}

/-- Only the last coordinate of an even orthogonal group may change sign. -/
def endSign (δ : ℕ) (negative : Bool) (i : Fin s) : ℤ :=
  if δ = 0 ∧ i.val + 1 = s ∧ negative then -1 else 1

/-- The weight of the defining representation. It is zero in dimension
one and has two possible signs in dimension two. -/
def vectorWeight (u ε : ℕ) (negative : Bool) (i : Fin u) : ℤ :=
  if i.val = 0 then endSign ε negative i else 0

theorem vectorWeight_change {a : ℕ} {α : Weight a} (hα : Antitone α)
    (hε : ε ≤ 1) (hd : 0 < 2 * zeroLength α + ε) (negative : Bool) :
    RaiseTail ε (tailWeight α (SectionFive.zeroLength_le α))
      (vectorWeight (zeroLength α) ε negative) := by
  let lam := tailWeight α (SectionFive.zeroLength_le α)
  have hz : zeroLength lam = zeroLength α := zeroLength_tailWeight hα _ le_rfl
  have he (i : Fin (zeroLength α)) : lam i = 0 := by
    exact (SectionFive.zero_iff_tail (SectionFive.tailWeight_antitone hα _) i).mpr
      (by change zeroLength α - zeroLength lam ≤ i.val; omega)
  by_cases h : zeroLength α = 0
  · exact Or.inr ⟨by omega, hz.trans h, funext fun i ↦ by have := i.isLt; omega⟩
  let i : Fin (zeroLength α) := ⟨0, by omega⟩
  change RaiseTail ε lam _
  refine Or.inl ⟨i, by rw [hz, Nat.sub_self], he i, ?_⟩
  by_cases hn : ε = 0 ∧ i.val + 1 = zeroLength α ∧ negative
  · refine Or.inr ⟨hn.1, hn.2.1, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      rw [vectorWeight, if_pos (show i.val = 0 from rfl), endSign, if_pos hn]
      simp [minusculeShift, he]
    simp [minusculeShift, he, vectorWeight, hji, show j.val ≠ 0 from fun e ↦ hji (Fin.ext e)]
  refine Or.inl ?_
  funext j
  by_cases hji : j = i
  · subst j
    rw [vectorWeight, if_pos (show i.val = 0 from rfl), endSign, if_neg hn]
    simp [minusculeShift, he]
  simp [minusculeShift, he, vectorWeight, hji, show j.val ≠ 0 from fun e ↦ hji (Fin.ext e)]

namespace IntegralDatum

/-- The first column has r+n entries, with a possible final unpaired
axis when r+n exceeds the compact rank. -/
def shapeWeight (R : IntegralDatum) (n s δ : ℕ) (negative : Bool) (i : Fin s) : ℤ :=
  if h : i.val < R.r then R.l ⟨i.val, h⟩
  else if i.val < R.r + n then endSign δ negative i else 0

variable {R : IntegralDatum} {I : Finset (Fin R.f)} {lam : Weight s}
  (h : R.HasShape lam u ε δ)

include h in
theorem shapeWeight_contract (hj : 0 < R.odd.card) (negative : Bool) :
    LowerOne lam (R.shapeWeight (R.odd.card - 1) s δ negative) := by
  have hl := h.length
  have hr : R.r < R.height := by unfold height; omega
  have hm : R.r + (R.odd.card - 1) = R.height - 1 := by unfold height; omega
  let i : Fin s := ⟨R.height - 1, by omega⟩
  have hi : i.val = R.height - 1 := rfl
  have ho := h.ones i (by omega) (by omega)
  refine ⟨i, by omega, ho, ?_⟩
  funext j
  simp only [minusculeShift, Sum.elim_inr, shapeWeight, hm]
  split_ifs with hp ha hn
  · subst j; omega
  · rw [h.planes ⟨j.val, hp⟩ j rfl, add_zero]
  · subst j; omega
  · rw [h.ones j (by omega) (by omega), endSign, if_neg (by omega)]
    norm_num
  · subst j; rw [ho]; norm_num
  · rw [h.zeros j (by omega)]; norm_num

include h in
theorem shapeWeight_insert (hδ : δ ≤ 1) (hj : 2 * R.odd.card < R.f) (negative : Bool) :
    RaiseTail δ lam (R.shapeWeight (R.odd.card + 1) s δ negative) := by
  have hl := h.length
  have hc := h.small
  have hm : R.r + (R.odd.card + 1) = R.height + 1 := by unfold height; omega
  have hf : δ = 0 → R.height < s := by unfold c at hc; unfold height; omega
  have hbefore (j : Fin s) (hj : j.val < R.height) :
      R.shapeWeight (R.odd.card + 1) s δ negative j = lam j := by
    unfold shapeWeight
    split_ifs with hp hg
    · rw [h.planes ⟨j.val, hp⟩ j rfl]
    · rw [h.ones j (by omega) hj, endSign, if_neg (by omega)]
      norm_num
    omega
  by_cases hz : zeroLength lam = 0
  · refine Or.inr ⟨by omega, hz, funext fun j ↦ hbefore j (by omega)⟩
  let i : Fin s := ⟨R.height, by omega⟩
  have hi : i.val = R.height := rfl
  have ho := h.zeros i le_rfl
  refine Or.inl ⟨i, by omega, ho, ?_⟩
  have hiw : R.shapeWeight (R.odd.card + 1) s δ negative i = endSign δ negative i := by
    have : R.r ≤ R.height := Nat.le_add_right _ _
    rw [shapeWeight, dif_neg (by omega), if_pos (by omega)]
  have hne (j : Fin s) (hne : j ≠ i) :
      R.shapeWeight (R.odd.card + 1) s δ negative j = lam j := by
    by_cases hp : j.val < R.height
    · exact hbefore j hp
    have : R.r ≤ R.height := Nat.le_add_right _ _
    have hj : j.val ≠ i.val := fun e ↦ hne (Fin.ext e)
    rw [shapeWeight, dif_neg (by omega), if_neg (by omega), h.zeros j (by omega)]
    norm_num
  by_cases hn : δ = 0 ∧ i.val + 1 = s ∧ negative
  · refine Or.inr ⟨hn.1, hn.2.1, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j; rw [hiw, endSign, if_pos hn]; simp [minusculeShift, ho]
    simp [hne j hji, minusculeShift, hji]
  refine Or.inl ?_
  funext j
  by_cases hji : j = i
  · subst j; rw [hiw, endSign, if_neg hn]; simp [minusculeShift, ho]
  simp [hne j hji, minusculeShift, hji]

include h in
theorem Column.signed_weights (T : R.Column I) {a : ℕ} {α : Weight a}
    (ha : Antitone α) (hu : u = zeroLength α)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (b c : Bool) :
    T.Weights (tailWeight α (SectionFive.zeroLength_le α)) lam ε δ
      (vectorWeight (zeroLength α) ε b) (R.shapeWeight (T.op.degree R.odd.card) s δ c) := by
  have hl := h.large
  have hc : 0 < R.c := by unfold IntegralDatum.c; have := T.i.isLt; omega
  refine ⟨vectorWeight_change ha hε (by omega) b, ?_⟩
  cases he : T.op with
  | contract => exact shapeWeight_contract h (T.odd_positive he) c
  | insert => exact shapeWeight_insert h hδ (T.insertion he).2.1 c

end IntegralDatum
end ClassicalFPP.SectionSix
