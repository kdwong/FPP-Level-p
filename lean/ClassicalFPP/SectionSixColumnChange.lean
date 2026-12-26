import ClassicalFPP.SectionSixDetectionRows

/-! The first-column change and its two connected orthogonal weights. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSix
namespace IntegralDatum

/-- Contraction removes an odd axis. Exterior multiplication inserts an
axis missing from the column. -/
inductive Operation where
  | contract
  | insert
  deriving DecidableEq

variable {a b s ε δ : ℕ} {α : Weight a} {β : Weight b}
  {R : IntegralDatum} {I : Finset (Fin R.f)}

/-- A choice of column at the middle height is permitted because a
signed Hodge vector contains both complementary columns. -/
structure Column (R : IntegralDatum) (I : Finset (Fin R.f)) where
  axes : Finset (Fin R.f)
  either : axes = R.odd ∨ (2 * R.odd.card = R.f ∧ axes = R.oddᶜ)
  i : Fin R.f
  moving : i ∈ I
  op : Operation
  uses : match op with
    | .contract => i ∈ axes
    | .insert => (∀ j ∈ I, j ∉ axes) ∧ 2 * R.odd.card < R.f

theorem Admissible.column (h : R.Admissible I) : Nonempty (R.Column I) := by
  by_cases hm : ∃ i ∈ I, i ∈ R.odd
  · obtain ⟨i, hi, ho⟩ := hm
    exact ⟨⟨R.odd, .inl rfl, i, hi, .contract, ho⟩⟩
  push Not at hm
  obtain ⟨i, hi⟩ := h.nonempty
  rcases R.odd_bound.eq_or_lt with he | hl
  · exact ⟨⟨R.oddᶜ, .inr ⟨he, rfl⟩, i, hi, .contract, Finset.mem_compl.mpr (hm i hi)⟩⟩
  exact ⟨⟨R.odd, .inl rfl, i, hi, .insert, hm, hl⟩⟩

namespace Column
variable (T : R.Column I)

theorem axes_card : T.axes.card = R.odd.card := by
  rcases T.either with h | ⟨h, he⟩
  · rw [h]
  rw [he, Finset.card_compl, Fintype.card_fin]
  omega

theorem odd_positive (h : T.op = .contract) : 0 < R.odd.card := by
  have hmem := T.uses
  rw [h] at hmem
  rw [← T.axes_card]
  exact Finset.card_pos.mpr ⟨T.i, hmem⟩

theorem insertion (h : T.op = .insert) :
    T.i ∉ T.axes ∧ 2 * R.odd.card < R.f ∧ 2 * R.r + R.odd.card + 1 ≤ R.c := by
  have hh := T.uses
  rw [h] at hh
  change (∀ j ∈ I, j ∉ T.axes) ∧ 2 * R.odd.card < R.f at hh
  exact ⟨hh.1 T.i T.moving, hh.2, by unfold c; omega⟩

def newHeight : ℕ := match T.op with
  | .contract => R.height - 1
  | .insert => R.height + 1

/-- The Young diagram has second column of height at most r. -/
theorem admissible_shape : R.r ≤ T.newHeight ∧ T.newHeight + R.r ≤ R.c := by
  have hb := R.odd_bound
  unfold newHeight height c
  cases h : T.op with
  | contract => have := T.odd_positive h; simp only; omega
  | insert => have := (T.insertion h).2.1; simp only; omega

/-- If an insertion reaches past the end of the compact weight, the
small group has odd dimension and Hodge duality preserves the weight. -/
theorem full_insertion {lam : Weight s} {u : ℕ} (shape : R.HasShape lam u ε δ)
    (hδ : δ ≤ 1) (hop : T.op = .insert) (hz : zeroLength lam = 0) :
    δ = 1 ∧ R.height = s ∧ T.newHeight = s + 1 ∧ R.c - T.newHeight = s := by
  have hb := (T.insertion hop).2.1
  have hc := shape.small
  have hh := shape.length
  unfold c at hc
  unfold newHeight
  rw [hop]
  simp only
  unfold height at *
  unfold c
  omega

/-- Permitted ambient weights for the two factors. -/
def Weights (α : Weight a) (β : Weight b) (ε δ : ℕ)
    (w : Fin a → ℤ) (w' : Fin b → ℤ) : Prop :=
  RaiseTail ε α w ∧ match T.op with
    | .contract => LowerOne β w'
    | .insert => RaiseTail δ β w'

theorem weights_exist (hs : s ≤ b)
    (shape : R.HasShape (tailWeight β hs) (zeroLength α) ε δ)
    (hz : zeroLength (tailWeight β hs) = zeroLength β)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (ha : Antitone α) (hb : Antitone β) :
    ∃ w w', T.Weights α β ε δ w w' := by
  have hc : 0 < R.c := by
    unfold c
    have := T.i.isLt
    omega
  obtain ⟨w, hw⟩ := exists_raiseTail hε ha (by rw [← shape.large]; omega)
  refine ⟨w, ?_⟩
  cases hop : T.op with
  | contract =>
    obtain ⟨w', hw'⟩ := shape.exists_lowerOne hs hz (T.odd_positive hop)
    exact ⟨w', hw, by rw [hop]; exact hw'⟩
  | insert =>
    have h : 0 < 2 * zeroLength β + δ := by
      by_cases hz' : zeroLength β = 0
      · have := (T.full_insertion shape hδ hop (hz.trans hz')).1
        omega
      omega
    obtain ⟨w', hw'⟩ := exists_raiseTail hδ hb h
    exact ⟨w', hw, by rw [hop]; exact hw'⟩

theorem vector_neighbors {w : Fin a → ℤ} {w' : Fin b → ℤ}
    (ha : Antitone α) (hb : Antitone β) (hw : T.Weights α β ε δ w w') :
    VectorNeighbor ε α w ∧ VectorNeighbor δ β w' := by
  refine ⟨hw.1.vector ha, ?_⟩
  have h := hw.2
  cases hop : T.op with
  | contract => rw [hop] at h; exact LowerOne.vector h hb
  | insert => rw [hop] at h; exact RaiseTail.vector h hb

end Column
end IntegralDatum
end ClassicalFPP.SectionSix
