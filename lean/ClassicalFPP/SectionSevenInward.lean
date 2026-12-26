import ClassicalFPP.SectionSevenCenters
import ClassicalFPP.SectionSevenCrossing

/-! The half-content rectangle and the upper odd increase. -/
noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix ClassicalFPP.UnitaryBlockDatum
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ClassicalFPP.SectionSeven.Chain
open private ClassicalFPP.UnitaryBlockDatum.size_pos from ClassicalFPP.SectionThreeUnitaryRows

variable {a b : ℕ} {α : Weight a} {β : Weight b} {v : FullIndex a b 0 1 → ℝ}
  {h : ℝ} (T : Chain α β 0 1 v) {C : Cut α β}
  (E : Exceptional (contents α β 0 1) v h) (bad : T.Obstructed C)

theorem above_of_raise {j : Fin T.q} (free : RaiseFree β (T.rows.bottom j)) :
    T.d.Above false (T.d.bottomBlock j) := by
  intro k hk
  by_cases zero : (T.d.block k).bottomSize = 0
  · exact (ClassicalFPP.UnitaryBlockDatum.size_pos T.d T.valid false k zero).1 _ hk
  obtain ⟨i, rfl⟩ := T.bottom_present (Nat.pos_of_ne_zero zero)
  have hi : i < j := lt_of_not_ge (fun h ↦ hk.not_ge (T.valid.2.2.2.2.2.1 h))
  exact T.rows.bottom_strict hi (free _ (T.rows.bottom.strictMono hi))

include E in
/-- Since unmatched coordinates are spectral, every centre in the gap
belongs to a balanced block. The even site then forces degree two. -/
theorem small_block (C : Cut α β) {k : Fin T.d.length}
    (lo : (T.d.block k).content < T.s + h) :
    (T.d.block k).content = T.s + 1 / 2 ∧
      ∃ j : Fin (rank α β), C.degree j = 2 := by
  have l : T.s - h < (T.d.block k).content := by linarith [E.short, T.rows.positive k]
  have eq : (T.d.block k).topSize = (T.d.block k).bottomSize := by
    by_contra ne
    exact ((T.gap E).2 _ ⟨k, Or.inr ⟨ne, rfl⟩⟩).elim l.not_ge lo.not_ge
  obtain ⟨i, hi⟩ := T.top_present (k := k) (by have := (T.valid.1 k).1; omega)
  have he := T.rows.top_content i
  rw [hi] at he
  obtain ⟨j, h₂, hj⟩ := C.small_even (i := T.rows.top i) (by linarith [E.upper])
  rw [hj, C.degree_content, h₂, centre] at he
  norm_num at he
  exact ⟨by linarith, j, h₂⟩

include E in
theorem high_of_no_two (C : Cut α β) (hne : ∀ i, C.degree i ≠ 2) :
    ∀ t, T.s + h ≤ (T.d.block t).content := by
  intro t
  by_contra! lt
  obtain ⟨_, i, hi⟩ := T.small_block E C lt
  exact hne i hi

include E bad in
/-- At an interior centre an increase free in the original odd row
removes the last possible obstruction to the inward witness. -/
theorem interior_forbidden {k : Fin T.d.length}
    (lo : (T.d.block k).content < T.s + h)
    {j : Fin T.q} (hj : T.d.bottomBlock j = k)
    (free : RaiseFree β (T.rows.bottom j)) : False := by
  have gap := T.gap E
  have l : T.s - h < (T.d.block k).content := by linarith [E.short, T.rows.positive k]
  obtain ⟨t, r, _, lt, th, fits, ok⟩ := T.d.interior_block T.valid gap l lo
  have eq : t = k := T.valid.2.1.injective
    ((T.small_block E C th).1.trans (T.small_block E C lo).1.symm)
  subst t
  have exps := T.d.interior_exponents T.valid gap lt th
  have obs := bad.at_ends (T.unitary.balanced T.valid T.normalized fits ok exps)
  cases r
  · exact T.even_free C k obs
  let W := T.rows.boundary (by decide) (by decide) C.even C.odd T.valid
  have first := W.first false k obs
  have inward := W.inward false k obs (by
    rcases fits with h | h <;> simp [h])
  have pair := paired_of_fits (T.valid.1 k) inward
  have above := T.above_of_raise free
  rw [hj] at above
  have both : T.d.Free k k false :=
    ⟨pair.2, pair.1, above, fun t ht ↦ False.elim (by omega)⟩
  exact T.even_free C k (bad.at_ends
    (T.unitary.balanced T.valid T.normalized inward both exps))

end ClassicalFPP.SectionSeven.Chain
