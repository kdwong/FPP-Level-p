import ClassicalFPP.SectionFourLemma47Weights

/-! Passage from a compatible diagonal weight to the highest weight of
its product constituent. -/

open scoped BigOperators

namespace ClassicalFPP.SectionFour.EnlargedCompactWeight

variable {R j b m : ℕ}

/-- The block inequalities and trace identities satisfied by the highest
weight of a product constituent and an ordered diagonal weight in it. -/
structure BlockDominates (v w : EnlargedCompactWeight R j b m) : Prop where
  upper : ∀ i, w.upper i ≤ v.upper i
  planeTrace : ∀ i, v.upper i + v.lower i = w.upper i + w.lower i
  signLine : v.signLine = w.signLine
  trivialLine : v.trivialLine = w.trivialLine
  residualTrace : (∑ i, v.holomorphic i) = ∑ i, w.holomorphic i

private theorem eq_of_blockDominates_of_caps {v w : EnlargedCompactWeight R j b m}
    (h : v.BlockDominates w) (hu : ∀ i, v.upper i ≤ w.upper i)
    (hh : ∀ i, v.holomorphic i ≤ w.holomorphic i) : v = w := by
  have hupper : v.upper = w.upper := funext fun i ↦ le_antisymm (hu i) (h.upper i)
  have hlower : v.lower = w.lower := by
    funext i
    have htrace := h.planeTrace i
    rw [hupper] at htrace
    omega
  have hres : v.holomorphic = w.holomorphic := by
    funext i
    apply le_antisymm (hh i)
    by_contra! hlt
    have ht := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ hh i)
      ⟨i, Finset.mem_univ i, hlt⟩
    exact (ne_of_lt ht) h.residualTrace
  have hsign := h.signLine
  have htriv := h.trivialLine
  cases v
  cases w
  simp_all

/-- A product highest weight that dominates the original compatible
weight within each block and has every coordinate bounded by $A$
is the original product weight. -/
theorem eq_original_of_blockDominates (A : ℤ) (k : Fin R → ℕ)
    (v : EnlargedCompactWeight R j b m) (h : v.BlockDominates (original A k))
    (hupper : ∀ c, v.row c ≤ A) : v = original A k :=
  eq_of_blockDominates_of_caps h
    (fun i ↦ hupper (.inl (.inl i))) (fun i ↦ hupper (.inr (.inr i)))

/-- If a diagonal weight already has the prescribed first-level change,
then every product highest weight dominating it with the same block
traces has that same change, under the two ambient coordinate bounds. -/
theorem eq_of_blockDominates_of_raisedOnce (A : ℤ) (k : Fin R → ℕ)
    {v w : EnlargedCompactWeight R j b m}
    (hw : w.RaisedOnce A k) (h : v.BlockDominates w)
    (hupper : ∀ c, v.row c ≤ A + 1)
    (hpair : ∀ c q, c ≠ q → v.row c + v.row q ≤ 2 * A + 1) : v = w := by
  classical
  rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hi : A + 1 ≤ v.upper i := by
      have hi := h.upper i
      simpa only [Function.update_self] using hi
    refine eq_of_blockDominates_of_caps h ?_ ?_
    · intro l
      by_cases hl : l = i
      · subst l
        have hb := hupper (.inl (.inl i))
        change v.upper i ≤ A + 1 at hb
        simpa only [Function.update_self] using hb
      · have hb := hpair (.inl (.inl i)) (.inl (.inl l))
          (fun he ↦ hl ((Sum.inl.inj (Sum.inl.inj he)).symm))
        change v.upper i + v.upper l ≤ 2 * A + 1 at hb
        change v.upper l ≤ Function.update (fun _ ↦ A) i (A + 1) l
        rw [Function.update_of_ne hl]
        omega
    · intro l
      have hb := hpair (.inl (.inl i)) (.inr (.inr l)) (by simp)
      change v.upper i + v.holomorphic l ≤ 2 * A + 1 at hb
      change v.holomorphic l ≤ A
      omega
  · have hi : v.trivialLine i = A + 1 := by
      have hi := congrFun h.trivialLine i
      simpa only [Function.update_self] using hi
    refine eq_of_blockDominates_of_caps h ?_ ?_
    · intro l
      have hb := hpair (.inr (.inl (.inr i))) (.inl (.inl l)) (by simp)
      change v.trivialLine i + v.upper l ≤ 2 * A + 1 at hb
      change v.upper l ≤ A
      omega
    · intro l
      have hb := hpair (.inr (.inl (.inr i))) (.inr (.inr l)) (by simp)
      change v.trivialLine i + v.holomorphic l ≤ 2 * A + 1 at hb
      change v.holomorphic l ≤ A
      omega

end ClassicalFPP.SectionFour.EnlargedCompactWeight
