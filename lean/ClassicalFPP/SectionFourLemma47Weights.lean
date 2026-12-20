import ClassicalFPP.SplitSymplecticBranching

/-! The trace argument for the compact restriction in Lemma 4.7. -/

open scoped BigOperators

namespace ClassicalFPP.SectionFour

/-- The ordered torus coordinates of a product type for
`O(2)^R × O(1)^j × O(1)^b × U(m)`. For each plane the larger coordinate
comes first. A line coordinate is an integral lift of its parity. -/
structure EnlargedCompactWeight (R j b m : ℕ) where
  upper : Fin R → ℤ
  lower : Fin R → ℤ
  signLine : Fin j → ℤ
  trivialLine : Fin b → ℤ
  holomorphic : Fin m → ℤ

namespace EnlargedCompactWeight

variable {R j b m : ℕ}

abbrev Coordinates (R j b m : ℕ) :=
  (Fin R ⊕ Fin R) ⊕ ((Fin j ⊕ Fin b) ⊕ Fin m)

def row (w : EnlargedCompactWeight R j b m) : Coordinates R j b m → ℤ :=
  Sum.elim (Sum.elim w.upper w.lower)
    (Sum.elim (Sum.elim w.signLine w.trivialLine) w.holomorphic)

/-- The exponents on the original inducing factors in the enlarged datum. -/
def original (A : ℤ) (k : Fin R → ℕ) : EnlargedCompactWeight R j b m where
  upper := fun _ ↦ A
  lower := fun i ↦ A - k i
  signLine := fun _ ↦ A
  trivialLine := fun _ ↦ A - 1
  holomorphic := fun _ ↦ A

/-- The weight conditions on the inducing factors of (4.7).
The `r`th plane degree is `k i + 2 * r`. The two classes of lines
have the prescribed parities. The holomorphic coordinates are at least
`A`, and their trace differs from the trace of `det^A` by an even
nonnegative integer. -/
def Compatible (A : ℤ) (k : Fin R → ℕ) (w : EnlargedCompactWeight R j b m) : Prop :=
  (∀ i, ∃ r : ℕ, w.upper i - w.lower i = (k i : ℤ) + 2 * (r : ℤ)) ∧
  (∀ i, ∃ a : ℤ, w.signLine i = A + 2 * a) ∧
  (∀ i, ∃ a : ℤ, w.trivialLine i = A - 1 + 2 * a) ∧
  ((∀ i, A ≤ w.holomorphic i) ∧ ∃ d : ℕ, (∑ i, (w.holomorphic i - A)) = 2 * (d : ℤ))

/-- The trace of the weight in the original coordinates. -/
def trace (w : EnlargedCompactWeight R j b m) : ℤ := ∑ i, w.row i

/-- A single change of the original product weight that is permitted
in the positive first level of Lemma 4.7. -/
def RaisedOnce (A : ℤ) (k : Fin R → ℕ) (w : EnlargedCompactWeight R j b m) : Prop :=
  (∃ i : Fin R, w = { original (j := j) (b := b) (m := m) A k with
    upper := Function.update (fun _ ↦ A) i (A + 1)
    lower := Function.update (fun a ↦ A - (k a : ℤ)) i (A - (k i : ℤ) + 1) }) ∨
  (∃ i : Fin b, w = { original (j := j) (b := b) (m := m) A k with
    trivialLine := Function.update (fun _ ↦ A - 1) i (A + 1) })

private abbrev Factor (R j b : ℕ) := Fin R ⊕ (Fin j ⊕ Fin b)

private def firstCoordinate : Factor R j b → Coordinates R j b m :=
  Sum.elim (fun i ↦ .inl (.inl i))
    (Sum.elim (fun i ↦ .inr (.inl (.inl i))) (fun i ↦ .inr (.inl (.inr i))))

private theorem firstCoordinate_injective :
    Function.Injective (firstCoordinate (R := R) (j := j) (b := b) (m := m)) := by
  rintro (i | i | i) (l | l | l) h <;> simp_all [firstCoordinate]

private def fromShifts (A : ℤ) (k : Fin R → ℕ)
    (a : Factor R j b → ℤ) (d : Factor R j b → ℕ) :
    EnlargedCompactWeight R j b m where
  upper := fun i ↦ A + a (.inl i)
  lower := fun i ↦ A - k i + a (.inl i) - 2 * (d (.inl i) : ℤ)
  signLine := fun i ↦ A + 2 * a (.inr (.inl i))
  trivialLine := fun i ↦ A - 1 + 2 * a (.inr (.inr i))
  holomorphic := fun _ ↦ A

private theorem exists_shifts (A : ℤ) (k : Fin R → ℕ) (w : EnlargedCompactWeight R j b m)
    (hw : w.Compatible A k) (hh : w.holomorphic = fun _ ↦ A) :
    ∃ (a : Factor R j b → ℤ) (d : Factor R j b → ℕ),
      w = fromShifts A k a d ∧ ∀ i : Fin j ⊕ Fin b, d (.inr i) = 0 := by
  classical
  rcases hw with ⟨hplane, hsign, htrivial, _⟩
  choose r hr using hplane
  choose c hc using hsign
  choose f hf using htrivial
  refine ⟨Sum.elim (fun i ↦ w.upper i - A) (Sum.elim c f), Sum.elim r (fun _ ↦ 0),
    ?_, fun _ ↦ rfl⟩
  cases w
  simp only [fromShifts, mk.injEq, Sum.elim_inl, Sum.elim_inr] at *
  refine ⟨funext fun i ↦ by omega, funext fun i ↦ ?_, funext hc, funext hf, hh⟩
  have h := hr i
  omega

private theorem trace_fromShifts (A : ℤ) (k : Fin R → ℕ)
    (a : Factor R j b → ℤ) (d : Factor R j b → ℕ)
    (hd : ∀ i : Fin j ⊕ Fin b, d (.inr i) = 0) :
    (fromShifts (m := m) A k a d).trace - (original (j := j) (b := b) (m := m) A k).trace =
      2 * ∑ i, (a i - (d i : ℤ)) := by
  simp only [trace, Fintype.sum_sum_type, row, fromShifts, original, Sum.elim_inl,
    Sum.elim_inr, hd, Nat.cast_zero, sub_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem bound_shift {A e : ℤ} (he : e = 0 ∨ e = 1)
    (k : Fin R → ℕ) (a : Factor R j b → ℤ) (d : Factor R j b → ℕ)
    (h : ∀ i, (fromShifts (m := m) A k a d).row i ≤ A + e)
    (i : Factor R j b) : a i ≤ e := by
  have hi := h (firstCoordinate i)
  rcases i with i | i | i <;>
    simp only [firstCoordinate, row, fromShifts, Sum.elim_inl, Sum.elim_inr] at hi <;> omega

private theorem positive_shift {A : ℤ} (k : Fin R → ℕ)
    (a : Factor R j b → ℤ) (d : Factor R j b → ℕ)
    (h : ∀ i, (fromShifts (m := m) A k a d).row i ≤ A + 1)
    (i : Factor R j b) (hi : 0 < a i) :
    (fromShifts (m := m) A k a d).row (firstCoordinate i) = A + 1 := by
  have hu := h (firstCoordinate i)
  rcases i with i | i | i <;>
    simp only [firstCoordinate, row, fromShifts, Sum.elim_inl, Sum.elim_inr] at hu ⊢ <;> omega

/-- Among the weights compatible with the inducing factors, the original
weight is the only weight of the original trace with every entry at most
`A`. -/
theorem eq_original_of_upper_bound (A : ℤ) (k : Fin R → ℕ)
    (w : EnlargedCompactWeight R j b m) (hw : w.Compatible A k)
    (hupper : ∀ i, w.row i ≤ A) (htrace : w.trace = (original (j := j) (b := b) (m := m) A k).trace) :
    w = original A k := by
  have hh : w.holomorphic = fun _ ↦ A :=
    funext fun i ↦ le_antisymm (hupper (.inr (.inr i))) (hw.2.2.2.1 i)
  obtain ⟨a, d, rfl, hd⟩ := exists_shifts A k w hw hh
  have hs := trace_fromShifts (m := m) A k a d hd
  rw [htrace, sub_self] at hs
  have ha : ∀ i, a i ≤ 0 :=
    bound_shift (m := m) (Or.inl rfl) k a d (fun i ↦ by simpa only [add_zero] using hupper i)
  have h := splitSymplectic_fiber_unraised_of_trace a d ha (by omega)
  have ha0 : a = 0 := funext fun i ↦ (h i).1
  have hd0 : d = 0 := funext fun i ↦ (h i).2
  simp [ha0, hd0, fromShifts, original]

/-- A weight compatible with the inducing factors and of trace excess two
is obtained by raising a single plane or a single line of parity `A-1`,
provided that every entry is at most `A+1` and two distinct entries have
sum at most `2*A+1`. -/
theorem raisedOnce_of_upper_bounds (A : ℤ) (k : Fin R → ℕ)
    (w : EnlargedCompactWeight R j b m) (hw : w.Compatible A k)
    (hupper : ∀ i, w.row i ≤ A + 1)
    (hpair : ∀ i l, i ≠ l → w.row i + w.row l ≤ 2 * A + 1)
    (htrace : w.trace = (original (j := j) (b := b) (m := m) A k).trace + 2) :
    w.RaisedOnce A k := by
  classical
  have hh : w.holomorphic = fun _ ↦ A := by
    obtain ⟨hl, d, ht⟩ := hw.2.2.2
    have hcap (i : Fin m) : w.holomorphic i ≤ A + 1 := hupper (.inr (.inr i))
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hi' : w.holomorphic i - A = 1 := by
      have := hl i
      have := hcap i
      omega
    have hz (l : Fin m) (hl' : l ≠ i) : w.holomorphic l - A = 0 := by
      have hsum := hpair (.inr (.inr i)) (.inr (.inr l))
        (fun h ↦ hl' (Sum.inr.inj (Sum.inr.inj h)).symm)
      change w.holomorphic i + w.holomorphic l ≤ 2 * A + 1 at hsum
      have := hl l
      omega
    have he : (∑ l, (w.holomorphic l - A)) = 1 := by
      rw [Finset.sum_eq_single i (fun l _ hli ↦ hz l hli)
        (fun hn ↦ (hn (Finset.mem_univ _)).elim), hi']
    omega
  obtain ⟨a, d, rfl, hd⟩ := exists_shifts A k w hw hh
  have hs := trace_fromShifts (m := m) A k a d hd
  rw [htrace] at hs
  have hu : ∀ i, a i ≤ 1 := bound_shift (m := m) (Or.inr rfl) k a d hupper
  have hone (i l : Factor R j b) (hi : 0 < a i) (hl : 0 < a l) : i = l := by
    by_contra hne
    have h := hpair (firstCoordinate i) (firstCoordinate l)
      (fun he ↦ hne (firstCoordinate_injective he))
    rw [positive_shift k a d hupper i hi, positive_shift k a d hupper l hl] at h
    omega
  obtain ⟨q, hq, hd0, ha⟩ := splitSymplectic_fiber_one_raise_of_trace a d hu hone (by omega)
  have hd' : d = 0 := funext hd0
  have ha' : a = Function.update (fun _ ↦ 0) q 1 := by
    funext i
    by_cases h : i = q
    · subst i; simpa using hq
    · simpa [Function.update_of_ne h] using ha i h
  rcases q with q | q | q
  · left
    refine ⟨q, ?_⟩
    subst d
    rw [ha']
    simp only [fromShifts, original, mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    all_goals funext i
    · by_cases h : i = q <;> simp [Function.update, h]
    · by_cases h : i = q <;> simp [Function.update, h]
    · simp [Function.update]
    · simp [Function.update]
  · have h := hupper (.inr (.inl (.inl q)))
    change A + 2 * a (.inr (.inl q)) ≤ A + 1 at h
    omega
  · right
    refine ⟨q, ?_⟩
    subst d
    rw [ha']
    simp only [fromShifts, original, mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    all_goals funext i
    · simp [Function.update]
    · simp [Function.update]
    · simp [Function.update]
    · by_cases h : i = q <;> simp [Function.update, h] <;> omega

end EnlargedCompactWeight

end ClassicalFPP.SectionFour

