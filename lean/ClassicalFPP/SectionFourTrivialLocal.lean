import ClassicalFPP.SectionFourLemma47Weights
import ClassicalFPP.SectionFourDeformation

/-! Local traces and transition bounds for Proposition 4.10. -/

namespace ClassicalFPP.SectionFour

open scoped BigOperators Topology

namespace EnlargedCompactWeight

variable {R j b m : ℕ} {A : ℤ} {k : Fin R → ℕ} {w : EnlargedCompactWeight R j b m}

/-- Restrict the single change of Lemma 4.7 to two distinct trivial lines. -/
theorem RaisedOnce.trivialPair_trace (h : w.RaisedOnce A k) (a c : Fin b) (hac : a ≠ c) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ w.trivialLine a + w.trivialLine c = 2 * A - 2 + 2 * ε := by
  classical
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨0, Or.inl rfl, by simp [original]; omega⟩
  · by_cases ha : a = i
    · subst a
      exact ⟨1, Or.inr rfl, by simp [Function.update, Ne.symm hac]; omega⟩
    · by_cases hc : c = i
      · subst c
        exact ⟨1, Or.inr rfl, by simp [Function.update, ha]; omega⟩
      · exact ⟨0, Or.inl rfl, by simp [Function.update, ha, hc]; omega⟩

/-- Restrict the single change to a sign line and a trivial line. -/
theorem RaisedOnce.oppositePair_trace (h : w.RaisedOnce A k) (a : Fin j) (c : Fin b) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ w.signLine a + w.trivialLine c = 2 * A - 1 + 2 * ε := by
  classical
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨0, Or.inl rfl, by simp [original]; omega⟩
  · by_cases hc : c = i
    · subst c
      exact ⟨1, Or.inr rfl, by simp [original]; omega⟩
    · exact ⟨0, Or.inl rfl, by simp [original, Function.update, hc]; omega⟩

/-- Restrict the single change to a discrete series plane and a trivial line. -/
theorem RaisedOnce.planeLine_trace (h : w.RaisedOnce A k) (a : Fin R) (c : Fin b) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      w.upper a + w.lower a + w.trivialLine c = 3 * A - k a - 1 + 2 * ε := by
  classical
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · by_cases ha : a = i
    · subst a
      exact ⟨1, Or.inr rfl, by simp [original]; omega⟩
    · exact ⟨0, Or.inl rfl, by simp [original, Function.update, ha]; omega⟩
  · by_cases hc : c = i
    · subst c
      exact ⟨1, Or.inr rfl, by simp [original]; omega⟩
    · exact ⟨0, Or.inl rfl, by simp [original, Function.update, hc]; omega⟩

/-- The symplectic end consists of the residual holomorphic factor and a
trivial line. The holomorphic coordinates remain fixed in either case. -/
theorem RaisedOnce.end_trace (h : w.RaisedOnce A k) (a : Fin b) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      (∑ i, w.holomorphic i) + w.trivialLine a = (m + 1 : ℕ) * A - 1 + 2 * ε := by
  classical
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨0, Or.inl rfl, by simp [original]; ring⟩
  · by_cases ha : a = i
    · subst a
      exact ⟨1, Or.inr rfl, by simp [original]; ring⟩
    · exact ⟨0, Or.inl rfl, by simp [original, Function.update, ha]; ring⟩

set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
/-- The unique raise adds two to the trace of each union of blocks
containing the raised block. The coordinate at its first position
has value `A + 1`. -/
theorem RaisedOnce.exists_raise_and_block_trace (h : w.RaisedOnce A k) :
    ∃ a : Coordinates R j b m, w.row a = A + 1 ∧
      ((∃ i : Fin R, a = .inl (.inl i)) ∨ (∃ i : Fin b, a = .inr (.inl (.inr i)))) ∧
      ∀ S : Finset (Coordinates R j b m),
        (∀ i : Fin R, Sum.inl (Sum.inl i) ∈ S ↔ Sum.inl (Sum.inr i) ∈ S) →
        (∑ i ∈ S, w.row i) = (∑ i ∈ S, (original A k).row i) + if a ∈ S then 2 else 0 := by
  classical
  let originalWeight : EnlargedCompactWeight R j b m := original A k
  suffices hh : ∃ a c : Coordinates R j b m, w.row a = A + 1 ∧
      ((∃ i : Fin R, a = .inl (.inl i)) ∨ (∃ i : Fin b, a = .inr (.inl (.inr i)))) ∧
      (∀ i, w.row i = originalWeight.row i + ((if i = a then 1 else 0) + (if i = c then 1 else 0))) ∧
      (∀ S : Finset (Coordinates R j b m),
        (∀ i : Fin R, Sum.inl (Sum.inl i) ∈ S ↔ Sum.inl (Sum.inr i) ∈ S) → (a ∈ S ↔ c ∈ S)) by
    obtain ⟨a, c, ha, hfirst, hrow, hmem⟩ := hh
    refine ⟨a, ha, hfirst, fun S hS ↦ ?_⟩
    have he := hmem S hS
    change (∑ i ∈ S, w.row i) = (∑ i ∈ S, originalWeight.row i) + if a ∈ S then 2 else 0
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', ← he]
    split <;> norm_num
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨.inl (.inl q), .inl (.inr q), by exact Function.update_self q (A + 1) (fun _ ↦ A), Or.inl ⟨q, rfl⟩, ?_, fun _ hS ↦ hS q⟩
    rintro ((i | i) | ((i | i) | i))
    · by_cases hi : i = q <;> simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Function.update, hi, dif_pos, dif_neg, dite_false, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_true, if_false, add_zero, zero_add]
    · by_cases hi : i = q <;> simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Function.update, hi, dif_pos, dif_neg, dite_false, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_true, if_false, add_zero, zero_add]
    · simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, add_zero, zero_add]
    · simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, add_zero, zero_add]
    · simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, add_zero, zero_add]
  · refine ⟨.inr (.inl (.inr q)), .inr (.inl (.inr q)), by exact Function.update_self q (A + 1) (fun _ ↦ A - 1), Or.inr ⟨q, rfl⟩,
      ?_, fun _ _ ↦ Iff.rfl⟩
    rintro ((i | i) | ((i | i) | i))
    · simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, add_zero, zero_add]
    · simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, add_zero, zero_add]
    · simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, add_zero, zero_add]
    · by_cases hi : i = q <;> simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Function.update, hi, dif_pos, dif_neg, dite_false, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_true, if_false, add_zero, zero_add] <;> omega
    · simp only [row, Sum.elim_inl, Sum.elim_inr, originalWeight, original, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, add_zero, zero_add]
end EnlargedCompactWeight

/-- A raised exterior coordinate uses the only entry that can exceed `A`.
For a local factor containing no raise, the two largest entries are
therefore bounded by `A` and their sum by `2A`. -/
theorem local_weight_bound_of_raise_outside {I : Type*} (weight : I → ℤ) {A : ℤ}
    (hpair : ∀ i j, i ≠ j → weight i + weight j ≤ 2 * A + 1)
    (a : I) (ha : weight a = A + 1) : ∀ i, i ≠ a → weight i ≤ A := by
  intro i hi
  have h := hpair i a hi
  omega

/-- The highest-weight spread of a two-line factor is zero or two
for equal parities and one for opposite parities. Here `p = 0` represents
equal parities and `p = 1` represents opposite parities. -/
theorem splitSymplectic_local_two_line_degrees {A ε p a b : ℤ}
    (hp : p = 0 ∨ p = 1) (hdom : b ≤ a) (ha : a ≤ A + ε)
    (htrace : a + b = 2 * A - 2 + p + 2 * ε) :
    (p = 0 ∧ (a - b = 0 ∨ a - b = 2)) ∨ (p = 1 ∧ a - b = 1) := by
  rcases hp with rfl | rfl <;> omega

/-- The spread of a contributing plane and line type is `k` or `k+1`.
The lower bound expresses occurrence of the plane circle weight `k`. -/
theorem splitSymplectic_local_plane_line_degrees {A e k a b c : ℤ}
    (ha : a ≤ A + e) (hab : a + b ≤ 2 * A + e) (hmin : k ≤ a - c)
    (htrace : a + b + c = 3 * A - k - 1 + 2 * e) : a - c = k ∨ a - c = k + 1 := by
  have hmax := splitSymplectic_local_plane_line_spread ha hab htrace
  omega

/-- The trace, the coordinate bound, and the bound on a sum of two
coordinates determine the two possible highest weights at the end wall.
This includes the case of a one-dimensional end compact type. -/
theorem splitSymplectic_local_end_weight {m : ℕ} {A ε : ℤ} (w : Fin (m + 1) → ℤ)
    (hdom : Antitone w) (hε : ε = 0 ∨ ε = 1)
    (hcap : ∀ i, w i ≤ A + ε) (hpair : ∀ i j, i ≠ j → w i + w j ≤ 2 * A + 1)
    (htrace : (∑ i, w i) = (m + 1 : ℕ) * A - 1 + 2 * ε) :
    (ε = 0 ∧ ∀ i, w i = if i = Fin.last m then A - 1 else A) ∨
      (ε = 1 ∧ ∀ i, w i = if i = 0 then A + 1 else A) := by
  let a (i : Fin (m + 1)) := w i - A
  have ht : (∑ i, a i) = -1 + 2 * ε := by
    dsimp only [a]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega
  rcases hε with rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    let l := Fin.last m
    have ha (i : Fin (m + 1)) : a i ≤ 0 := by
      have h := hcap i
      dsimp [a]
      omega
    have hlt : a l < 0 := by
      by_contra! h
      have hz (i : Fin (m + 1)) : a i = 0 := by
        have hd := hdom (Fin.le_last i)
        have hi := ha i
        dsimp [a, l] at hi h ⊢
        omega
      simp only [hz, Finset.sum_const_zero] at ht
      omega
    have hsplit := Finset.sum_erase_add Finset.univ a (Finset.mem_univ l)
    have hsum : (∑ i ∈ Finset.univ.erase l, a i) ≤ 0 :=
      Finset.sum_nonpos (fun i _ ↦ ha i)
    have hl : a l = -1 := by omega
    have hz : (∑ i ∈ Finset.univ.erase l, a i) = 0 := by omega
    have he := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ ha i)).mp hz
    intro i
    by_cases hi : i = l
    · subst i
      have hl' : w (Fin.last m) - A = -1 := hl
      rw [if_pos (show l = Fin.last m from rfl)]
      change w (Fin.last m) = A - 1
      omega
    · have hi' := he i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hneq : i ≠ Fin.last m := hi
      rw [if_neg hneq]
      dsimp [a] at hi'
      omega
  · refine Or.inr ⟨rfl, ?_⟩
    have ha (i : Fin (m + 1)) : a i ≤ 1 := by
      have h := hcap i
      dsimp [a]
      omega
    have hone (i j : Fin (m + 1)) (hi : 0 < a i) (hj : 0 < a j) : i = j := by
      by_contra h
      have hp := hpair i j h
      dsimp [a] at hi hj
      omega
    obtain ⟨top, htop, _, hrest⟩ := splitSymplectic_fiber_one_raise_of_trace a (fun _ ↦ 0) ha hone
      (by simpa using ht)
    have hzero : top = 0 := by
      apply hone top 0 (by omega)
      have hd := hdom (Fin.zero_le top)
      dsimp [a] at htop ⊢
      omega
    rw [hzero] at htop hrest
    intro i
    by_cases hi : i = 0
    · rw [hi, if_pos rfl]
      have h : w 0 - A = 1 := htop
      omega
    · rw [if_neg hi]
      have h : w i - A = 0 := hrest i hi
      omega
/-- A rank-one scalar satisfying the meromorphic transition identity has
a regular germ with nonzero value strictly above its transition constant. -/
theorem transition_germ_regular_nonzero {a : ℂ → ℂ} {u κ : ℝ}
    (hκ : 0 ≤ κ) (hu : κ < u)
    (h : (fun z : ℂ ↦ (z + (κ : ℂ)) * a z) =ᶠ[𝓝[≠] (u : ℂ)]
      (fun z : ℂ ↦ z - (κ : ℂ))) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b (u : ℂ) ∧ b (u : ℂ) ≠ 0 ∧ a =ᶠ[𝓝[≠] (u : ℂ)] b := by
  have hden : (u : ℂ) + (κ : ℂ) ≠ 0 := by
    exact_mod_cast (show u + κ ≠ 0 by linarith)
  have hnear : ∀ᶠ z : ℂ in 𝓝[≠] (u : ℂ), z + (κ : ℂ) ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne hden |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨ha, hne⟩ := transition_scalar_regular_ne_zero hκ hu
  refine ⟨fun z ↦ (z - (κ : ℂ)) / (z + (κ : ℂ)), ha, hne, ?_⟩
  filter_upwards [h, hnear] with z hz hd
  exact (eq_div_iff hd).mpr ((mul_comm _ _).trans hz)

end ClassicalFPP.SectionFour
