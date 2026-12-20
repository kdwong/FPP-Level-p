import ClassicalFPP.SectionFourTrivialLocal

open scoped BigOperators

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- The weight of a contributing compact constituent, written in the
order of the axes of its active wall factor. -/
structure TrivialLineWallRowBounds {s : ℕ} (A ε trace : ℤ) (w : Fin s → ℤ) : Prop where
  dominant : Antitone w
  trace_eq : (∑ i, w i) = trace + 2 * ε
  entry_le : ∀ i, w i ≤ A + ε
  pair_le : ∀ i j, i ≠ j → w i + w j ≤ 2 * A + ε

namespace TrivialLineWallRowBounds

/-- The two-line degrees on the actual ordered row. -/
theorem twoLine {A ε p : ℤ} {w : Fin 2 → ℤ}
    (h : TrivialLineWallRowBounds A ε (2 * A - 2 + p) w) (hp : p = 0 ∨ p = 1) :
    (p = 0 ∧ (w 0 - w 1 = 0 ∨ w 0 - w 1 = 2)) ∨
      (p = 1 ∧ w 0 - w 1 = 1) := by
  apply splitSymplectic_local_two_line_degrees hp (h.dominant (by decide)) (h.entry_le 0)
  simpa only [Fin.sum_univ_two] using h.trace_eq

/-- The plane-line degrees on the actual ordered row. -/
theorem planeLine {A ε k : ℤ} {w : Fin 3 → ℤ}
    (h : TrivialLineWallRowBounds A ε (3 * A - k - 1) w) (hplane : k ≤ w 0 - w 2) :
    w 0 - w 2 = k ∨ w 0 - w 2 = k + 1 := by
  apply splitSymplectic_local_plane_line_degrees (h.entry_le 0)
    (h.pair_le 0 1 (by decide)) hplane
  simpa only [Fin.sum_univ_three, add_assoc] using h.trace_eq

/-- The two possible end highest weights, including the rank-one end. -/
theorem endWall {m : ℕ} {A ε : ℤ} {w : Fin (m + 1) → ℤ}
    (h : TrivialLineWallRowBounds A ε ((m + 1 : ℕ) * A - 1) w)
    (hε : ε = 0 ∨ ε = 1) :
    (ε = 0 ∧ ∀ i, w i = if i = Fin.last m then A - 1 else A) ∨
      (ε = 1 ∧ ∀ i, w i = if i = 0 then A + 1 else A) :=
  splitSymplectic_local_end_weight w h.dominant hε h.entry_le
    (fun i j hij ↦ (h.pair_le i j hij).trans (by rcases hε with rfl | rfl <;> omega)) h.trace_eq

end TrivialLineWallRowBounds

variable {R j b m : ℕ}

/-- The two coordinates of each plane change by the same amount in
Lemma 4.7, so every contributing fine weight retains its plane spread. -/
theorem EnlargedCompactWeight.RaisedOnce.plane_spread
    {A : ℤ} {k : Fin R → ℕ} {x : EnlargedCompactWeight R j b m}
    (h : x.RaisedOnce A k) (p : Fin R) :
    x.upper p - x.lower p = k p := by
  classical
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · by_cases h : p = q
    · subst q
      simp [Function.update] <;> omega
    · simp [Function.update, h] <;> omega
  · simp [EnlargedCompactWeight.original]

end ClassicalFPP.SectionFour
