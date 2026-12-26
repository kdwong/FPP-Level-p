import ClassicalFPP.SectionSixTerminal

/-! Lemma 7.1. The minimal spin parameter and its deformation. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false

namespace ClassicalFPP.SectionSeven

/-- The nonnegative coordinates for a minimal spin principal series.
The compact residual spin contributes the string 1,...,a in dimension
2a+1. There is no such string in the split case. -/
def minimalParameter {c : ℕ} (d : ℕ) (x : Fin c → ℝ) :
    Fin c ⊕ Fin (d / 2) → ℝ :=
  Sum.elim x (fun j ↦ (j.val : ℝ) + 1)

structure LineMotion {c : ℕ} (d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) : Prop where
  nonempty : I.Nonempty
  nonneg : ∀ i, 0 ≤ x i
  fixedZero : d = 0 → c % 2 = 1 → ∃ i ∉ I, x i = 0
  endPos : ∀ i ∈ I, 0 < d → 0 < x i
  mixed : ∀ i ∈ I, ∀ j ∉ I, 1 < x i - x j
  sums : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 < x i + x j

variable {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}

private theorem minimal_fixed_low {l r : ℝ}
    (gap : AbsoluteSpectralGap (Set.range fun i ↦ |minimalParameter d x i|) l r) :
    ∀ n : ℕ, n ≤ d / 2 → (n : ℝ) ≤ l := by
  intro n
  induction n with
  | zero => simpa using fun _ : 0 ≤ d / 2 ↦ gap.nonneg
  | succ n ih =>
    intro hn
    have hv : ((n : ℝ) + 1) ∈ Set.range (fun i ↦ |minimalParameter d x i|) :=
      ⟨.inr ⟨n, hn⟩, abs_of_nonneg (by change 0 ≤ (n : ℝ) + 1; positivity)⟩
    rw [Nat.cast_succ]
    exact (gap.separates _ hv).resolve_right (by
      have := ih (by omega)
      linarith [gap.width])

/-- At an ordinary gap move all high lines. At a remaining terminal
violation move every line. The odd split zero rules out the latter
alternative, including a violation originally at the fork. -/
theorem minimal_motion (hc : 0 < c) (hn : ∀ i, 0 ≤ x i)
    (hz : d = 0 → c % 2 = 1 → ∃ i, x i = 0)
    (out : IntegralDatum.Violation d (minimalParameter d x)) :
    ∃ I, LineMotion d x I := by
  have line (i) : |minimalParameter d x (.inl i)| = x i := abs_of_nonneg (hn i)
  rcases out with ⟨l, r, gap⟩ | ⟨hodd, short⟩ | ⟨_, nz, pair⟩
  · let U := Finset.univ.filter fun i ↦ r ≤ x i
    have mem (i) : i ∈ U ↔ r ≤ x i := by simp [U]
    have low (i) (hi : i ∉ U) : x i ≤ l :=
      (gap.separates _ ⟨.inl i, line i⟩).resolve_right (mt (mem i).mpr hi)
    have high (i) (hi : i ∈ U) : 1 < x i := by
      linarith [(mem i).mp hi, gap.nonneg, gap.width]
    refine ⟨U, ?_, hn, ?_, fun i hi _ ↦ by linarith [high i hi],
      fun i hi j hj ↦ by linarith [(mem i).mp hi, low j hj, gap.width],
      fun i hi j _ _ ↦ by linarith [high i hi, hn j]⟩
    · obtain ⟨i | j, hi⟩ := gap.upper_mem
      · exact ⟨i, (mem i).mpr (hi.symm.trans (line i)).le⟩
      change |(j.val : ℝ) + 1| = r at hi
      rw [abs_of_nonneg (by positivity)] at hi
      have h := minimal_fixed_low gap (j.val + 1) j.isLt
      rw [Nat.cast_succ] at h
      linarith [gap.width]
    intro hd ho
    obtain ⟨i, hi⟩ := hz hd ho
    exact ⟨i, fun h ↦ by linarith [high i h], hi⟩
  · have h (i) : 1 / 2 < x i := (line i) ▸ short (.inl i)
    exact ⟨Finset.univ, ⟨⟨0, hc⟩, Finset.mem_univ _⟩, hn, fun _ _ ↦ by omega,
      fun i _ _ ↦ by linarith [h i], fun _ _ j hj ↦ (hj (Finset.mem_univ _)).elim,
      fun i _ j _ _ ↦ by linarith [h i, h j]⟩
  · refine ⟨Finset.univ, ⟨⟨0, hc⟩, Finset.mem_univ _⟩, hn, ?_,
      fun i _ _ ↦ (hn i).lt_of_ne (Ne.symm (nz (.inl i))),
      fun _ _ j hj ↦ (hj (Finset.mem_univ _)).elim, ?_⟩
    · intro hd ho
      obtain ⟨i, hi⟩ := hz hd ho
      exact (nz (.inl i) hi).elim
    intro i _ j _ hij
    simpa only [line] using pair (.inl i) (.inl j) (by simpa using hij)

def move {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) (v : ℝ) (i : ι) :=
  x i + if i ∈ I then v else 0

namespace LineMotion

variable (M : LineMotion d x I) {v : ℝ} (hv : 0 ≤ v)

include M hv

theorem bounds {i j : Fin c} (hi : i ∈ I) (hj : j ∉ I) :
    1 < move I x v i - move I x v j ∧ 1 < move I x v i + move I x v j := by
  simp only [move, if_pos hi, if_neg hj, add_zero]
  constructor <;> linarith [M.mixed i hi j hj, M.nonneg j]

theorem moving_sum {i j : Fin c} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    1 < move I x v i + move I x v j := by
  simpa only [move, if_pos hi, if_pos hj] using moving_sum_bound hv (M.sums i hi j hj hij)

theorem end_positive {i : Fin c} (hi : i ∈ I) (hd : 0 < d) :
    0 < move I x v i := by
  simp only [move, if_pos hi]
  exact add_pos_of_pos_of_nonneg (M.endPos i hi hd) hv

/-- All difference walls, sum walls and short walls on the ray are
precisely the original ones. Weak order is also unchanged. -/
theorem same_face :
    (∀ i j, move I x v i ≤ move I x v j ↔ x i ≤ x j) ∧
    (∀ i j, i ≠ j → (move I x v i + move I x v j = 0 ↔ x i + x j = 0)) ∧
    (0 < d → ∀ i, move I x v i = 0 ↔ x i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp only [move, hi, hj, ↓reduceIte,
      add_zero, add_le_add_iff_right]
    · constructor <;> intro <;> linarith [M.mixed i hi j hj]
    constructor <;> intro <;> linarith [M.mixed j hj i hi]
  · intro i j hij
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · constructor <;> intro <;> linarith [M.moving_sum hv hi hj hij, M.sums i hi j hj hij]
      constructor <;> intro <;> linarith [(M.bounds hv hi hj).2, M.mixed i hi j hj, M.nonneg j]
    by_cases hj : j ∈ I
    · constructor <;> intro <;> linarith [(M.bounds hv hj hi).2, M.mixed j hj i hi, M.nonneg i]
    simp [move, hi, hj]
  intro hd i
  by_cases hi : i ∈ I
  · exact iff_of_false (M.end_positive hv hi hd).ne' (M.endPos i hi hd).ne'
  simp [move, hi]

omit hv in
theorem split_zero (hd : d = 0) (ho : c % 2 = 1) :
    ∃ i, ∀ v, move I x v i = 0 := by
  obtain ⟨i, hi, hx⟩ := M.fixedZero hd ho
  exact ⟨i, fun v ↦ by simp [move, hi, hx]⟩

end LineMotion
end ClassicalFPP.SectionSeven
