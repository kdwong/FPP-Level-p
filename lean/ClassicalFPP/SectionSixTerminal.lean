import ClassicalFPP.SectionSixParameters
import ClassicalFPP.SectionThreeTerminalCoordinates

/-! Separation and the terminal coroot alternatives for orthogonal groups. -/

noncomputable section
open scoped Classical
open ClassicalFPP.ClassicalCoordinates
set_option autoImplicit false

namespace ClassicalFPP.SectionSix.IntegralDatum

variable {ι : Type*} {v c₀ : ι → ℝ} {D : IntegralDatum}

/-- An ordinary gap or a terminal violation. In type D a terminal
violation with a zero has already been converted into an ordinary gap. -/
def Violation (d : ℕ) (v : ι → ℝ) : Prop :=
  (∃ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h) ∨
  (d % 2 = 1 ∧ ∀ i, 1 / 2 < |v i|) ∨
  (d % 2 = 0 ∧ (∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → 1 < |v i| + |v j|)

private theorem adjacent_gap {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : Antitone a) (hn : ∀ i, 0 ≤ a i)
    (i : Fin n) (hi : 1 < adjacentA a i) :
    AbsoluteSpectralGap (Set.range a) (a i.succ) (a i.castSucc) := by
  refine ⟨hn _, ?_, ⟨_, rfl⟩, ?_⟩
  · unfold adjacentA at hi
    linarith
  rintro _ ⟨j, rfl⟩
  rcases le_or_gt j i.castSucc with hj | hj
  · exact Or.inr (ha hj)
  exact Or.inl (ha (Fin.castSucc_lt_iff_succ_le.mp hj))

theorem violation_of_typeB {r d : ℕ} (hd : d % 2 = 1)
    (e : Fin (r + 1) ≃ ι) (a : Fin (r + 1) → ℝ)
    (ha : Antitone a) (hv : ∀ j, |v (e j)| = a j)
    (hout : (∃ i : Fin r, 1 < adjacentA a i) ∨ 1 < 2 * a (Fin.last r)) :
    Violation d v := by
  rcases hout with ⟨i, hi⟩ | ht
  · left
    have eq : Set.range (fun j ↦ |v j|) = Set.range a := by
      rw [← e.surjective.range_comp (fun j ↦ |v j|), show (fun j ↦ |v j|) ∘ e = a from funext hv]
    rw [eq]
    exact ⟨_, _, adjacent_gap a ha (fun j ↦ (hv j) ▸ abs_nonneg _) i hi⟩
  right
  left
  refine ⟨hd, fun i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [hv]
  linarith [ha (Fin.le_last j)]

theorem violation_of_typeD {r d : ℕ} (hd : d % 2 = 0)
    (e : Fin (r + 2) ≃ ι) (a : Fin (r + 2) → ℝ)
    (ha : Antitone a) (hv : ∀ j, |v (e j)| = a j)
    (hout : (∃ i : Fin r, 1 < adjacentA a i.castSucc) ∨
      1 < a (Fin.last r).castSucc + a (Fin.last (r + 1))) :
    Violation d v := by
  have hn (j) : 0 ≤ a j := (hv j) ▸ abs_nonneg _
  have eq : Set.range (fun j ↦ |v j|) = Set.range a := by
    rw [← e.surjective.range_comp (fun j ↦ |v j|), show (fun j ↦ |v j|) ∘ e = a from funext hv]
  rcases hout with ⟨i, hi⟩ | ht
  · left
    rw [eq]
    exact ⟨_, _, adjacent_gap a ha hn i.castSucc hi⟩
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    obtain ⟨j, rfl⟩ := e.surjective i
    have hzero : a (Fin.last (r + 1)) = 0 := by
      have h := ha (Fin.le_last j)
      rw [← hv j, hi, abs_zero] at h
      exact h.antisymm (hn _)
    left
    rw [eq]
    refine ⟨_, _, adjacent_gap a ha hn (Fin.last r) ?_⟩
    rw [adjacentA, show (Fin.last r).succ = Fin.last (r + 1) from Fin.ext rfl]
    linarith
  refine Or.inr (Or.inr ⟨hd, fun i hi ↦ hz ⟨i, hi⟩, ?_⟩)
  intro i j hij
  obtain ⟨k, rfl⟩ := e.surjective i
  obtain ⟨l, rfl⟩ := e.surjective j
  rw [hv, hv]
  exact ht.trans_le (SectionThree.two_smallest_sum_le a ha k l (fun h ↦ hij (congrArg e h)))

/-- For each coordinate one may take the signed spectral chain through it.
The embedding records repeated spectral coordinates at distinct positions. -/
def UnitSteps (v : ι → ℝ) : Prop :=
  ∀ i, ∃ (n : ℕ) (e : Fin (n + 1) ↪ ι),
    i ∈ Set.range e ∧ (∃ j, 0 < v (e j)) ∧
    ∀ j : Fin n, |v (e j.succ) - v (e j.castSucc)| ≤ 1

theorem UnitSteps.positive (steps : UnitSteps v) (hn : ∀ i, v i ≠ 0)
    (ht : ∀ i j, i ≠ j → 1 < |v i| + |v j|) : ∀ i, 0 < v i := by
  intro i
  obtain ⟨n, e, ⟨k, hk⟩, pos, le⟩ := steps i
  rw [← hk]
  exact SectionThree.terminal_chain_positive (v ∘ e) (fun _ ↦ hn _)
    (fun i j hij ↦ ht _ _ (e.injective.ne hij)) le pos k

variable (E : D.InCoordinates c₀ v)

include E in
theorem InCoordinates.terminal
    (hz : D.SplitZero) (hn : ∀ i, v i ≠ 0)
    (ht : ∀ i j, i ≠ j → 1 < |v i| + |v j|)
    (end_bound : ∀ i, 0 < D.d → (D.d : ℝ) / 2 < |v i|)
    (hr : D.r = 0) :
    (∀ i, 0 < c₀ i) ∨ D.Admissible Finset.univ := by
  obtain ⟨e, he⟩ := E.lines
  by_cases hf : 0 < D.f
  · right
    refine ⟨⟨⟨0, hf⟩, Finset.mem_univ _⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro hd hc
      obtain ⟨i, hi⟩ := hz hd hc
      exact (hn (e i) (abs_eq_zero.mp ((he i).2.trans hi))).elim
    · intro i _ hd
      rw [← (he i).2]
      exact end_bound _ hd
    · intro i _ j _ hij
      rw [← (he i).2, ← (he j).2]
      exact ht _ _ (e.injective.ne hij)
    · exact fun _ _ j hj ↦ (hj (Finset.mem_univ _)).elim
    · intro _ _ a
      have := a.isLt
      omega
  left
  intro i
  refine (E.nonneg i).lt_of_ne ?_
  intro h
  rcases E.zero i h.symm with hi | ⟨j, _⟩
  · exact hn i hi
  exact hf (Nat.zero_lt_of_lt j.isLt)

include E in
/-- The complete spectral reduction. The only unitary assertions used
are the two boundary inequalities, the exclusion of a centre one half
in type B, and the unit step bound on a full positive Cartan. -/
theorem InCoordinates.alternatives
    (hz : D.SplitZero) (out : Violation D.d v)
    (bound : ∀ ℓ h, AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h → PositiveBounds c₀ v ℓ h)
    (half : D.d % 2 = 1 → (∀ i, 1 / 2 < |v i|) → ∀ i, c₀ i ≠ 1 / 2)
    (chains : (∀ i, 0 < c₀ i) → (D.d % 2 = 1 → ∀ i, c₀ i ≠ 1 / 2) → UnitSteps v) :
    Separated c₀ v ∨ ((∀ i, 0 < c₀ i) ∧ (∀ i, 0 < v i)) ∨ ∃ I, D.Admissible I := by
  rcases out with ⟨ℓ, h, gap⟩ | ⟨hd, ht⟩ | ⟨hd, hn, ht⟩
  · rcases E.ordinary gap hz (bound ℓ h gap) with hs | hm
    · exact Or.inl hs
    exact Or.inr (Or.inr ⟨_, hm⟩)
  · have he : D.d = 1 := by
      by_contra h
      obtain ⟨i, hi⟩ := E.fixed ⟨0, by omega⟩
      simp only [fixedCoordinate, hd, Nat.cast_one, Nat.cast_zero, add_zero] at hi
      exact (ht i).ne hi.symm
    have hn (i) : v i ≠ 0 := by
      intro h
      have := ht i
      rw [h, abs_zero] at this
      norm_num at this
    have hp (i j) (_ : i ≠ j) : 1 < |v i| + |v j| := by linarith [ht i, ht j]
    have nh := half hd ht
    have hr := D.no_planes_of_mixed he fun a ha ↦ by
      obtain ⟨i, hi, _⟩ := E.planes a
      exact nh i (hi.trans ha)
    right
    rcases E.terminal hz hn hp (fun i _ ↦ by simpa only [he, Nat.cast_one] using ht i) hr with h | h
    · exact Or.inl ⟨h, (chains h (fun _ ↦ nh)).positive hn hp⟩
    exact Or.inr ⟨_, h⟩
  · have he : D.d = 0 := by
      by_contra h
      obtain ⟨i, hi⟩ := E.fixed ⟨0, by omega⟩
      apply hn i
      exact abs_eq_zero.mp (by simpa [fixedCoordinate, hd] using hi)
    right
    rcases E.terminal hz hn ht (fun _ hh ↦ by omega) (D.no_planes_of_split he) with h | h
    · exact Or.inl ⟨h, (chains h (fun hodd ↦ by omega)).positive hn ht⟩
    exact Or.inr ⟨_, h⟩

end ClassicalFPP.SectionSix.IntegralDatum
