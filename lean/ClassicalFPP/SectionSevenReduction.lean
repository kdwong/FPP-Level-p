import ClassicalFPP.SectionSixMovingLines
import ClassicalFPP.SectionSixTerminal

/-! Proposition 7.2. The ordinary and terminal alternatives for a zero
block of genuine spin type. The multiplicities of the absolute coordinates
are retained, in particular at the two ends of a type D chamber. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix ClassicalFPP.SectionSix.IntegralDatum
set_option autoImplicit false

namespace ClassicalFPP.SectionSeven

variable {ι : Type*} {c v : ι → ℝ} {D : IntegralDatum}

/-- The terminal type B alternative, with no ordinary gap. The lower endpoint
of the absolute spectrum is attained. -/
structure Exceptional (c v : ι → ℝ) (h : ℝ) : Prop where
  positive : ∀ i, 0 < c i
  noGap : ∀ l r, ¬ AbsoluteSpectralGap (Set.range fun i ↦ |v i|) l r
  attained : ∃ i, |v i| = h
  lower : ∀ i, h ≤ |v i|
  short : 1 / 2 < h
  upper : h ≤ 1

/-- The condition on the ordered coordinates in Proposition 7.2. -/
theorem Exceptional.steps {h : ℝ} (E : Exceptional c v h)
    {n : ℕ} (e : Fin (n + 1) ≃ ι) (a : Fin (n + 1) → ℝ)
    (ha : Antitone a) (hv : ∀ i, |v (e i)| = a i) :
    a (Fin.last n) = h ∧ ∀ i : Fin n, a i.castSucc - a i.succ ≤ 1 := by
  constructor
  · obtain ⟨i, hi⟩ := E.attained
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hv] at hi
    exact (ha (Fin.le_last j) |>.trans_eq hi).antisymm ((hv _).symm ▸ E.lower _)
  intro i
  by_contra! hgap
  apply E.noGap (a i.succ) (a i.castSucc)
  refine ⟨(hv _).symm ▸ abs_nonneg _, by linarith, ⟨_, hv _⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨k, rfl⟩ := e.surjective j
  simp only [hv]
  rcases le_or_gt k i.castSucc with hk | hk
  · exact Or.inr (ha hk)
  exact Or.inl (ha (Fin.castSucc_lt_iff_succ_le.mp hk))

/-- A positive unitary chain carries the usual spectral bound at an
ordinary gap. The signed step bound at a terminal violation is used only
when there is no exposed odd wall, or when both exposed centres lie
strictly inside the signed gap. -/
structure ChainEstimates (d : ℕ) (c v : ι → ℝ) (wall : Prop) : Prop where
  ordinary : ∀ l r, AbsoluteSpectralGap (Set.range fun i ↦ |v i|) l r →
    PositiveBounds c v l r
  terminal : (∀ i, 0 < c i) → (∀ i, v i ≠ 0) →
    (∀ i j, i ≠ j → 1 < |v i| + |v j|) →
    (d % 2 = 1 → wall → ∀ i, 1 < |v i|) → UnitSteps v

/-- Spectral reduction for the four zero strings in Proposition 7.2.
Here the line datum only records the exponents, with no discrete series
planes. The two exclusions are good-range induction and the sign change
on a transferable minimal residual factor. -/
theorem spin_reduction [Fintype ι] [Nonempty ι] {wall : Prop}
    (coords : D.InCoordinates c v) (hzero : D.SplitZero)
    (hd : D.d ≤ 1) (hr : D.r = 0) (out : Violation D.d v)
    (unitary : ChainEstimates D.d c v wall)
    (noGood : ¬ Separated c v) (noMin : ∀ I, ¬ D.Admissible I) :
    D.d = 1 ∧ wall ∧ ∃ h, Exceptional c v h := by
  have noGap (l r) (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) l r) : False :=
    (coords.ordinary gap hzero (unitary.ordinary l r gap)).elim noGood (noMin _)
  have ht : (∀ i, v i ≠ 0) ∧ (∀ i j, i ≠ j → 1 < |v i| + |v j|) ∧
      (∀ i, 0 < D.d → (D.d : ℝ) / 2 < |v i|) := by
    rcases out with ⟨l, r, gap⟩ | ⟨hp, h⟩ | ⟨hp, hn, h⟩
    · exact (noGap l r gap).elim
    · have he : D.d = 1 := by omega
      refine ⟨fun i hi ↦ ?_, fun i j _ ↦ by linarith [h i, h j], fun i _ ↦ ?_⟩
      · have hii := h i
        rw [hi, abs_zero] at hii
        norm_num at hii
      simpa [he] using h i
    exact ⟨hn, h, fun _ h' ↦ by omega⟩
  obtain ⟨hn, hs, hb⟩ := ht
  have hc := (coords.terminal hzero hn hs hb hr).resolve_right (noMin _)
  have absurdSteps (steps : UnitSteps v) : False :=
    noGood (separated_of_positive hc (steps.positive hn hs))
  have hwall : D.d = 1 ∧ wall := by
    by_contra h
    exact absurdSteps (unitary.terminal hc hn hs (fun hp hw ↦ (h ⟨by omega, hw⟩).elim))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j ↦ |v j|) Finset.univ_nonempty
  refine ⟨hwall.1, hwall.2, |v i|, hc, noGap, ⟨i, rfl⟩,
    fun j ↦ hi j (Finset.mem_univ _), ?_, ?_⟩
  · simpa only [hwall.1, Nat.cast_one] using hb i (by omega)
  by_contra! large
  exact absurdSteps (unitary.terminal hc hn hs
    (fun _ _ j ↦ large.trans_le (hi j (Finset.mem_univ _))))

end ClassicalFPP.SectionSeven
