import ClassicalFPP.SectionFourTrivialPrescribedWallSequence
import ClassicalFPP.SectionFourTrivialFineWallCompactInclusion
import Mathlib.Data.Fin.Rev

noncomputable section

set_option quotPrecheck false

open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.ComplementaryWallSequence

variable {n : ℕ} {x : Fin n → ℝ} {E : Finset (Fin n)}
variable (s : ComplementaryWallSequence x E)

local notation "N" => (complementaryWallTimes x E).card
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation "r" => lemma47SplitCompactComplexRestriction

/-- The flags are traversed from the intermediate parabolic to the
opposite parabolic. -/
def descendingFlag (s : ComplementaryWallSequence x E) (i : Fin (N + 1)) : Fin n → ℝ :=
  complementaryWallLine x E (s.chamber i.rev)

/-- The coarser flag for a successive pair in the descending order. -/
def descendingWall (s : ComplementaryWallSequence x E) (i : Fin N) : Fin n → ℝ :=
  complementaryWallLine x E (s.wall i.rev)

@[simp] theorem descendingFlag_zero :
    s.descendingFlag 0 = trivialLineIntermediateSplit x E := by
  rw [descendingFlag, Fin.rev_zero, s.chamber_last, complementaryWallLine_intermediate]

@[simp] theorem descendingFlag_last :
    s.descendingFlag (Fin.last N) = -x := by
  rw [descendingFlag, Fin.rev_last, s.chamber_first, complementaryWallLine_zero]

theorem descendingWall_lt (k : Fin N) (a b : Ax)
    (h : w (s.descendingWall k) a < w (s.descendingWall k) b) :
    w (s.descendingFlag k.castSucc) a < w (s.descendingFlag k.castSucc) b ∧
    w (s.descendingFlag k.succ) a < w (s.descendingFlag k.succ) b := by
  simpa only [descendingWall, descendingFlag, Fin.rev_castSucc, Fin.rev_succ, and_comm] using
    s.wall_coarsens_adjacent_chambers k.rev a b h

theorem descendingWall_eq_of_fine_eq (k : Fin N) {a b : Ax}
    (h : w (s.descendingFlag k.castSucc) a = w (s.descendingFlag k.castSucc) b ∨
      w (s.descendingFlag k.succ) a = w (s.descendingFlag k.succ) b) :
    w (s.descendingWall k) a = w (s.descendingWall k) b := by
  rcases lt_trichotomy (w (s.descendingWall k) a) (w (s.descendingWall k) b) with hlt | heq | hgt
  · obtain ⟨h₁, h₂⟩ := s.descendingWall_lt k a b hlt
    exact (h.elim h₁.ne h₂.ne).elim
  · exact heq
  · obtain ⟨h₁, h₂⟩ := s.descendingWall_lt k b a hgt
    exact (h.elim h₁.ne.symm h₂.ne.symm).elim

/-- A strict comparison is reversed precisely when it disappears upon
passage to the wall. Both statements use the source orientation of the
descending normalized operator. -/
theorem descending_comparison_reversed_iff (k : Fin N) (a b : Ax) :
    (w (s.descendingFlag k.castSucc) a < w (s.descendingFlag k.castSucc) b ∧
      w (s.descendingFlag k.succ) b < w (s.descendingFlag k.succ) a) ↔
    (w (s.descendingFlag k.castSucc) a < w (s.descendingFlag k.castSucc) b ∧
      w (s.descendingWall k) a = w (s.descendingWall k) b) := by
  simp only [descendingFlag, descendingWall, Fin.rev_castSucc, Fin.rev_succ]
  exact (s.comparison_reversed_at_wall k.rev a b).trans
    (s.wall_upper_comparison_lost k.rev a b).symm

/-- Both Lie parabolics of a successive pair lie in the Lie parabolic
at the wall. -/
theorem descending_parabolicLie_le (k : Fin N) :
    lemma47OriginalSplitParabolicLie n (s.descendingFlag k.castSucc) ≤
        lemma47OriginalSplitParabolicLie n (s.descendingWall k) ∧
    lemma47OriginalSplitParabolicLie n (s.descendingFlag k.succ) ≤
        lemma47OriginalSplitParabolicLie n (s.descendingWall k) := by
  constructor
  · intro X hX a b hab
    exact hX (neg_lt_neg (s.descendingWall_lt k a b (neg_lt_neg_iff.mp hab)).1)
  · intro X hX a b hab
    exact hX (neg_lt_neg (s.descendingWall_lt k a b (neg_lt_neg_iff.mp hab)).2)

/-- Both compact inclusions of a successive pair factor through the
compact Levi at the wall. -/
theorem exists_descending_compactRefinements (k : Fin N) :
    ∃ (q₀ : (B (s.descendingWall k)) →ₐc[ℂ] (B (s.descendingFlag k.castSucc)))
      (q₁ : (B (s.descendingWall k)) →ₐc[ℂ] (B (s.descendingFlag k.succ))),
        q₀.comp (r (s.descendingWall k)) = r (s.descendingFlag k.castSucc) ∧
        q₁.comp (r (s.descendingWall k)) = r (s.descendingFlag k.succ) := by
  obtain ⟨q₀, h₀⟩ := exists_lemma47SplitCompactRefinement _ _
    (fun a b h ↦ s.descendingWall_eq_of_fine_eq k (Or.inl h))
  obtain ⟨q₁, h₁⟩ := exists_lemma47SplitCompactRefinement _ _
    (fun a b h ↦ s.descendingWall_eq_of_fine_eq k (Or.inr h))
  exact ⟨q₀, q₁, h₀, h₁⟩

theorem descending_leviLie_eq
    (href : ∀ a b : Ax, w (trivialLineMovingGrading E) a < w (trivialLineMovingGrading E) b →
      w x a < w x b) (j : Fin (N + 1)) :
    lemma47OriginalSplitLeviLie n (s.descendingFlag j) = lemma47OriginalSplitLeviLie n x :=
  lemma47SplitLeviLie_eq_of_same_partition _ _ (s.chamber_sameEigenspaces href j.rev)

theorem exists_descending_compactEquiv
    (href : ∀ a b : Ax, w (trivialLineMovingGrading E) a < w (trivialLineMovingGrading E) b →
      w x a < w x b) (j : Fin (N + 1)) :
    ∃ e : (B (s.descendingFlag j)) ≃ₐc[ℂ] (B x),
      (e : (B (s.descendingFlag j)) →ₐc[ℂ] (B x)).comp (r (s.descendingFlag j)) = r x :=
  exists_lemma47SplitCompactEquiv_of_same_partition _ _ (s.chamber_sameEigenspaces href j.rev)

end ClassicalFPP.SectionFour.ComplementaryWallSequence
