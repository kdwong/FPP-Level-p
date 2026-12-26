import ClassicalFPP.SectionFourOrderedBlockGrading

/-! Simultaneous choice of a standard parabolic and separated wall order. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

open WallGradeLabel ComplementaryRootSignature

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "line" i:max => (Sum.inr (Sum.inr i) : J)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "moving" S:max => (prescribedWallMovingBlocks (R := R) (j := j) S)

/-- A fine order of the nonnegative coordinates induces a refinement
of the order on all signed diagonal weights. -/
theorem splitAxis_order_refinement (e : Fin m ⊕ Sigma I ≃ Fin n)
    {d u : J → ℝ} (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i)
    (ho : ∀ i j, u i < u j → d i < d j) (a c : Ax)
    (h : w (lemma47SplitAxis I e u) a < w (lemma47SplitAxis I e u) c) :
    w (lemma47SplitAxis I e d) a < w (lemma47SplitAxis I e d) c := by
  rw [← signedBlockGradeForm_apply, ← signedBlockGradeForm_apply,
    ← prescribedWallLabel_gradeForm, ← prescribedWallLabel_gradeForm] at h ⊢
  revert h
  cases prescribedWallLabel e a <;> cases prescribedWallLabel e c <;> intro h <;>
    simp only [gradeForm, LinearMap.zero_apply, LinearMap.proj_apply, LinearMap.neg_apply,
      neg_lt_neg_iff, neg_lt_zero, neg_pos] at h ⊢
  all_goals first | exact (lt_irrefl _ h).elim | exact ho _ _ h | exact hd _ |
    exact (neg_neg_of_pos (hd _)).trans (hd _) | exact (h.not_ge (hu _)).elim |
    exact (h.not_ge ((neg_nonpos.mpr (hu _)).trans (hu _))).elim


local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Ref" e:max S:max d:max =>
  (∀ a c : Ax, w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)

/-- A positive grading refining a real parameter. If the moving
indices form a nonempty upper block, different relative roots have
separate wall times. The grading is chosen before any quotient. -/
structure OrderedPlateauFlag
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (t : J → ℂ) where
  grade : J → ℝ
  positive : ∀ i, 0 < grade i
  injective : Function.Injective grade
  ordered : ∀ i j, (t i).re < (t j).re → grade i < grade j
  walls : S.Nonempty → Ref e S grade →
    ∃ s : ComplementaryWallSequence (orig e grade) (axes e S),
      ∀ i : Fin (complementaryWallTimes (orig e grade) (axes e S)).card,
        ∃ r : ComplementaryRootSignature J, r.Valid (moving S) ∧ ∀ a c : Ax,
          (w (s.descendingFlag i.castSucc) a < w (s.descendingFlag i.castSucc) c ∧
            w (s.descendingWall i) a = w (s.descendingWall i) c) ↔
          r.Crosses (prescribedWallLabel e a) (prescribedWallLabel e c)

/-- Simultaneous order refinement and separation of all wall times.
No genericity assumption on the exponent is required. -/
theorem exists_orderedPlateauFlag (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (t : J → ℂ) :
    Nonempty (OrderedPlateauFlag e S t) := by
  classical
  obtain ⟨d₀, hd₀, hi₀, ho₀⟩ := exists_positive_order_refinement (fun i : J ↦ (t i).re)
  by_cases h : S.Nonempty ∧ Ref e S d₀
  · obtain ⟨d, hd, he, ho, _, ⟨⟨s, hs⟩⟩⟩ :=
      exists_prescribedWallSequence_preserving_order e S h.1 d₀ hd₀ hi₀ h.2
    refine ⟨⟨d, hd, he, fun i j hij ↦ ho i j (ho₀ i j hij), fun _ _ ↦ ⟨s, fun i ↦ ?_⟩⟩⟩
    obtain ⟨r, hr, hcross⟩ := hs i.rev
    refine ⟨r, hr, fun a c ↦ ?_⟩
    simpa only [ComplementaryWallSequence.descendingFlag, ComplementaryWallSequence.descendingWall,
      Fin.rev_castSucc] using hcross a c
  · exact ⟨⟨d₀, hd₀, hi₀, ho₀, fun hS hr ↦ (h ⟨hS, hr⟩).elim⟩⟩

/-- Fix a single fine parabolic throughout the ray. -/
def orderedPlateauFlag (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (t : J → ℂ) :
    OrderedPlateauFlag e S t :=
  Classical.choice (exists_orderedPlateauFlag e S t)

end ClassicalFPP.SectionFour
