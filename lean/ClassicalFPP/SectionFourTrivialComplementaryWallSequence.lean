import ClassicalFPP.SectionFourTrivialComplementaryWallLine
import Mathlib.Data.Finset.Sort

/-! The ordered finite walls and intervening fine parabolics. -/

noncomputable section

open scoped BigOperators
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- A finite set of interior points can be interleaved with an ordered
sequence containing the endpoints. Each adjacent interval contains
precisely the designated point of the original finite set. -/
private theorem exists_interleaved_wall_times (B : Finset ℝ) (hB : B.Nonempty)
    (a z : ℝ) (hint : ∀ b ∈ B, a < b ∧ b < z) :
    ∃ (b : Fin B.card → ℝ) (c : Fin (B.card + 1) → ℝ),
      StrictMono b ∧ StrictMono c ∧ Set.range b = B ∧ c 0 = a ∧ c (Fin.last B.card) = z ∧
      (∀ j, c j.castSucc < b j ∧ b j < c j.succ) ∧
      ∀ j t, t ∈ B → c j.castSucc ≤ t → t ≤ c j.succ → t = b j := by
  classical
  let k := B.card
  let b := B.orderEmbOfFin (rfl : B.card = k)
  have hk : 0 < k := Finset.card_pos.mpr hB
  let c (j : Fin (k + 1)) : ℝ :=
    if h0 : j.val = 0 then a else
      if h1 : j.val = k then z else
        (b ⟨j.val - 1, by have hj := j.isLt; omega⟩ + b ⟨j.val, by have hj := j.isLt; omega⟩) / 2
  have hBounds (j : Fin k) := hint (b j) (B.orderEmbOfFin_mem rfl j)
  have hleft (j : Fin k) : c j.castSucc < b j := by
    by_cases h0 : j.val = 0
    · simpa only [c, Fin.val_castSucc, dif_pos h0] using (hBounds j).1
    · have h1 : j.val ≠ k := j.isLt.ne
      have hp : (⟨j.val - 1, by have hj := j.isLt; omega⟩ : Fin k) < j := by
        change j.val - 1 < j.val
        omega
      have hlt := b.strictMono hp
      change (if h : j.val = 0 then a else
        if h' : j.val = k then z else
          (b ⟨j.val - 1, by have hj := j.isLt; omega⟩ + b j) / 2) < b j
      rw [dif_neg h0, dif_neg h1]
      linarith
  have hright (j : Fin k) : b j < c j.succ := by
    have h0 : j.val + 1 ≠ 0 := by omega
    by_cases h1 : j.val + 1 = k
    · simpa only [c, Fin.val_succ, dif_neg h0, dif_pos h1] using (hBounds j).2
    · have hj : j.val + 1 < k := by have hlt := j.isLt; omega
      have hc : (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j := Fin.ext (show j.val + 1 - 1 = j.val by simp)
      have hlt := b.strictMono (show j < (⟨j.val + 1, hj⟩ : Fin k) from Nat.lt_succ_self _)
      change b j < (if h : j.val + 1 = 0 then a else
        if h' : j.val + 1 = k then z else
          (b ⟨j.val + 1 - 1, by omega⟩ + b ⟨j.val + 1, hj⟩) / 2)
      rw [dif_neg h0, dif_neg h1, hc]
      linarith
  have hmono : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun j ↦ (hleft j).trans (hright j))
  have hfirst : c 0 = a := by simp [c]
  have hlast : c (Fin.last k) = z := by simp [c, Nat.ne_of_gt hk]
  refine ⟨b, c, b.strictMono, hmono, B.range_orderEmbOfFin rfl, hfirst, hlast,
    fun j ↦ ⟨hleft j, hright j⟩, ?_⟩
  intro j t ht ha' hz'
  have ht' : t ∈ Set.range b := by
    rw [B.range_orderEmbOfFin rfl]
    exact ht
  obtain ⟨i, rfl⟩ := Set.mem_range.mp ht'
  rcases lt_trichotomy i j with h | rfl | h
  · have h' : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
    exact (((hright i).trans_le (hmono.monotone h')).not_ge ha').elim
  · rfl
  · have h' : j.succ ≤ i.castSucc := by change j.val + 1 ≤ i.val; omega
    exact (((hmono.monotone h').trans_lt (hleft i)).not_ge hz').elim

variable {n : ℕ} (x : Fin n → ℝ) (E : Finset (Fin n))

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "d" => trivialLineMovingGrading E
local notation "Z" => (1 + 2 * ∑ j, |x j|)
local notation "T" => complementaryWallTime x E

/-- Only pairs with different moving grades can change their order. -/
def complementaryWallTimes : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun p : Ax × Ax ↦ w d p.1 < w d p.2)).image (fun p ↦ T p.1 p.2)

local notation "B" => complementaryWallTimes x E

private theorem complementaryWallTime_mem (i j : Ax) (h : w d i < w d j) : T i j ∈ B := by
  change T i j ∈ (Finset.univ.filter (fun p : Ax × Ax ↦ w d p.1 < w d p.2)).image _
  exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private theorem complementaryWallTimes_nonempty (hE : E.Nonempty) : (B).Nonempty := by
  obtain ⟨i, hi⟩ := hE
  have h : w d (.inr i) < w d (.inl i) := by
    simp [OrdinaryInduction.splitDiagonalWeights, trivialLineMovingGrading, hi]
  exact ⟨T (.inr i) (.inl i), complementaryWallTime_mem x E _ _ h⟩

private theorem complementaryWallTimes_inside
    (href : ∀ i j : Ax, w d i < w d j → w x i < w x j)
    (t : ℝ) (ht : t ∈ B) : 0 < t ∧ t < Z := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  exact complementaryWallTime_inside x E href p.1 p.2 (Finset.mem_filter.mp hp).2

/-- The finite sequence of gradings for the complementary factor. The
intermediate and opposite flags are included as the two endpoints. -/
structure ComplementaryWallSequence where
  wall : Fin (B).card → ℝ
  chamber : Fin ((B).card + 1) → ℝ
  wall_strict : StrictMono wall
  chamber_strict : StrictMono chamber
  wall_range : Set.range wall = B
  chamber_first : chamber 0 = 0
  chamber_last : chamber (Fin.last (B).card) = Z
  lies_between : ∀ j, chamber j.castSucc < wall j ∧ wall j < chamber j.succ
  unique_between : ∀ j t, t ∈ B → chamber j.castSucc ≤ t → t ≤ chamber j.succ → t = wall j

/-- Sorting the crossing times gives the complementary sequence of flags. -/
theorem exists_complementaryWallSequence (hE : E.Nonempty)
    (href : ∀ i j : Ax, w d i < w d j → w x i < w x j) : Nonempty (ComplementaryWallSequence x E) := by
  obtain ⟨b,c,hb,hc,hr,h₀,h₁,hm,hu⟩ := exists_interleaved_wall_times B
    (complementaryWallTimes_nonempty x E hE) 0 Z (complementaryWallTimes_inside x E href)
  exact ⟨⟨b,c,hb,hc,hr,h₀,h₁,hm,hu⟩⟩

namespace ComplementaryWallSequence

variable {x E} (s : ComplementaryWallSequence x E)

/-- No representative of an intervening fine chamber lies on a wall. -/
theorem chamber_notMem (j : Fin ((B).card + 1)) : s.chamber j ∉ B := by
  intro h
  have hg : s.chamber j ∈ Set.range s.wall := by
    rw [s.wall_range]
    exact h
  obtain ⟨i, hi⟩ := Set.mem_range.mp hg
  rcases le_or_gt j i.castSucc with h' | h'
  · have hh := (s.chamber_strict.monotone h').trans_lt (s.lies_between i).1
    rw [hi] at hh
    exact (lt_irrefl _ hh)
  · have h'' : i.succ ≤ j := by
      change i.castSucc.val < j.val at h'
      change i.val + 1 ≤ j.val
      simpa only [Fin.val_castSucc] using (Nat.succ_le_of_lt h')
    have hh := (s.lies_between i).2.trans_le (s.chamber_strict.monotone h'')
    rw [hi] at hh
    exact (lt_irrefl _ hh)

/-- Each fine chamber has the same signed eigenspaces as the original
flag, provided that the original flag refines the moving grading. -/
theorem chamber_sameEigenspaces
    (href : ∀ i j : Ax, w d i < w d j → w x i < w x j)
    (j₀ : Fin ((B).card + 1)) (i j : Ax) :
    w (complementaryWallLine x E (s.chamber j₀)) i = w (complementaryWallLine x E (s.chamber j₀)) j ↔
      w x i = w x j := by
  rw [complementaryWallLine_eq_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨hs, ht⟩)
    · exact h
    · exfalso
      apply s.chamber_notMem j₀
      rw [ht]
      rcases lt_or_gt_of_ne hs with h | h
      · exact complementaryWallTime_mem x E i j h
      · rw [complementaryWallTime_swap]
        exact complementaryWallTime_mem x E j i h
  · intro he
    refine Or.inl ⟨?_, he⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (href i j h).ne he
    · exact (href j i h).ne he.symm

/-- The intermediate wall is a common coarsening of its two adjacent
fine parabolics. -/
theorem wall_coarsens_adjacent_chambers (k : Fin (B).card) (i j : Ax)
    (h : w (complementaryWallLine x E (s.wall k)) i < w (complementaryWallLine x E (s.wall k)) j) :
    w (complementaryWallLine x E (s.chamber k.castSucc)) i <
      w (complementaryWallLine x E (s.chamber k.castSucc)) j ∧
    w (complementaryWallLine x E (s.chamber k.succ)) i <
      w (complementaryWallLine x E (s.chamber k.succ)) j := by
  obtain ⟨hl, hr⟩ := s.lies_between k
  rcases lt_trichotomy (w d i) (w d j) with hd | hd | hd
  · have ht := ((complementaryWallLine_comparison x E _ i j hd).1).mp h
    have h' : T i j < s.chamber k.castSucc := by
      by_contra hneg
      have he := s.unique_between k (T i j) (complementaryWallTime_mem x E i j hd)
        (le_of_not_gt hneg) (ht.trans hr).le
      exact ht.ne he
    exact ⟨((complementaryWallLine_comparison x E _ i j hd).1).mpr h',
      ((complementaryWallLine_comparison x E _ i j hd).1).mpr (ht.trans hr)⟩
  · have ht := ((complementaryWallLine_sameSlope x E _ i j hd).1).mp h
    exact ⟨((complementaryWallLine_sameSlope x E _ i j hd).1).mpr ht,
      ((complementaryWallLine_sameSlope x E _ i j hd).1).mpr ht⟩
  · have ht := ((complementaryWallLine_comparison x E _ j i hd).2.2).mp h
    have h' : s.chamber k.succ < T j i := by
      by_contra hneg
      have he := s.unique_between k (T j i) (complementaryWallTime_mem x E j i hd)
        (hl.trans ht).le (le_of_not_gt hneg)
      exact ht.ne he.symm
    exact ⟨((complementaryWallLine_comparison x E _ j i hd).2.2).mpr (hl.trans ht),
      ((complementaryWallLine_comparison x E _ j i hd).2.2).mpr h'⟩

/-- A strict comparison of the upper fine parabolic disappears in the
coarsening exactly when the pair has this wall time and its slopes are
in increasing order. -/
theorem wall_upper_comparison_lost (k : Fin (B).card) (i j : Ax) :
    (w (complementaryWallLine x E (s.chamber k.succ)) i <
      w (complementaryWallLine x E (s.chamber k.succ)) j ∧
      w (complementaryWallLine x E (s.wall k)) i = w (complementaryWallLine x E (s.wall k)) j) ↔
      w d i < w d j ∧ T i j = s.wall k := by
  have hlt := (s.lies_between k).2
  rcases lt_trichotomy (w d i) (w d j) with hd | hd | hd
  · rw [(complementaryWallLine_comparison x E _ i j hd).1,
      (complementaryWallLine_comparison x E _ i j hd).2.1]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨hd,h.symm⟩
    · rintro ⟨_, h⟩
      exact ⟨h.symm ▸ hlt,h.symm⟩
  · rw [(complementaryWallLine_sameSlope x E _ i j hd).1,
      (complementaryWallLine_sameSlope x E _ i j hd).2]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact (h₁.ne h₂.symm).elim
    · rintro ⟨h, _⟩
      exact (h.ne hd).elim
  · rw [(complementaryWallLine_comparison x E _ j i hd).2.2,
      eq_comm (a := w (complementaryWallLine x E (s.wall k)) i),
      (complementaryWallLine_comparison x E _ j i hd).2.1]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact (lt_asymm (h₂ ▸ hlt) h₁).elim
    · rintro ⟨h, _⟩
      exact (lt_asymm h hd).elim

/-- On a descending passage through a wall every affected comparison
reverses, and every unaffected comparison keeps its direction. -/
theorem comparison_reversed_at_wall (k : Fin (B).card) (i j : Ax) :
    (w (complementaryWallLine x E (s.chamber k.succ)) i <
      w (complementaryWallLine x E (s.chamber k.succ)) j ∧
      w (complementaryWallLine x E (s.chamber k.castSucc)) j <
        w (complementaryWallLine x E (s.chamber k.castSucc)) i) ↔
      w d i < w d j ∧ T i j = s.wall k := by
  have hl := (s.lies_between k).1
  have hr := (s.lies_between k).2
  rcases lt_trichotomy (w d i) (w d j) with hd | hd | hd
  · rw [(complementaryWallLine_comparison x E _ i j hd).1,
      (complementaryWallLine_comparison x E _ i j hd).2.2]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨hd,s.unique_between k _ (complementaryWallTime_mem x E i j hd) h₂.le h₁.le⟩
    · rintro ⟨_,h⟩
      rw [h]
      exact ⟨hr,hl⟩
  · rw [(complementaryWallLine_sameSlope x E _ i j hd).1,
      (complementaryWallLine_sameSlope x E _ j i hd.symm).1]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact (lt_asymm h₁ h₂).elim
    · rintro ⟨h, _⟩
      exact (h.ne hd).elim
  · rw [(complementaryWallLine_comparison x E _ j i hd).2.2,
      (complementaryWallLine_comparison x E _ j i hd).1]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ((hl.trans hr).not_ge (h₁.trans h₂).le).elim
    · rintro ⟨h,_⟩
      exact (lt_asymm h hd).elim
end ComplementaryWallSequence
end ClassicalFPP.SectionFour
