import ClassicalFPP.SectionThreeTerminalCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Rev

/-! The signed grading for a gap in a symmetric type A spectrum. -/
noncomputable section
namespace ClassicalFPP.SectionNine
open scoped BigOperators

variable {ι : Type*} {ν : ι → ℝ} {d : ℝ}

/-- The gap and its reflection are both disjoint from the spectrum.
The indicated gap has nonnegative midpoint. -/
structure Gap (ν : ι → ℝ) (d : ℝ) where
  lo : ℝ
  hi : ℝ
  nonneg : 0 ≤ d
  width : d < hi - lo
  midpoint : 0 ≤ lo + hi
  upper : hi ∈ Set.range ν
  empty : ∀ i, ν i ≤ lo ∨ hi ≤ ν i
  reflected : ∀ i, -ν i ≤ lo ∨ hi ≤ -ν i

/-- Reflect the gap if necessary. -/
theorem exists_gap (hd : 0 ≤ d) (hw : ∀ i, -ν i ∈ Set.range ν)
    {a b : ℝ} (hgap : d < b - a) (ha : a ∈ Set.range ν) (hb : b ∈ Set.range ν)
    (hem : ∀ i, ν i ≤ a ∨ b ≤ ν i) : Nonempty (Gap ν d) := by
  have hn (i : ι) : -ν i ≤ a ∨ b ≤ -ν i := by
    obtain ⟨j, hj⟩ := hw i
    rw [← hj]
    exact hem _
  by_cases h : 0 ≤ a+b
  · exact ⟨⟨a,b,hd,hgap,h,hb,hem,hn⟩⟩
  obtain ⟨i, rfl⟩ := ha
  exact ⟨⟨-b, -ν i, hd, by linarith, by linarith, hw i,
    fun j ↦ by rcases hn j with hj | hj <;> [right; left] <;> linarith,
    fun j ↦ by rcases hem j with hj | hj <;> [right; left] <;> linarith⟩⟩

theorem gap_of_adjacent {n : ℕ} {ν : Fin (n+1) → ℝ} (hd : 0 ≤ d)
    (hw : ∀ i, ν (Fin.rev i) = -ν i) (hν : Antitone ν)
    (i : Fin n) (hi : d < ν i.castSucc - ν i.succ) : Nonempty (Gap ν d) := by
  refine exists_gap hd (fun j ↦ ⟨Fin.rev j, hw j⟩) hi ⟨_,rfl⟩ ⟨_,rfl⟩ ?_
  intro j
  rcases le_or_gt j i.castSucc with hj | hj
  · exact Or.inr (hν hj)
  · exact Or.inl (hν (Fin.castSucc_lt_iff_succ_le.mp hj))

namespace Gap
variable (G : Gap ν d)

/-- On the spectrum this is the difference of the two strict
indicators at the midpoint and its negative. -/
def grade (x : ℝ) : ℝ := (if G.hi ≤ x then 1 else 0) - (if G.hi ≤ -x then 1 else 0)

theorem grade_neg (x : ℝ) : G.grade (-x) = -G.grade x := by
  simp only [grade, neg_neg, neg_sub]

theorem hi_pos : 0 < G.hi := by linarith [G.width, G.nonneg, G.midpoint]

theorem grade_upper {x : ℝ} (hx : G.hi ≤ x) : G.grade x = 1 := by
  simp [grade, hx, show ¬ G.hi ≤ -x by linarith [G.hi_pos]]

theorem grade_le (x : ℝ) : G.grade x ≤ 1 := by
  unfold grade
  split_ifs <;> norm_num

theorem grade_mono : Monotone G.grade := by
  intro a b h
  apply sub_le_sub
  · split_ifs <;> norm_num
    linarith
  · split_ifs <;> norm_num
    linarith

/-- A change of grade implies separation by more than d, including when
the two graded components meet opposite sides of the reflected gap. -/
theorem separated {i j : ι} (h : G.grade (ν j) < G.grade (ν i)) :
    d < ν i - ν j := by
  by_contra! he
  apply h.not_ge
  apply sub_le_sub
  · have h₀ : G.hi ≤ ν i → G.hi ≤ ν j := by
      intro hi
      exact (G.empty j).resolve_left (by intro hj; linarith [G.width])
    split_ifs <;> norm_num
    grind
  · have h₀ : G.hi ≤ -ν j → G.hi ≤ -ν i := by
      intro hj
      exact (G.reflected i).resolve_left (by intro hi; linarith [G.width])
    split_ifs <;> norm_num
    grind

theorem same_grade {a b : ℝ} (ha : a ∈ Set.range ν) (hb : b ∈ Set.range ν)
    (h : |a-b| ≤ d) : G.grade a = G.grade b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact le_antisymm (le_of_not_gt fun he ↦ (G.separated he).not_ge h₂)
    (le_of_not_gt fun he ↦ (G.separated he).not_ge (by linarith))

def direction : ι → ℝ := fun i ↦ G.grade (ν i)

theorem direction_ne_zero : G.direction ≠ 0 := by
  obtain ⟨i, hi⟩ := G.upper
  intro h
  exact one_ne_zero ((G.grade_upper hi.ge).symm.trans (congrFun h i))

theorem direction_reversed (w : ι ≃ ι) (hw : ∀ i, ν (w i) = -ν i) :
    G.direction ∘ w = -G.direction := by
  funext i
  exact (congrArg G.grade (hw i)).trans (G.grade_neg _)

theorem direction_traceless [Fintype ι] (w : ι ≃ ι) (hw : ∀ i, ν (w i) = -ν i) :
    ∑ i, G.direction i = 0 := by
  have he : ∑ i, G.direction i = ∑ i, -G.direction i :=
    (Equiv.sum_comp w G.direction).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ congrFun (G.direction_reversed w hw) i)
  rw [Finset.sum_neg_distrib] at he
  linarith

end Gap
end ClassicalFPP.SectionNine
