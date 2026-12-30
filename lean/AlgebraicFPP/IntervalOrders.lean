import AlgebraicFPP.OrthogonalCoarsening
import ClassicalFPP.SectionSixChainPosition

/-! Counting the compact planes below a positive interval.
The translations of the two lowest-weight rows, including the
noncompact determinant character, agree. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 2200
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {a b p q ε δ : ℕ}

def planesBelow (x : Fin a → ℝ) : ℕ := (Finset.univ.filter (fun i ↦ x i < 1)).card

/-- The embedding enumerates precisely the planes of grade one. -/
structure IntervalRow (x : Fin a → ℝ) (r : Fin p ↪o Fin a) : Prop where
  decreasing : Antitone x
  grade : ∀ i, x i = 1 ↔ i ∈ Set.range r

namespace IntervalRow

variable {x : Fin a → ℝ} {r : Fin p ↪o Fin a} (R : IntervalRow x r)

theorem of_contents {l h : ℝ} (hl : 0 < l) (hle : l ≤ h) (c : Fin a → ℝ)
    (hc : Antitone c) (hn : ∀ i, 0 ≤ c i)
    (hmem : ∀ i, l ≤ c i ∧ c i ≤ h ↔ i ∈ Set.range r) :
    IntervalRow (intervalGrade l h ∘ c) r := by
  refine ⟨(intervalGrade_monotone l h).comp_antitone hc,fun i ↦ ?_⟩
  rw [Function.comp_apply,intervalGrade_nonneg hl hle (hn i),← hmem]
  by_cases hi : l ≤ c i
  · by_cases hj : h < c i
    · norm_num [hi,hj,not_le.mpr hj]
    · norm_num [hi,hj,le_of_not_gt hj]
  · simp [hi,(le_of_not_ge hi).trans hle]

include R

theorem grade_one (i) : x (r i) = 1 := (R.grade _).mpr ⟨i,rfl⟩

theorem card : (Finset.univ.filter (fun j ↦ x j = 1)).card = p := by
  have h : Finset.univ.filter (fun j ↦ x j = 1) = Finset.univ.map r.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_map,
      R.grade,Set.mem_range]
    rfl
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem below (i : Fin p) :
    a - ((r i).val + 1) = planesBelow x + (p - (i.val + 1)) := by
  let u := Finset.univ.filter (fun j ↦ x j < 1)
  let v := (Finset.Ioi i).map r.toEmbedding
  have hu (j : Fin a) : j ∈ u ↔ x j < 1 := by simp [u]
  have hv (j : Fin a) : j ∈ v ↔ ∃ k, i < k ∧ r k = j := by
    simp only [v,Finset.mem_map,Finset.mem_Ioi]
    rfl
  have hd : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨k,_,rfl⟩ := (hv j).mp hj'
    exact ne_of_lt ((hu _).mp hj) (R.grade_one k)
  have he : u ∪ v = Finset.Ioi (r i) := by
    ext j
    rw [Finset.mem_union,hu,hv,Finset.mem_Ioi]
    constructor
    · rintro (h | ⟨k,hk,rfl⟩)
      · exact lt_of_not_ge fun hj ↦ (not_le.mpr h) ((R.grade_one i).symm.le.trans (R.decreasing hj))
      exact r.strictMono hk
    intro hj
    have h := (R.decreasing hj.le).trans (R.grade_one i).le
    rcases h.eq_or_lt with h | h
    · obtain ⟨k,rfl⟩ := (R.grade j).mp h
      exact Or.inr ⟨k,r.lt_iff_lt.mp hj,rfl⟩
    exact Or.inl h
  have h := Finset.card_union_of_disjoint hd
  rw [he,Fin.card_Ioi,show v = (Finset.Ioi i).map r.toEmbedding from rfl,Finset.card_map,Fin.card_Ioi] at h
  change a - ((r i).val + 1) = u.card + (p - (i.val + 1))
  omega

end IntervalRow

end ClassicalFPP.SectionSix
