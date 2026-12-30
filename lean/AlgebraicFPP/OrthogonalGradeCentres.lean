import AlgebraicFPP.OrthogonalGradedRows
import ClassicalFPP.SectionFourUnitaryBlockContent

/-! The contents of the selected unitary datum are precisely the compact
contents of the chosen grade, up to a common translation. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

namespace GradedRows

/-- The shifted coordinates of the unitary lowest type, in the same
order as the two original rows and with a common scalar added. -/
structure Matches (R : GradedRows α β ε δ t z p q) (d : UnitaryBlockDatum p q) (r : ℝ) : Prop where
  top : ∀ i, (site α ε (R.top i) : ℝ) = unitaryTopSite d.lowestWeight i + r
  bottom : ∀ j, (site β δ (R.bottom j) : ℝ) = unitaryBottomSite d.lowestWeight j + r

variable {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q} {r : ℝ}
  (h : R.Matches d r) (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid)

include h hα hβ hz hd in
theorem Matches.centres (u : Fin p ⊕ Fin q) :
    (C₀) (R.inclusion u) =
      (d.block (Sum.elim d.topBlock d.bottomBlock u)).content - R.shift r := by
  let y := Sum.elim (unitaryTopSite d.lowestWeight) (unitaryBottomSite d.lowestWeight)
  have hy (j : Fin p ⊕ Fin q) : ((S₀) (R.inclusion j) : ℝ) = y j + r := by
    cases j with
    | inl i => exact h.top i
    | inr j => exact h.bottom j
  have hm : Finset.univ.val.map y = unitaryShiftedSites d.lowestWeight := by
    rw [multiset_map_univ_sum]; rfl
  have hu : unitarySiteContent (unitaryShiftedSites d.lowestWeight) (y u) =
      (d.block (Sum.elim d.topBlock d.bottomBlock u)).content - ((p : ℝ) + q + 1) / 2 := by
    cases u with
    | inl i => exact unitaryDatum_topSite_content d hd i
    | inr j => exact unitaryDatum_bottomSite_content d hd j
  have hg (i j) (hij : ((S₀) i : ℝ) ≤ (S₀) j) : (G₀) i ≤ (G₀) j :=
    planeGrade_mono α β ε δ t hα hβ i j (Nat.cast_le.mp hij)
  rw [compactPlaneContent_of_positive α β ε δ t _ (R.positive hz u),
    unitarySiteContent_on_fibre (fun j ↦ ((S₀) j : ℝ)) (G₀) z R.inclusion
      R.range_iff hg y r hy u,hm,hu]
  unfold shift
  ring

include h hα hβ hz hd in
theorem Matches.block_grade (k : Fin d.length) :
    ∃ i, (C₀) i = (d.block k).content - R.shift r ∧ (G₀) i = z := by
  rcases unitaryDatum_block_has_row d hd k with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨_,h.centres hα hβ hz hd (.inl i),R.grade _⟩
  · exact ⟨_,h.centres hα hβ hz hd (.inr j),R.grade _⟩

include h hα hβ hz hd in
theorem Matches.block_positive (k : Fin d.length) : R.shift r < (d.block k).content := by
  obtain ⟨i,hi,hg⟩ := h.block_grade hα hβ hz hd k
  exact sub_pos.mp (((contentChainGrading_pos_iff (C₀) i).mp
    (hz.trans_eq hg.symm)).trans_eq hi)

include h hα hβ hz hd in
theorem Matches.cover (i : Fin a ⊕ Fin b) (hi : (G₀) i = z) :
    ∃ k, (d.block k).content - R.shift r = (C₀) i := by
  obtain ⟨j,rfl⟩ := (R.range_iff i).mpr hi
  exact ⟨_,(h.centres hα hβ hz hd j).symm⟩

include h hα hβ hz hd in
theorem Matches.fundamental (hne : ∃ i, (G₀) i = z) : d.IsFundamental := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨k,_⟩ := h.cover hα hβ hz hd i hi
  apply unitaryDatum_isFundamental_of_chain_fibre d hd ((Nat.zero_le _).trans_lt k.isLt)
    (positiveContentValues (C₀)) (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (R.shift r) z
  · intro j
    obtain ⟨l,hl,_⟩ := h.block_grade hα hβ hz hd j
    have hp := sub_pos.mpr (h.block_positive hα hβ hz hd j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨l,Finset.mem_univ _,(abs_of_pos (hp.trans_eq hl.symm)).trans hl⟩,hp⟩
  · intro j
    obtain ⟨l,hl,hg⟩ := h.block_grade hα hβ hz hd j
    rw [← hl]
    exact hg
  intro x hx hg
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  rw [abs_of_nonneg (compactPlaneContent_nonneg α β ε δ t l)] at hl
  rw [← hl] at hg ⊢
  exact h.cover hα hβ hz hd l hg

end GradedRows
end ClassicalFPP.SectionSix
