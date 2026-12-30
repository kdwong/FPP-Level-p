import ClassicalFPP.SectionFourSiteContentComplement
import ClassicalFPP.SectionFourContentChainUnitaryFundamental
import ClassicalFPP.SectionSixContentBoundaries

/-! Restriction of the shifted sites to a fibre of a monotone grading.
Every omitted site below a retained site lies at a strictly smaller grade. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionFour

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The change of content under a common translation and passage to a
single grade. Multiplicities of ties are preserved even when the two
retained rows have a site in common. -/
theorem unitarySiteContent_on_fibre (x g : I → ℝ) (a : ℝ) (e : J ↪ I)
    (he : ∀ i, i ∈ Set.range e ↔ g i = a)
    (hg : ∀ i j, x i ≤ x j → g i ≤ g j)
    (y : J → ℝ) (r : ℝ) (hy : ∀ j, x (e j) = y j + r) (j : J) :
    unitarySiteContent (Finset.univ.val.map x) (x (e j)) =
      unitarySiteContent (Finset.univ.val.map y) (y j) + r -
        ((Finset.univ.filter (fun i ↦ g i < a)).card : ℝ) := by
  let s := Finset.univ.filter (fun i ↦ g i ≠ a)
  have ha : g (e j) = a := (he _).mp ⟨j,rfl⟩
  have hmap : Finset.univ.map e = Finset.univ.filter (fun i ↦ g i = a) := by
    ext i
    simpa only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter,
      Set.mem_range] using he i
  have hsplit : (Finset.univ : Finset I).val = (Finset.univ.map e).val + s.val := by
    rw [hmap]
    exact (Multiset.filter_add_not (fun i ↦ g i = a) Finset.univ.val).symm
  have hall : Finset.univ.val.map x =
      (Finset.univ.val.map y).map (fun z ↦ z + r) + s.val.map x := by
    rw [hsplit,Multiset.map_add]
    change (Finset.univ.val.map e).map x + _ = _
    simp only [Multiset.map_map,Function.comp_def,hy]
  have hne : x (e j) ∉ s.val.map x := by
    intro h
    obtain ⟨i,hi,hi'⟩ := Multiset.mem_map.mp h
    exact (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
      ((le_antisymm (hg _ _ hi'.le) (hg _ _ hi'.symm.le)).trans ha)
  have hc : ((s.val.map x).filter (· < x (e j))).card =
      (Finset.univ.filter (fun i ↦ g i < a)).card := by
    rw [Multiset.filter_map,Multiset.card_map]
    change (s.filter (fun i ↦ x i < x (e j))).card = _
    congr 1
    ext i
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨hn,h⟩ ↦ lt_of_le_of_ne ((hg _ _ h.le).trans_eq ha) hn,
      fun h ↦ ⟨h.ne,lt_of_not_ge fun h' ↦ h.not_ge (ha.symm.trans_le (hg _ _ h'))⟩⟩
  rw [hy] at hne hc ⊢
  rw [unitarySiteContent_complement _ _ _ r (y j) hall hne,hc]

end ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour

variable {a b : ℕ} (α : Weight a) (β : Weight b) (ε δ : ℕ) (t : ℝ)

/-- The two rows have a common ordering of their shifted sites, retaining
the row labels in case of equality. -/
def planeSite : Fin a ⊕ Fin b → ℕ := Sum.elim (site α ε) (site β δ)

def compactPlaneContent : Fin a ⊕ Fin b → ℝ :=
  Sum.elim (rowContent α β ε δ t) (rowContent β α δ ε t)

def planeGrade : Fin a ⊕ Fin b → ℝ :=
  contentChainGrading (compactPlaneContent α β ε δ t) ∘ compactPlaneContent α β ε δ t

theorem planeSite_multiset :
    Finset.univ.val.map (planeSite α β ε δ) = sites α β ε δ := by
  rw [multiset_map_univ_sum]; rfl

theorem compactPlaneContent_eq (i : Fin a ⊕ Fin b) :
    compactPlaneContent α β ε δ t i =
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t) (planeSite α β ε δ i) := by
  cases i with
  | inl i => rfl
  | inr j => exact rowContent_swap α β ε δ t j

theorem compactPlaneContent_nonneg (i : Fin a ⊕ Fin b) :
    0 ≤ compactPlaneContent α β ε δ t i := by
  rw [compactPlaneContent_eq]
  exact le_max_left _ _

theorem planeGrade_mono (hα : Antitone α) (hβ : Antitone β) (i j : Fin a ⊕ Fin b)
    (h : planeSite α β ε δ i ≤ planeSite α β ε δ j) :
    planeGrade α β ε δ t i ≤ planeGrade α β ε δ t j := by
  apply contentChainGrading_monotone
  rw [compactPlaneContent_eq,compactPlaneContent_eq]
  have hm (k : Fin a ⊕ Fin b) : planeSite α β ε δ k ∈ sites α β ε δ := by
    rw [← planeSite_multiset]
    exact Multiset.mem_map.mpr ⟨k,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
  exact content_monotone_on_sites hα hβ _ (hm i) (hm j) h

theorem compactPlaneContent_of_positive (i : Fin a ⊕ Fin b)
    (hi : 0 < compactPlaneContent α β ε δ t i) :
    compactPlaneContent α β ε δ t i =
      unitarySiteContent (Finset.univ.val.map (fun j ↦ (planeSite α β ε δ j : ℝ)))
        (planeSite α β ε δ i) + 1 - (((ε : ℝ) + δ) / 2 - t) := by
  let S := sites α β ε δ
  let k := planeSite α β ε δ i
  have he : Finset.univ.val.map (fun j ↦ (planeSite α β ε δ j : ℝ)) =
      S.map (fun z : ℕ ↦ (z : ℝ)) := by
    unfold S
    rw [← planeSite_multiset,Multiset.map_map]; rfl
  rw [compactPlaneContent_eq,content] at hi ⊢
  have hp := (lt_max_iff.mp hi).resolve_left (lt_irrefl _)
  rw [max_eq_right hp.le,he]
  have hc := Multiset.count_map_eq_count' (fun z : ℕ ↦ (z : ℝ)) S Nat.cast_injective k
  unfold unitarySiteContent rawContent
  rw [hc]
  simp only [Multiset.filter_map,Function.comp_def,Nat.cast_lt,Multiset.card_map]
  dsimp only [S,k]
  ring

end ClassicalFPP.SectionSix
