import AlgebraicFPP.Symplectic.QuaternionicAxes
import ClassicalFPP.SectionFiveProjection

/-! An initial set of contents cuts a suffix out of each compact row. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

namespace LowerAxes

variable {p q r t : ℕ} {α : Weight p} {β : Weight q}
  {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {b : Bool} {S : Set ℝ}

def siteAt (α : Weight p) (β : Weight q) := Sum.elim (site α) (site β)

theorem all_sites (α : Weight p) (β : Weight q) :
    Finset.univ.val.map (siteAt α β) = sites α β := by
  change (Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr).map
    (Sum.elim (site α) (site β)) = _
  rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]
  rfl

theorem site_mem (α : Weight p) (β : Weight q) (i : Fin p ⊕ Fin q) :
    siteAt α β i ∈ sites α β := by
  rw [← all_sites α β]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i),rfl⟩

private theorem suffix_site {a : Fin r → Fin p} (ha : StrictMono a)
    (h : ∀ i j, a i < j → j ∈ Set.range a) (α : Weight p) (i : Fin r) :
    site (α ∘ a) i = site α (a i) := by
  have eq : (Finset.Ioi i).card = (Finset.Ioi (a i)).card := by
    refine Finset.card_bij (fun j _ ↦ a j) ?_ (fun _ _ _ _ hj ↦ ha.injective hj) ?_
    · exact fun j hj ↦ Finset.mem_Ioi.mpr (ha (Finset.mem_Ioi.mp hj))
    intro j hj
    obtain ⟨k,rfl⟩ := h i j (Finset.mem_Ioi.mp hj)
    exact ⟨k,Finset.mem_Ioi.mpr (ha.lt_iff_lt.mp (Finset.mem_Ioi.mp hj)),rfl⟩
  rw [Fin.card_Ioi,Fin.card_Ioi] at eq
  simp only [site,Function.comp_apply]
  omega

private theorem rows_of_order (hα : Antitone α) (hβ : Antitone β) (he : RowAxes b e)
    (h : ∀ i j, siteAt α β j ≤ siteAt α β (e i) → j ∈ Set.range e) :
    ∃ (γ : Weight r) (η : Weight t), Antitone γ ∧ Antitone η ∧
      (∀ i, Sum.elim γ η i = Sum.elim α β (e i)) ∧ siteAt γ η = siteAt α β ∘ e := by
  cases b
  · simp only [RowAxes,Bool.false_eq_true,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    have hl (i : Fin r) (j : Fin p) (hij : a i < j) : j ∈ Set.range a := by
      have hj := h (.inl i) (.inl j) ((Nat.le_add_right _ _).trans (site_spacing hα hij))
      simpa [Set.mem_range,Sum.exists] using hj
    have hr (i : Fin t) (j : Fin q) (hij : d i < j) : j ∈ Set.range d := by
      have hj := h (.inr i) (.inr j) ((Nat.le_add_right _ _).trans (site_spacing hβ hij))
      simpa [Set.mem_range,Sum.exists] using hj
    refine ⟨α ∘ a, β ∘ d,(fun _ _ h ↦ hα (ha.monotone h)),(fun _ _ h ↦ hβ (hd.monotone h)),
      fun i ↦ by cases i <;> rfl,?_⟩
    funext i
    cases i with
    | inl j => exact suffix_site ha hl α j
    | inr j => exact suffix_site hd hr β j
  · simp only [RowAxes,↓reduceIte] at he
    obtain ⟨a,d,ha,hd,rfl⟩ := he
    have hl (i : Fin r) (j : Fin q) (hij : a i < j) : j ∈ Set.range a := by
      have hj := h (.inl i) (.inr j) ((Nat.le_add_right _ _).trans (site_spacing hβ hij))
      simpa [Set.mem_range,Sum.exists] using hj
    have hr (i : Fin t) (j : Fin p) (hij : d i < j) : j ∈ Set.range d := by
      have hj := h (.inr i) (.inl j) ((Nat.le_add_right _ _).trans (site_spacing hα hij))
      simpa [Set.mem_range,Sum.exists] using hj
    refine ⟨β ∘ a, α ∘ d,(fun _ _ h ↦ hβ (ha.monotone h)),(fun _ _ h ↦ hα (hd.monotone h)),
      fun i ↦ by cases i <;> rfl,?_⟩
    funext i
    cases i with
    | inl j => exact suffix_site ha hl β j
    | inr j => exact suffix_site hd hr α j

/-- The entries omitted from either row lie strictly above every
retained site. In particular the two site multiplicities and the
numbers of smaller sites used in the content formula are unchanged. -/
theorem restrict_weights (hα : Antitone α) (hβ : Antitone β)
    (he : RowAxes b e) (hS : IsLowerSet S)
    (hsel : ∀ i, content (sites α β) (siteAt α β i) ∈ S ↔ i ∈ Set.range e) :
    ∃ (γ : Weight r) (η : Weight t), Antitone γ ∧ Antitone η ∧
      (∀ i, Sum.elim γ η i = Sum.elim α β (e i)) ∧
      siteAt γ η = siteAt α β ∘ e ∧
      ∀ i, content (sites γ η) (siteAt γ η i) = content (sites α β) (siteAt α β (e i)) := by
  have below (i) (j) (h : siteAt α β j ≤ siteAt α β (e i)) : j ∈ Set.range e :=
    (hsel j).mp (hS (content_monotone_on_sites hα hβ
      (site_mem α β j) (site_mem α β (e i)) h) ((hsel (e i)).mpr ⟨i,rfl⟩))
  obtain ⟨γ,η,hγ,hη,hw,hs⟩ := rows_of_order hα hβ he below
  refine ⟨γ,η,hγ,hη,hw,hs,fun i ↦ ?_⟩
  let P (y : ℕ) := content (sites α β) y ∈ S
  have hsites : sites γ η = (sites α β).filter P := by
    have hm := CartanData.filter_axes (siteAt α β) P e he.injective hsel
    rw [all_sites,← hs,all_sites] at hm
    exact hm.symm
  rw [hs, Function.comp_apply,hsites]
  let y := siteAt α β (e i)
  have hy : P y := (hsel (e i)).mpr ⟨i,rfl⟩
  have heq : ((sites α β).filter P).filter (· < y) =
      (sites α β).filter (· < y) := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hp (h : z < y) : P z :=
      hS (content_monotone_on_sites hα hβ hz (site_mem α β (e i)) h.le) hy
    by_cases h : z < y
    · simp [h,hp h]
    · simp [h]
  unfold content
  rw [heq,Multiset.count_filter_of_pos hy]

end LowerAxes
end ClassicalFPP.SectionFive
