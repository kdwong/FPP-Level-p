import ClassicalFPP.SectionFiveContents
import ClassicalFPP.SplitSymplecticProjection

/-! The type C chamber projection in Lemma 5.1. -/

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.SectionFive

theorem exists_ordered_sites {p q : ℕ} (α : Weight p) (β : Weight q) :
    ∃ e : Fin (p + q) ≃ Fin p ⊕ Fin q,
      Antitone (fun i ↦ Sum.elim (site α) (site β) (e i)) := by
  let f : Fin (p + q) → ℕ := fun i ↦ Sum.elim (site α) (site β) (finSumFinEquiv.symm i)
  exact ⟨(Tuple.sort (α := OrderDual ℕ) f).trans finSumFinEquiv.symm,
    Tuple.monotone_sort (α := OrderDual ℕ) f⟩

/-- Truncation in the previously established type C projection is redundant. -/
theorem splitContent_eq_content {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) {B : ℕ} (hB : B ∈ sites α β) :
    splitSymplecticContent (sites α β) B = content (sites α β) B :=
  max_eq_right (by
    change 0 ≤ content (sites α β) B
    linarith [content_ge_half hα hβ hB])

theorem enumeration_sites {p q n : ℕ} (α : Weight p) (β : Weight q)
    (e : Fin n ≃ Fin p ⊕ Fin q) :
    Finset.univ.val.map (fun i ↦ Sum.elim (site α) (site β) (e i)) = sites α β := by
  change Finset.univ.val.map ((Sum.elim (site α) (site β)) ∘ e) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  change (Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr).map
    (Sum.elim (site α) (site β)) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

theorem ordered_sites_spacing {p q n : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (e : Fin n ≃ Fin p ⊕ Fin q)
    (hb : Antitone (fun i ↦ Sum.elim (site α) (site β) (e i))) :
    ∀ i j, i.val + 2 ≤ j.val →
      Sum.elim (site α) (site β) (e j) + 2 ≤ Sum.elim (site α) (site β) (e i) := by
  let b := fun i ↦ Sum.elim (site α) (site β) (e i)
  apply splitSymplecticSites_two_step_spacing b hb (fun i ↦ (e i).isLeft)
  intro i j hij he
  have hne : e i ≠ e j := fun h ↦ hij.ne (e.injective h)
  have hle := hb hij.le
  cases hi : e i with
  | inl u =>
    cases hj : e j with
    | inl v =>
      have huv : u ≠ v := fun h ↦ hne (by simpa [hi, hj, h])
      rcases lt_or_gt_of_ne huv with h | h
      · simpa [b, hi, hj] using site_spacing hα h
      · have h' := site_spacing hα h
        simp only [hi, hj, Sum.elim_inl] at hle
        omega
    | inr v => simp [hi, hj] at he
  | inr u =>
    cases hj : e j with
    | inl v => simp [hi, hj] at he
    | inr v =>
      have huv : u ≠ v := fun h ↦ hne (by simpa [hi, hj, h])
      rcases lt_or_gt_of_ne huv with h | h
      · simpa [b, hi, hj] using site_spacing hβ h
      · have h' := site_spacing hβ h
        simp only [hi, hj, Sum.elim_inr] at hle
        omega

/-- The formula in Lemma 5.1 is the Euclidean projection of the ordered
sites minus `(N,…,1)` onto the closed type C chamber. The stronger
Pythagorean inequality also proves uniqueness of this projection. -/
theorem content_projection {p q n : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (e : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hb : Antitone (fun i ↦ Sum.elim (site α) (site β) (e i))) :
    let b := fun i ↦ Sum.elim (site α) (site β) (e i)
    let c := fun i ↦ content (sites α β) (b i)
    Antitone c ∧ (∀ i, 1 / 2 ≤ c i) ∧
      ∀ z : Fin (n + 1) → ℝ, Antitone z → (∀ i, 0 ≤ z i) →
        (∑ i, (c i - ((b i : ℝ) - (n + 1) + i.val)) ^ 2) + (∑ i, (z i - c i) ^ 2) ≤
          ∑ i, (z i - ((b i : ℝ) - (n + 1) + i.val)) ^ 2 := by
  intro b c
  have hmem (i) : b i ∈ sites α β := by
    rw [← enumeration_sites α β e]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have he : splitSymplecticSiteProjection b = c := by
    funext i
    rw [splitSymplecticSiteProjection_eq_content b hb (ordered_sites_spacing hα hβ e hb),
      enumeration_sites α β e, splitContent_eq_content hα hβ (hmem i)]
  have h := splitSymplecticSiteProjection_spec b hb (ordered_sites_spacing hα hβ e hb)
  rw [he] at h
  exact ⟨h.1, fun i ↦ content_ge_half hα hβ (hmem i), h.2.2⟩

/-- Content is nondecreasing on the actual two-row site multiset. -/
theorem content_monotone_on_sites {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) :
    MonotoneOn (content (sites α β)) {B | B ∈ sites α β} := by
  intro B hB C hC hBC
  change B ∈ sites α β at hB
  change C ∈ sites α β at hC
  cases hn : p + q with
  | zero =>
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p; subst q
    simp [sites, rowSites] at hB
  | succ n =>
    let e₀ : Fin (n + 1) ≃ Fin p ⊕ Fin q := (finCongr hn.symm).trans finSumFinEquiv.symm
    let f := fun i ↦ Sum.elim (site α) (site β) (e₀ i)
    let e := (Tuple.sort (α := OrderDual ℕ) f).trans e₀
    have hb : Antitone (fun i ↦ Sum.elim (site α) (site β) (e i)) :=
      Tuple.monotone_sort (α := OrderDual ℕ) f
    have hc := (content_projection hα hβ e hb).1
    rw [← enumeration_sites α β e] at hB hC
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hB
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hC
    by_cases hij : j ≤ i
    · exact hc hij
    · have he := hb (lt_of_not_ge hij).le
      rw [le_antisymm hBC he]

end ClassicalFPP.SectionFive
