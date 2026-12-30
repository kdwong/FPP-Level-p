import AlgebraicFPP.Symplectic.QuaternionicUpperRows

/-! Translation of content on the complementary rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFive.LowerAxes

/-- If all omitted sites lie strictly below a given retained site,
the change in its content is the number of omitted sites, counted
with multiplicity. -/
theorem content_filter (T : Multiset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (k : ℕ) (hk : P k) (hl : ∀ i ∈ T, ¬ P i → i < k) :
    content (T.filter P) k =
      content T k + ((T.filter (fun i ↦ ¬ P i)).card : ℝ) := by
  let U := T.filter P
  let V := T.filter (fun i ↦ ¬ P i)
  have h : U + V = T := Multiset.filter_add_not P T
  have hv : V.filter (· < k) = V := by
    apply Multiset.filter_eq_self.mpr
    intro i hi
    obtain ⟨hi,hn⟩ := Multiset.mem_filter.mp hi
    exact hl i hi hn
  have hcard : (T.filter (· < k)).card = (U.filter (· < k)).card + V.card := by
    calc
      _ = ((U + V).filter (· < k)).card := by rw [h]
      _ = _ := by rw [Multiset.filter_add,hv,Multiset.card_add]
  have hc : U.count k = T.count k := Multiset.count_filter_of_pos hk
  change content U k = content T k + (V.card : ℝ)
  unfold content
  rw [hc,hcard,Nat.cast_add]
  ring

variable {p q u v : ℕ} {α : Weight p} {β : Weight q} {S : Set ℝ}
  {f : Fin u ⊕ Fin v → Fin p ⊕ Fin q} {γ : Weight u} {η : Weight v}

/-- The positive contents of the complementary rows differ from
the original ones by one translation, so their fibres agree. -/
theorem upper_content (hα : Antitone α) (hβ : Antitone β) (hS : IsLowerSet S)
    (hf : RowAxes false f) (hs : siteAt γ η = siteAt α β ∘ f)
    (hsel : ∀ i, quaternionicContentCoordinates α β i ∉ S ↔ i ∈ Set.range f) :
    ∃ a : ℝ, ∀ i, quaternionicContentCoordinates γ η i =
      quaternionicContentCoordinates α β (f i) + a := by
  let T := sites α β
  let P := fun k ↦ content T k ∉ S
  have h : T.filter P = sites γ η := by
    have h' := CartanData.filter_axes (siteAt α β) P f hf.injective hsel
    rw [all_sites,← hs,all_sites] at h'
    exact h'
  refine ⟨((T.filter (fun i ↦ ¬ P i)).card : ℝ),fun i ↦ ?_⟩
  change content (sites γ η) (siteAt γ η i) =
    content T (siteAt α β (f i)) + _
  rw [← h,hs,Function.comp_apply]
  have hk : P (siteAt α β (f i)) := (hsel _).mpr ⟨i,rfl⟩
  apply content_filter T P _ hk
  intro n hn hnp
  by_contra! he
  have hle := content_monotone_on_sites hα hβ (site_mem α β (f i)) hn he
  exact hnp fun hmem ↦ hk (hS hle hmem)

end ClassicalFPP.SectionFive.LowerAxes
