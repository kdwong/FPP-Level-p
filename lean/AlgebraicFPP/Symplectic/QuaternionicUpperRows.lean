import AlgebraicFPP.Symplectic.QuaternionicLowerSites
import ClassicalFPP.SectionFiveQuaternionicContentOrder

/-! Rows on the complement of a lower set of quaternionic contents. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive.LowerAxes

variable {p q : ℕ} {α : Weight p} {β : Weight q} {S : Set ℝ}

/-- On an initial segment, adding twice the number of omitted
indices to every entry preserves the original shifted sites. -/
theorem upper_row (hα : Antitone α) (c : Fin p → ℝ) (hc : Antitone c)
    (hS : IsLowerSet S) :
    ∃ (u : ℕ) (a : Fin u → Fin p) (γ : Weight u),
      StrictMono a ∧ Antitone γ ∧ site γ = site α ∘ a ∧
      ∀ i, c i ∉ S ↔ i ∈ Set.range a := by
  let F := Finset.univ.filter fun i ↦ c i ∉ S
  obtain ⟨u,hu,h⟩ : ∃ u ≤ p, ∀ i, c i ∉ S ↔ i.val < u := by
    by_cases hF : F.Nonempty
    · let k := F.max' hF
      have hk : c k ∉ S := (Finset.mem_filter.mp (F.max'_mem hF)).2
      refine ⟨k.val+1,k.isLt,fun i ↦ ⟨fun hi ↦ ?_,fun hi hmem ↦ ?_⟩⟩
      · have hle : i ≤ k := F.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
        exact Nat.lt_succ_of_le hle
      · have hle : i ≤ k := Nat.le_of_lt_succ hi
        exact hk (hS (hc hle) hmem)
    · refine ⟨0,Nat.zero_le _,fun i ↦ ⟨fun hi ↦ ?_,fun hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
      exact (hF ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim
  let a : Fin u → Fin p := fun i ↦ ⟨i.val,lt_of_lt_of_le i.isLt hu⟩
  have ha : StrictMono a := fun _ _ h ↦ h
  let γ : Weight u := fun i ↦ α (a i) + 2 * (p - u)
  refine ⟨u,a,γ,ha,fun _ _ hij ↦ Nat.add_le_add_right (hα (ha.monotone hij)) _,?_,?_⟩
  · funext i
    change α (a i) + 2 * (p-u) + 2 * (u-i.val) = α (a i) + 2 * (p-i.val)
    omega
  · intro i
    rw [h]
    exact ⟨fun hi ↦ ⟨⟨i.val,hi⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact j.isLt⟩

theorem upper_rows (hα : Antitone α) (hβ : Antitone β) (hS : IsLowerSet S) :
    ∃ (u v : ℕ) (f : Fin u ⊕ Fin v → Fin p ⊕ Fin q) (γ : Weight u) (η : Weight v),
      RowAxes false f ∧ Antitone γ ∧ Antitone η ∧ siteAt γ η = siteAt α β ∘ f ∧
      ∀ i, quaternionicContentCoordinates α β i ∉ S ↔ i ∈ Set.range f := by
  obtain ⟨u,a,γ,ha,hγ,h₁,h₂⟩ := upper_row hα _
    (quaternionicContentCoordinates_antitone_left hα hβ) hS
  obtain ⟨v,b,η,hb,hη,h₃,h₄⟩ := upper_row hβ _
    (quaternionicContentCoordinates_antitone_right hα hβ) hS
  refine ⟨u,v,Sum.map a b,γ,η,?_,hγ,hη,?_,?_⟩
  · simp only [RowAxes,Bool.false_eq_true,↓reduceIte]
    exact ⟨a,b,ha,hb,rfl⟩
  · funext i
    cases i with
    | inl i => exact congrFun h₁ i
    | inr i => exact congrFun h₃ i
  · rintro (i|i)
    · simpa [Set.mem_range,Sum.exists] using h₂ i
    · simpa [Set.mem_range,Sum.exists] using h₄ i

end ClassicalFPP.SectionFive.LowerAxes
