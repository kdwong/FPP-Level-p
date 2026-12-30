import ClassicalFPP.SectionEightJunction

/-! The strict content boundary of the longest nonempty interval. -/
noncomputable section
open scoped Classical
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionEight.Longest

variable {ι : Type*} {S : Sites ι} {d : ℕ} {t : ℤ} (L : Longest S d t)

theorem outside_lower {i : ι} (hd : 0 < d) (hi : i ∉ Set.range L.index) :
    2 * (d : ℤ) + 2 ≤ S.radius i := by
  obtain ⟨ε,hε,hεt,hne⟩ := L.direction
  have h₁ := hne i
  have ht := L.bound
  have hh := L.outside hd hi
  have hs := S.sign i
  have := S.radius_nonneg i
  rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul] at h₁ hεt <;> omega

variable [Fintype ι]

theorem outside_minimal_single {i : ι} (hd : 0 < d) (hi : i ∉ Set.range L.index)
    (hr : S.radius i = 2 * (d : ℤ) + 2) : (S.tie i).card = 1 := by
  apply (S.small_iff_unique i).mpr
  intro j hj
  by_contra hji
  have hk : j ∉ Set.range L.index := by rw [L.range_iff]; omega
  obtain ⟨ε,hε,_,hne⟩ := L.direction
  have hi' := hne i
  have hj' := hne j
  have := L.outside hd hi
  have := L.outside hd hk
  have := S.sign i
  have := S.sign j
  have := L.bound
  have := S.spacing hji
  rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul] at hi' hj' <;> omega

theorem outside_content {i : ι} (hd : 0 < d) (hi : i ∉ Set.range L.index) :
    1 ≤ S.content i := by
  let E := Finset.univ.filter (fun k ↦ k ∉ Set.range L.index)
  have hm (k) : k ∈ E ↔ k ∉ Set.range L.index := by simp [E]
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image E S.radius ⟨i,(hm i).mpr hi⟩
  apply le_trans _ (S.content_mono (hmin i ((hm i).mpr hi)))
  have hj' := (hm j).mp hj
  have hr := L.outside_lower hd hj'
  have he : S.below j = Finset.univ.image L.index := by
    ext k
    rw [Sites.mem_below,Finset.mem_image]
    constructor
    · intro hk
      have : k ∈ Set.range L.index := by
        by_contra h
        exact hk.not_ge (hmin k ((hm k).mpr h))
      obtain ⟨a,rfl⟩ := this
      exact ⟨a,Finset.mem_univ _,rfl⟩
    rintro ⟨a,_,rfl⟩
    have := L.inside a
    omega
  have hb : (S.below j).card = d := by
    rw [he,Finset.card_image_of_injective _ L.injective,Finset.card_univ,Fintype.card_fin]
  have hc := S.cardinality j
  have ht := S.tie_bounds j
  have hs := L.outside_minimal_single hd hj'
  have h₂ : 2 ≤ S.twiceContent j := by
    unfold Sites.twiceContent
    by_cases hh : S.radius j = 2 * (d : ℤ) + 2
    · have := hs hh
      omega
    omega
  rw [Sites.content,le_div_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
  exact_mod_cast h₂

end ClassicalFPP.SectionEight.Longest
