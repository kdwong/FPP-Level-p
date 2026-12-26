import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! Order of content coordinates within the two compact symplectic factors. -/

namespace ClassicalFPP.SectionFive

variable {p q : ℕ} {α : Weight p} {β : Weight q}

private theorem left_site_mem_sites (i : Fin p) : site α i ∈ sites α β := by
  apply Multiset.mem_add.mpr
  left
  exact Multiset.mem_map.mpr
    ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

private theorem right_site_mem_sites (i : Fin q) : site β i ∈ sites α β := by
  apply Multiset.mem_add.mpr
  right
  exact Multiset.mem_map.mpr
    ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

theorem quaternionicContentCoordinates_antitone_left
    (hα : Antitone α) (hβ : Antitone β) :
    Antitone (fun i : Fin p ↦ quaternionicContentCoordinates α β (.inl i)) := by
  intro i j hij
  have hs : site α j ≤ site α i := by
    by_cases he : i = j
    · subst j
      rfl
    · have hlt : i < j := lt_of_le_of_ne hij he
      have hspacing := site_spacing hα hlt
      omega
  exact content_monotone_on_sites hα hβ
    (left_site_mem_sites j) (left_site_mem_sites i) hs

theorem quaternionicContentCoordinates_antitone_right
    (hα : Antitone α) (hβ : Antitone β) :
    Antitone (fun i : Fin q ↦ quaternionicContentCoordinates α β (.inr i)) := by
  intro i j hij
  have hs : site β j ≤ site β i := by
    by_cases he : i = j
    · subst j
      rfl
    · have hlt : i < j := lt_of_le_of_ne hij he
      have hspacing := site_spacing hβ hlt
      omega
  exact content_monotone_on_sites hα hβ
    (right_site_mem_sites j) (right_site_mem_sites i) hs

end ClassicalFPP.SectionFive
