import ClassicalFPP.FirstLevel
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section

namespace ClassicalFPP

/-- Finitely many cost values below any bound suffice; labels need not be unique. -/
theorem exists_minimum_of_finite_sublevels {ι : Type*} (s : Set ι) (c : ι → ℝ)
    (hs : s.Nonempty)
    (hf : ∀ r, {a ∈ c '' s | a ≤ r}.Finite) :
    ∃ i ∈ s, ∀ j ∈ s, c i ≤ c j := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨a, ⟨ha, hai⟩, hmin⟩ :=
    Set.exists_min_image {a ∈ c '' s | a ≤ c i} id (hf (c i))
      ⟨c i, ⟨⟨i, hi, rfl⟩, le_rfl⟩⟩
  obtain ⟨j, hj, rfl⟩ := ha
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  by_cases hki : c k ≤ c i
  · exact hmin (c k) ⟨⟨k, hk, rfl⟩, hki⟩
  · exact hai.trans (le_of_not_ge hki)

variable {K X ι : Type*} [Group K] [AddCommGroup X] [Module ℂ X]
  {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]

/-- Existence of a lowest occurring type, with every equality retained. -/
theorem exists_lowest_compact_type
    (types : (i : ι) → Representation ℂ K (F i))
    (ρ : Representation ℂ K X) (cost : ι → ℝ)
    (hne : ∃ i, Occurs (types i) ρ)
    (hf : ∀ r, {a ∈ cost '' {i | Occurs (types i) ρ} | a ≤ r}.Finite) :
    ∃ i, IsLowest types ρ cost i := by
  obtain ⟨i, hi, hmin⟩ := exists_minimum_of_finite_sublevels
    {i | Occurs (types i) ρ} cost hne hf
  exact ⟨i, hi, hmin⟩

end ClassicalFPP
