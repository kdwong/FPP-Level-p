import ClassicalFPP.CompactTypeExistence
import ClassicalFPP.LowestTypes

noncomputable section

namespace ClassicalFPP

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V] [Nontrivial V]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P) (ρ : RationalRepresentation A₀ V)

/-- Finite bounded sets of highest-weight costs imply existence of a lowest rational compact type. -/
theorem exists_lowest_rational_compact_type
    (hf : ∀ r, {a ∈ (fun p : CompactType A₀ × Module.Dual ℂ D.h ↦ D.cost p.2) ''
      {p | p.1.Occurs ρ ∧ D.IsHighestWeight p.1 p.2} | a ≤ r}.Finite) :
    ∃ τ, D.IsLowest ρ τ := by
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType ρ
  obtain ⟨μ, hμ⟩ := D.exists_highestWeight τ
  obtain ⟨⟨σ, ν⟩, ⟨hσ, hν⟩, hmin⟩ := exists_minimum_of_finite_sublevels
    {p : CompactType A₀ × Module.Dual ℂ D.h | p.1.Occurs ρ ∧ D.IsHighestWeight p.1 p.2}
    (fun p ↦ D.cost p.2) ⟨(τ, μ), hτ, hμ⟩ hf
  exact ⟨σ, hσ, ν, hν, fun η ξ hη hξ ↦ hmin (η, ξ) ⟨hη, hξ⟩⟩

end ClassicalFPP
