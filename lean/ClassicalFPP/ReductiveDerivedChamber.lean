import ClassicalFPP.RetainedLieResults

noncomputable section

set_option quotPrecheck false

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData

namespace ClassicalFPP.PositiveCartan

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [HasCentralRadical ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] [IsTriangularizable ℂ h g]

local notation "D" => derivedSeries ℂ g 1
local notation "hD" => h.comap (D).incl

local instance : (hD).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries h

local instance : IsKilling ℂ D := isKilling_derivedSeries

/-- Restriction identifies the roots of a reductive Cartan with those of
its intersection with the derived ideal, and preserves the root evaluations
at the positive element and its derived component. -/
theorem exists_derivedElement_rootComparison (H : h) :
    ∃ (HD : hD) (e : h.root ≃ (hD).root),
      (∀ (α : h.root) (X : hD), (e α).1 X = α.1 ⟨X.1.1, X.2⟩) ∧
      (∀ α : h.root, (e α).1 HD = α.1 H) := by
  obtain ⟨e, he⟩ := exists_rootEquiv_derivedCartan_of_hasCentralRadical h
  obtain ⟨z, hz, d, hd, hH⟩ := exists_mem_center_add_mem_cartan_comap h D
    (center_sup_derived_toSubmodule (K := ℂ) (L := g)) H
  let zH : h := ⟨z, center_le_of_isCartanSubalgebra h hz⟩
  let dH : h := ⟨d, hd⟩
  have hsum : H = zH + dH := Subtype.ext hH
  refine ⟨⟨d, hd⟩, e, he, fun α ↦ ?_⟩
  rw [he]
  change (α.1 : h →ₗ[ℂ] ℂ) dH = (α.1 : h →ₗ[ℂ] ℂ) H
  rw [hsum, map_add, show (α.1 : h →ₗ[ℂ] ℂ) zH = 0 from root_apply_center_eq_zero h α zH hz, zero_add]

end ClassicalFPP.PositiveCartan

