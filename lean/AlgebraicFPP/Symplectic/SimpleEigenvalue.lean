import ClassicalFPP.SelectedConstituentCommonSource

/-! An endomorphism of an irreducible ABPTV module with an eigenvector. -/

noncomputable section
open CategoryTheory
set_option autoImplicit false
namespace ClassicalFPP.Representations

open private injective_of_nonzero_from_irreducible from ClassicalFPP.SelectedConstituentCommonSource

universe u
variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X : Representations.{u} P}

/-- One eigenvector suffices, without any finiteness assumption on X. -/
theorem scalar_of_eigenvector (hX : X.IsIrreducible) (f : X ⟶ X) (c : ℂ)
    (v : X.V) (hv : v ≠ 0) (he : linearMap f v = c • v) :
    f = c • 𝟙 X := by
  have hz : f + (-c) • 𝟙 X = 0 := by
    by_contra hn
    apply hv
    apply injective_of_nonzero_from_irreducible hX _ hn
    rw [map_zero,linearMap_add, LinearMap.add_apply, linearMap_smul,
      LinearMap.smul_apply, linearMap_id, LinearMap.id_apply, he, neg_smul, add_neg_cancel]
  rw [neg_smul,← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

end ClassicalFPP.Representations
