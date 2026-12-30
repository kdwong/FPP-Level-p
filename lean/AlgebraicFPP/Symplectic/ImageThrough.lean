import ClassicalFPP.AlgebraicKnappStein
import SharedGK.Subquotients.Subobjects

/-! The image of a composite through an intermediate algebraic module. -/
noncomputable section
open CategoryTheory
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
universe u
variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X Y Z : Representations.{u} P}

/-- If an intertwining operator factors through a module, its image
is a quotient of a submodule of the intermediate module. -/
theorem intertwinerImage_subquotient_of_factorization (a : X ⟶ Z) (f : X ⟶ Y) (j : Y ⟶ Z)
    (h : a = f ≫ j) : IsSubquotient (intertwinerImage a) Y := by
  subst a
  let _ := X.coaction
  let _ := Y.coaction
  let _ := Z.coaction
  let I := stableImage (morphism_intertwines f)
  let J := stableImage (morphism_intertwines (f ≫ j))
  let i : I.asGK ⟶ Y := ofMap I.inclusion I.inclusion_intertwines
  have hr (y : I.asGK.V) : linearMap j (I.inclusion y) ∈ J.carrier.carrier := by
    obtain ⟨x, hx⟩ := intertwinerToImage_surjective f y
    change linearMap (intertwinerToImage f) x = y at hx
    rw [← hx]
    exact TauCeti.Comodule.Hom.mem_range.mpr ⟨x, rfl⟩
  let v : I.asGK.V →ₗ[ℂ] J.asGK.V :=
    ((linearMap j).comp I.inclusion).codRestrict J.carrier.carrier hr
  have hv : I.asGK.Intertwines J.asGK v :=
    intertwines_of_injective_comp J.inclusion_intertwines Subtype.val_injective
      (morphism_intertwines (i ≫ j))
  refine ⟨I.asGK, i, ofMap v hv, Subtype.val_injective, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := intertwinerToImage_surjective (f ≫ j) z
  exact ⟨linearMap (intertwinerToImage f) x, hx⟩

end ClassicalFPP.Representations
