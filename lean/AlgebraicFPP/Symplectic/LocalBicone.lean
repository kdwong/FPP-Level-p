import AlgebraicFPP.Symplectic.LocalDecomposition
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Projection onto a finite set of irreducible summands. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X : Representations.{0} P}

/-- For a map from a finite-dimensional vector space, a finite family
of irreducible summands can be chosen whose sum contains the image. -/
theorem LocallyFiniteSum.fixes_map (hX : X.LocallyFiniteSum)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (φ : V →ₗ[ℂ] X.V) :
    ∃ (m : ℕ) (U : Fin m → Representations.{0} P) (b : Bicone U) (e : X ≅ b.pt),
      (∀ k, (U k).IsIrreducible) ∧
      (linearMap (∑ k, e.hom ≫ b.π k ≫ b.ι k ≫ e.inv)).comp φ = φ := by
  classical
  let v := Module.finBasis ℂ V
  obtain ⟨Y, j, p, hjp, ⟨m, U, a, ⟨ha⟩, hi, ⟨f⟩⟩, hfix⟩ :=
    hX _ (fun k ↦ φ (v k))
  let b : Bicone U :=
    { pt := X
      π := fun k ↦ p ≫ f.hom ≫ a.π k
      ι := fun k ↦ a.ι k ≫ f.inv ≫ j
      ι_π := by
        intro k l
        by_cases h : k = l
        · subst l
          simp [Category.assoc, reassoc_of% hjp] <;> rfl
        · simp [Category.assoc, reassoc_of% hjp, h] <;> rfl }
  refine ⟨m, U, b, Iso.refl X, hi, ?_⟩
  have hs := congrArg (fun z ↦ p ≫ f.hom ≫ z ≫ f.inv ≫ j) (IsBilimit.total ha)
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, Category.id_comp,
    Iso.hom_inv_id_assoc] at hs
  have ht : (∑ k, (Iso.refl X).hom ≫ b.π k ≫ b.ι k ≫ (Iso.refl X).inv) = p ≫ j := by
    simp only [b, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Category.assoc]
    exact hs
  rw [ht]
  apply v.ext
  exact hfix

end ClassicalFPP.Representations
