import ClassicalFPP.PairHomTensorEvaluation
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.SelectedConstituentCommonSource
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- For a projective object, the evaluation image is contained in the image of
a morphism exactly when every map from the object lifts through that morphism. -/
theorem range_homTensorEvaluation_le_iff_surjective
    (T : Representations.{u} P) [Projective T] {Y X : Representations.{u} P} (b : Y ⟶ X) :
    LinearMap.range (homTensorEvaluation T X) ≤ LinearMap.range (linearMap b) ↔
    Function.Surjective (fun g : T ⟶ Y ↦ g ≫ b) := by
  constructor
  · intro h f
    let I := stableImage (morphism_intertwines b)
    let i : I.asGK ⟶ X := ofMap I.inclusion I.inclusion_intertwines
    let q := intertwinerToImage b
    have hq : q ≫ i = b := hom_ext rfl
    have hr : (linearMap f).range ≤ (linearMap i).range := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨y, hy⟩ := h ⟨f ⊗ₜ[ℂ] v, rfl⟩
      exact ⟨linearMap q y, (LinearMap.congr_fun (congrArg linearMap hq) y).trans hy⟩
    obtain ⟨l, hl⟩ := exists_factor_of_range_le i Subtype.val_injective f hr
    letI : Epi q := epi_of_surjective q (intertwinerToImage_surjective b)
    obtain ⟨g, hg⟩ := Projective.factors l q
    refine ⟨g, ?_⟩
    change g ≫ b = f
    rw [← hq, ← Category.assoc, hg, hl]
  · intro h
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
    | tmul f v =>
      obtain ⟨g, rfl⟩ := h f
      exact ⟨linearMap g v, rfl⟩

end ClassicalFPP.Representations
