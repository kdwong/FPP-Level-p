import ClassicalFPP.SectionFourDeformationByFactors
import AlgebraicFPP.SelectedCompactSummand

/-! The long image after projection to a summand of a tempered induction. -/
noncomputable section
open CategoryTheory Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.Representations
open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {X Y Z : Representations.{0} P}

/-- Projection on the source preserves the image of the restricted
operator, with equality of the two quotient maps under the isomorphism. -/
theorem projected_long_iso (i : Y ⟶ X) (q : X ⟶ Y) (h : i ≫ q = 𝟙 Y) (a : X ⟶ Z) :
    ∃ e : intertwinerImage ((q ≫ i) ≫ a) ≅ intertwinerImage (i ≫ a),
      intertwinerToImage ((q ≫ i) ≫ a) ≫ e.hom = q ≫ intertwinerToImage (i ≫ a) := by
  have hq : Function.Surjective (linearMap q) :=
    fun y ↦ ⟨linearMap i y,LinearMap.congr_fun (congrArg linearMap h) y⟩
  let D := fun f : X ⟶ Z ↦ ∃ e : intertwinerImage f ≅ intertwinerImage (i ≫ a),
    intertwinerToImage f ≫ e.hom = q ≫ intertwinerToImage (i ≫ a)
  have he : D (q ≫ (i ≫ a) ≫ 𝟙 Z) :=
    exists_intertwinerImageIso_of_factorization q (i ≫ a) (𝟙 Z) hq (fun _ _ e ↦ e)
  rw [Category.comp_id,← Category.assoc] at he
  exact he

/-- Only the image on the selected summand must be simple and retain
the prescribed compact type. No other summand enters the assertion. -/
theorem projected_long_retains (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (μ : CompactType A) (i : Y ⟶ X) (q : X ⟶ Y) (h : i ≫ q = 𝟙 Y) (a : X ⟶ Z)
    (hs : (intertwinerImage (i ≫ a)).IsIrreducible)
    (ho : μ.Occurs (intertwinerImage (i ≫ a)).coaction) :
    (intertwinerImage ((q ≫ i) ≫ a)).IsIrreducible ∧
      (letI := μ.action
       letI := X.coaction
       ∃ (f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) X.V) (v : Fin μ.dim → ℂ),
         linearMap ((q ≫ i) ≫ a) (f v) ≠ 0) := by
  obtain ⟨e,he⟩ := projected_long_iso i q h a
  refine ⟨irreducible_pullback_iso e hs,?_⟩
  let := μ.action
  let := X.coaction
  let := (intertwinerImage (i ≫ a)).coaction
  obtain ⟨f,hf⟩ := ho
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext hn)
  let b := (q ≫ i) ≫ a
  have hsurj : Function.Surjective (linearMap (intertwinerToImage b ≫ e.hom)) := by
    rw [show intertwinerToImage b ≫ e.hom = _ from he]
    exact (intertwinerToImage_surjective _).comp
      (fun y ↦ ⟨linearMap i y,LinearMap.congr_fun (congrArg linearMap h) y⟩)
  obtain ⟨j,hj⟩ := postcompose_surjective hred
    (toComoduleHom (morphism_intertwines (intertwinerToImage b ≫ e.hom))) hsurj f
  refine ⟨j,v,fun hz ↦ hv ?_⟩
  have ht : linearMap (intertwinerToImage b) (j v) = 0 := by
    rw [← LinearMap.mem_ker,ker_intertwinerToImage]
    exact hz
  have he' : linearMap e.hom (linearMap (intertwinerToImage b) (j v)) = f v :=
    DFunLike.congr_fun hj v
  rw [← he',ht,map_zero]

end ClassicalFPP.Representations
