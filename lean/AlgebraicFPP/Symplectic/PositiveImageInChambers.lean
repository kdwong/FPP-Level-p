import AlgebraicFPP.Symplectic.ImageThrough
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection

/-! Occurrence of the selected simple constituent in all associated
standard modules through which the positive long operator factors. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {S T : Representations.{0} P.pairCoordinates} {δ : CompactType A₀}

theorem positive_image_in_chambers {ι : Type}
    (R : ι → Representations.{0} P.pairCoordinates)
    (L : S ⟶ T) (hf : ∀ i, ∃ (f : S ⟶ R i) (g : R i ⟶ T), L = f ≫ g)
    {U : Representations.{0} P.pairCoordinates} (j : U ⟶ S)
    (hl : D.IsLowest U.coaction δ) (hp : SectionThree.PositiveLanglandsImage D (j ≫ L)) :
    ∃ J : Representations.{0} P.pairCoordinates,
      J.IsIrreducible ∧ δ.Occurs J.coaction ∧ ∀ i, J.IsSubquotient (R i) := by
  refine ⟨_,hp.irreducible,hp.retainsLowest δ hl,fun i ↦ ?_⟩
  obtain ⟨f,g,h⟩ := hf i
  exact Representations.intertwinerImage_subquotient_of_factorization (j ≫ L) (j ≫ f) g
    (by rw [Category.assoc,h])

end ClassicalFPP.SectionFive

namespace ClassicalFPP.Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {J Y S : Representations.{0} P}

theorem IsSubquotient.transport_target (h : J.IsSubquotient S) (e : J ≅ Y) :
    Y.IsSubquotient S := by
  obtain ⟨N,i,q,hi,hq⟩ := h
  refine ⟨N,i,q ≫ e.hom,hi,fun y ↦ ?_⟩
  obtain ⟨v,hv⟩ := hq (linearMap e.inv y)
  refine ⟨v,?_⟩
  change linearMap e.hom (linearMap q v) = y
  rw [hv]
  exact LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) y

end ClassicalFPP.Representations
