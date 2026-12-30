import AlgebraicFPP.Symplectic.InducingUniqueness
import AlgebraicFPP.RelativeStages
import AlgebraicFPP.FineCharacter

/-! One common Cartan parameter for the selected inducing module and
all the intermediate Levi subgroups. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan
open RationalComodule Representations

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement P)

local notation "Z" => I.selectedLevi h23

/-- The module selected at Q has the character obtained by restricting
the common parameter from the parabolic of the projected weight.
The identification of the two inducing modules uses uniqueness at the
prescribed compact type. It does not require equality of two choices of
representatives of their infinitesimal characters. -/
theorem selected_fine_character :
    Q.HasLeviInfinitesimalCharacter (Z).inducing (C.fineParameter I h23 - Q.rhoU) := by
  obtain ⟨Y,hY,hi,ho,hs,⟨S⟩⟩ := C.relative_constituent I h23
  obtain ⟨p,hp,hχ⟩ := C.relative_has_character I h23
  have hYχ : Q.HasLeviInfinitesimalCharacter Y (C.fineParameter I h23 - Q.rhoU) :=
    ⟨p,hp,hs.hasInfinitesimalCharacter hχ⟩
  obtain ⟨e⟩ := C.inducing_unique_of_occurrence I (Z) Y hi ho S _ hYχ hY
  have hs' : Representations.IsSubquotient (Z).inducing Y :=
    ⟨(Z).inducing,e.hom,𝟙 _,injective_of_mono e.hom,surjective_of_epi _⟩
  exact ⟨p,hp,hs'.hasInfinitesimalCharacter (hs.hasInfinitesimalCharacter hχ)⟩

/-- The same selected inducing module and lowest type, with the Cartan
representative determined by the projection of the lowest weight. -/
def selectedAtFineParameter : ABPTV.CorrespondingLeviDatum C X I.weight I.lambdaA :=
  { (Z) with
    parameter := C.fineParameter I h23 - Q.rhoU
    character := C.selected_fine_character I h23
    character_shift := by
      rw [sub_add_cancel]
      exact C.has_fine_character I h23 }

theorem selected_parameter_shift :
    (C.selectedAtFineParameter I h23).parameter + Q.rhoU = C.fineParameter I h23 :=
  sub_add_cancel _ _

/-- The same shifted representative is valid at every proper coarsening. -/
theorem selected_outer_stages : SectionSix.SingularizationAt X Q
    ((C.selectedAtFineParameter I h23).parameter + Q.rhoU) := by
  rw [C.selected_parameter_shift]
  exact C.outerStages I h23

end ClassicalFPP.BottomLayerCartan
