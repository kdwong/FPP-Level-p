import SharedGK.Modules.Basic
import AlgebraicFPP.AngularInducingParameter
import AlgebraicFPP.Symplectic.SelectedParameter
import AlgebraicFPP.HCPrescribedLeviAdmissibilityAndUniqueness

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.BottomLayerCartan
open ABPTV RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [S : Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) {X : HC.{0} R.pair}

local notation "Rₗ" => ProperThetaStableParabolic.leviPresentation Q

variable (I : BottomLayerInput C X) (h23 : Theorem23Statement P)
local notation "Z" => I.selectedLevi h23

/-- An inducing realization at the specified shifted weight gives its
full central character on the intrinsic lowest-type correspondent. -/
theorem selected_character_of_inducing {ξ : Module.Dual ℂ Q.C.h}
    (h : C.IsInducingParameter X I.weight ξ) :
    Q.HasLeviInfinitesimalCharacter (Z).inducing (ξ - Q.rhoU) := by
  obtain ⟨Y,τ,hy,hτ,ho,⟨U⟩,hc⟩ := h
  let W := inCoordinates (Rₗ) Y
  have hw : (Z).lowestWeight = I.weight - C.noncompactShift :=
    eq_sub_iff_add_eq.mpr (Z).weight_shift.symm
  have ht : (Z).lowestType.Occurs W.coaction :=
    C.leviType_occurs_of_same_highestWeight W (Z).lowestType τ _
      (hw ▸ (Z).lowest.2.1) hτ ho
  obtain ⟨e⟩ := C.inducing_unique_of_occurrence I (Z) W
    ((inCoordinates_simple (Rₗ) Y).mp hy) ht U _ hc (inCoordinates_hc (Rₗ) Y)
  have hs : Representations.IsSubquotient (Z).inducing W :=
    ⟨(Z).inducing,e.hom,𝟙 _,Representations.injective_of_mono e.hom,fun v ↦ ⟨v,rfl⟩⟩
  obtain ⟨p,hp,hχ⟩ := hc
  exact ⟨p,hp,hs.hasInfinitesimalCharacter hχ⟩

end ClassicalFPP.BottomLayerCartan
