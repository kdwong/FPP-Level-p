import AlgebraicFPP.FineParameter

/-! The central character on the Cartan of the lowest-type correspondence. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {X : HC.{0} R.pair}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)

/-- The parameter before coarsening represents the central character of the
original module. -/
theorem has_fine_character :
    HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter (C.fineParameter I h23)) :=
  ((C.atProjection I).selectedLevi h23).character_shift

/-- A central character on any other Cartan is compared as a character
of the centre of the same enveloping algebra. -/
theorem fine_character_eq
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter X.obj.lieAction χ) :
    Q.C.centralCharacter (C.fineParameter I h23) = χ := by
  letI : Nontrivial X.obj.V := I.irreducible.1
  obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
  apply AlgHom.ext
  intro z
  apply smul_left_injective ℂ hv
  exact (C.has_fine_character I h23 z v).symm.trans (hχ z v)

end ClassicalFPP.BottomLayerCartan
