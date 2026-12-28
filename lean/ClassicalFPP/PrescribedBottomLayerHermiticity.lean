import ClassicalFPP.SelectedCompactTypeHom
import ClassicalFPP.ComparisonImageBottomLayerPairing
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.CompactReferenceForms
import ClassicalFPP.RealPointHermitianPairForm

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation:max "M" Y:arg => @Hom ℂ A (Fin δ.dim → ℂ) (Langlands.HarishChandra.GK.V Y) _ _ _ _ _ _ δ.action _ _
  (Representations.coaction Y)

theorem compactLift_postcompose_bijective
    {Y Y' : Representations.{u} P.pairCoordinates} (a : Y ⟶ Y')
    (ha : letI := δ.action; letI := Y.coaction; letI := Y'.coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines a)))) :
    Function.Bijective (fun f : T ⟶ (R).obj Y ↦ f ≫ (R).map a) := by
  letI := δ.action
  letI := Y.coaction
  letI := Y'.coaction
  let e := C.compactLiftHomEquiv δ Y
  let e' := C.compactLiftHomEquiv δ Y'
  let p := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines a))
  have he (f : T ⟶ (R).obj Y) : e' (f ≫ (R).map a) = p (e f) :=
    Hom.ext (fun _ ↦ rfl)
  constructor
  · intro f g h
    apply e.injective
    apply ha.injective
    exact (he f).symm.trans ((congrArg e' h).trans (he g))
  · intro f
    obtain ⟨g, hg⟩ := ha.surjective (e' f)
    exact ⟨e.symm g, e'.injective ((he _).trans ((congrArg p (e.apply_symm_apply g)).trans hg))⟩

end ClassicalFPP.BottomLayerCartan
