import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.RationalCompactCompleteReducibility

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

/-- If the Lie algebra of the smaller pair is the whole compact Lie algebra,
restriction identifies its intertwining space with the compact intertwining
space of the original coefficient. The underlying linear map is unchanged. -/
def restrictedCompactHomEquiv {B g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
      P.adjoint.coact.comp j.toLinearMap)
    (hfull : Function.Surjective Q.inclusion)
    (T : Representations.{u} Q) (Y : Representations.{u} P) :
    (T ⟶ (restrictLieFunctor j hj ha).obj Y) ≃ₗ[ℂ]
      linearIntertwiners T.coaction Y.coaction :=
  (fullCompactHomEquiv hfull T ((restrictLieFunctor j hj ha).obj Y)).trans
    (homAlongCoaction (a := T.coaction) rfl (inflate_coaction j hj ha Y))

end ClassicalFPP.Representations

namespace ClassicalFPP.CartanPair

universe u

/-- The compact multiplicity space of an ambient representation. -/
def compactRestrictionHomEquiv {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (T : Representations.{u} (P.compactLiePair hA))
    (Y : Representations.{u} P.pairCoordinates) :
    (T ⟶ (restrictLieFunctor P.k.incl
      (P.compactLiePair_inclusion hA) (P.compactLiePair_adjoint hA)).obj Y) ≃ₗ[ℂ]
      linearIntertwiners T.coaction Y.coaction :=
  restrictedCompactHomEquiv P.k.incl (P.compactLiePair_inclusion hA)
    (P.compactLiePair_adjoint hA) (P.compactLiePair_full hA) T Y

end ClassicalFPP.CartanPair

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
local notation "M" Y => @Hom ℂ A (Fin δ.dim → ℂ) (Langlands.HarishChandra.GK.V Y) _ _ _ _ _ _ δ.action _ _
  (Representations.coaction Y)

/-- Restricting to the compact Lie algebra identifies the multiplicity
space of the lifted type with the rational intertwining space. -/
def compactLiftHomEquivOfPoints (hA : AlgebraicPointsSeparate A)
    (Y : Representations.{u} P.pairCoordinates) :
    (P.compactTypePairLift hA δ ⟶ (restrictLieFunctor P.k.incl
      (P.compactLiePair_inclusion hA) (P.compactLiePair_adjoint hA)).obj Y) ≃ₗ[ℂ] M Y := by
  let T₀ := P.compactTypePairLift hA δ
  let e : T₀.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  have ht : T₀.coaction = transport δ.action e :=
    P.compactRationalModule_coaction hA (transport δ.action e)
  letI := δ.action
  letI := Y.coaction
  letI : TauCeti.Comodule ℂ A T₀.V := transport δ.action e
  have hd : (LinearMap.id : Module.End ℂ Y.V).rTensor A ∘ₗ Y.coact =
      Y.coact ∘ₗ LinearMap.id := by
    rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]
  exact ((P.compactRestrictionHomEquiv hA T₀ Y).trans
      (homAlongCoaction ht (b := Y.coaction) rfl)).trans
    (linearEquivComoduleHomCongr e (LinearEquiv.refl ℂ Y.V) (transportHom δ.action e).map_coact hd)

def compactLiftHomEquiv (Y : Representations.{u} P.pairCoordinates) :
    (T ⟶ (R).obj Y) ≃ₗ[ℂ] M Y :=
  compactLiftHomEquivOfPoints (P := P) δ C.ambientPoints Y

end ClassicalFPP.BottomLayerCartan
