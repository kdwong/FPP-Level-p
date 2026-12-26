import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.RationalCompactCompleteReducibility

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "M" Y => @Hom ℂ A (Fin δ.dim → ℂ) (GKModule.V Y) _ _ _ _ _ _ δ.action _ _
  (GKModule.coaction Y)

def compactLiftHomEquiv (Y : GKModule.{u} P.pairCoordinates) :
    (T ⟶ (R).obj Y) ≃ₗ[ℂ] M Y := by
  letI := δ.action
  letI := Y.coaction
  letI := (T).coaction
  let Y₀ := (R).obj Y
  letI : TauCeti.Comodule ℂ A Y₀.V := Y₀.coaction
  let e : (T).V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  let d : Y₀.V ≃ₗ[ℂ] Y.V := LinearEquiv.refl ℂ _
  have hd : d.toLinearMap.rTensor A ∘ₗ Y₀.coact = Y.coact ∘ₗ d.toLinearMap := by
    change (LinearMap.id : Y.V →ₗ[ℂ] Y.V).rTensor A ∘ₗ Y.coact = Y.coact ∘ₗ LinearMap.id
    rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id]
  exact (fullCompactHomEquiv (P.compactLiePair_full C.ambientPoints) (T) Y₀).trans
    (linearEquivComoduleHomCongr e d (transportHom δ.action e).map_coact hd)

/-- Every compact type of the selected subquotient occurs in the
entire cohomologically induced module. -/
theorem exists_selectedCompactTypeHom
    (Z : GKModule.{u} Q.leviPair) {X : HarishChandraAction P V}
    (F : BottomLayerSubquotient Q Z X)
    (δ : CompactType A₀) (hocc : δ.Occurs X.compactAction) :
    ∃ k : P.compactTypePairLift C.ambientPoints δ ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z),
      k ≠ 0 := by
  let I := Q.rightCohomologicalInduction Q.degree Z
  letI := δ.action
  letI := F.source.coaction
  letI := X.compactAction
  letI := I.coaction
  obtain ⟨f, hf⟩ := hocc
  obtain ⟨g, hg⟩ := postcompose_surjective C.ambient_isLinearlyReductive
    (toComoduleHom (morphism_intertwines F.quotient)) F.surjective f
  let j := (toComoduleHom (morphism_intertwines F.inclusion)).comp g
  have hj : j ≠ 0 := by
    intro hz
    have hg₀ : g = 0 := by
      apply Hom.ext
      intro v
      apply F.injective
      change j v = linearMap F.inclusion 0
      rw [hz, Hom.zero_apply, map_zero]
    rw [hg₀, map_zero] at hg
    exact hf (congrArg Hom.toLinearMap hg.symm)
  let ψ := C.compactLiftHomEquiv δ I
  let k := ψ.symm j
  have hk : k ≠ 0 := fun hz ↦ hj (ψ.symm.injective (hz.trans ψ.symm.map_zero.symm))
  exact ⟨k, hk⟩

end ClassicalFPP.BottomLayerCartan
