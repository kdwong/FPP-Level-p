import SharedGK.Modules.Basic
import ClassicalFPP.RationalFirstLevelTransport
import AlgebraicFPP.Symplectic.ProjectedMultiplicity

/-! Lowest compact types under transport of a projection. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A lowest type of the ambient representation remains lowest in
a direct summand when the transported projector is nonzero on that type. -/
theorem lowest_of_projected_frame
    {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    {P : CartanPair A g} [P.pairCoordinates.Presentation]
    (D : CompactWeightData P) (δ : CompactType A)
    {X₀ X V₀ V : Representations.{0} P.pairCoordinates}
    (p₀ : X₀ ⟶ V₀) (i₀ : V₀ ⟶ X₀) (p : X ⟶ V) (i : V ⟶ X)
    (hi₀ : Function.Injective (Representations.linearMap i₀))
    (hi : Function.Injective (Representations.linearMap i))
    (f : letI := δ.action; letI := X₀.coaction
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin δ.dim → ℂ) X₀.V)
    (hf : letI := δ.action; letI := X₀.coaction
      (Representations.linearMap p₀).comp f.toLinearMap ≠ 0)
    (j : letI := X₀.coaction; letI := X.coaction
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) X₀.V X.V)
    (hj : Function.Injective j)
    (hp : ∀ z, Representations.linearMap (p ≫ i) (j z) =
      j (Representations.linearMap (p₀ ≫ i₀) z))
    (hl : D.IsLowest X.coaction δ) : D.IsLowest V.coaction δ := by
  letI := δ.action
  letI := X₀.coaction
  letI := X.coaction
  letI := V.coaction
  obtain ⟨_, weight, hWeight, hMinimal⟩ := hl
  refine ⟨?_, weight, hWeight, ?_⟩
  · let g := (Representations.toComoduleHom (Representations.morphism_intertwines p)).comp (j.comp f)
    refine ⟨g, fun hzero ↦ hf ?_⟩
    refine LinearMap.ext fun z ↦ hi₀ (hj ?_)
    have hz : Representations.linearMap p (j (f z)) = 0 := LinearMap.congr_fun hzero z
    exact ((hp (f z)).symm.trans
      ((congrArg (Representations.linearMap i) hz).trans (map_zero _))).trans
        ((congrArg j (map_zero (Representations.linearMap i₀))).trans (map_zero j)).symm
  · intro σ weight' hσ hWeight'
    refine hMinimal σ weight' ?_ hWeight'
    letI := σ.action
    obtain ⟨g, hg⟩ := hσ
    let k := Representations.toComoduleHom (Representations.morphism_intertwines i)
    refine ⟨k.comp g, fun hzero ↦ hg ?_⟩
    exact LinearMap.ext fun z ↦ hi ((DFunLike.congr_fun hzero z).trans (map_zero k).symm)

end ClassicalFPP.SectionFive
