import SharedGK.Modules.Basic
import AlgebraicFPP.HighestAlongProjection

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree.CompactFactors

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₁ A₂ B : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]


variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    {P : CartanPair A₀ g₀} {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)
variable (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))

theorem inl_injective :
    Function.Injective (productCoordinateInl A₁ A₂) := by
  have h : Function.LeftInverse (productCoordinateFst A₁ A₂) (productCoordinateInl A₁ A₂) :=
    fun z ↦ DFunLike.congr_fun (productCoordinateFst_inl A₁ A₂) z
  exact h.injective

private theorem inr_injective :
    Function.Injective (productCoordinateInr A₁ A₂) := by
  have h : Function.LeftInverse (productCoordinateSnd A₁ A₂) (productCoordinateInr A₁ A₂) :=
    fun z ↦ DFunLike.congr_fun (productCoordinateSnd_inr A₁ A₂) z
  exact h.injective

/-- The two weights on the common Cartan exist even when the angular
parameter lies on a wall. -/
theorem first_highest (δ : CompactType A₁) :
    ∃ ξ : C.Weight, HighestAlong C (first φ) δ ξ :=
  exists_highestAlong C (φ.symm.toBialgHom.comp (productCoordinateInl A₁ A₂))
    (φ.symm.injective.comp inl_injective) δ

theorem second_highest (σ : CompactType A₂) :
    ∃ ξ : C.Weight, HighestAlong C (second φ) σ ξ :=
  exists_highestAlong C (φ.symm.toBialgHom.comp (productCoordinateInr A₁ A₂))
    (φ.symm.injective.comp inr_injective) σ

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

theorem sum_of_selected_type {θ : LeviCompactType B} {μ : C.Weight}
    {δ : CompactType A₁} {σ : CompactType A₂} {ξ ζ : C.Weight}
    (hθ : C.IsLeviHighestWeight θ μ)
    (h : IsRationalProductCompactType δ σ (on_product φ θ))
    (hδ : HighestAlong C (first φ) δ ξ)
    (hσ : HighestAlong C (second φ) σ ζ) : μ = ξ + ζ := by
  apply C.leviHighestWeight_unique θ hθ
  have ht := highest_of_factors C φ hδ hσ _ h
  rwa [recover] at ht

end ClassicalFPP.SectionThree.CompactFactors
