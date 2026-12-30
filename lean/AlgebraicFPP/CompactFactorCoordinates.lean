import SharedGK.Modules.Basic
import AlgebraicFPP.ProductHighestDirection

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

/-- The highest weight on the first factor, pulled back to the
Cartan of the full Levi. -/
def extendedWeight (δ : CompactType A₁) : C.Weight :=
  Classical.choose (first_highest C φ δ)

theorem extendedWeight_highest (δ : CompactType A₁) :
    HighestAlong C (first φ) δ (extendedWeight C φ δ) :=
  Classical.choose_spec (first_highest C φ δ)

/-- The displacement in (4). The complementary factor has weight zero
in this difference. -/
def residualChange (δ τ : CompactType A₁) : C.Weight :=
  extendedWeight C φ τ - extendedWeight C φ δ

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

theorem extendedWeight_eq {δ : CompactType A₁} {ξ : C.Weight}
    (h : HighestAlong C (first φ) δ ξ) : extendedWeight C φ δ = ξ := by
  let f := φ.symm.toBialgHom.comp (productCoordinateInl A₁ A₂)
  have hi : Function.Injective f := φ.symm.injective.comp inl_injective
  exact C.leviHighestWeight_unique (projectedLeviType f hi δ)
    ((highestAlong_iff C f hi δ _).mp (extendedWeight_highest C φ δ))
    ((highestAlong_iff C f hi δ _).mp h)

/-- Replacing the first compact type changes the full highest weight
by the first weight difference alone. -/
theorem product_weight_change {θ : LeviCompactType B} {μ : C.Weight}
    {δ : CompactType A₁} {σ : CompactType A₂} (τ : CompactType A₁)
    (hθ : C.IsLeviHighestWeight θ μ)
    (h : IsRationalProductCompactType δ σ (on_product φ θ))
    (U : CompactType (A₁ ⊗[ℝ] A₂)) (hU : IsRationalProductCompactType τ σ U) :
    C.IsLeviHighestWeight (productLeviCompactType φ U) (μ + residualChange C φ δ τ) := by
  obtain ⟨ζ,hζ⟩ := second_highest C φ σ
  have he := sum_of_selected_type C φ hθ h (extendedWeight_highest C φ δ) hζ
  have hw : μ + residualChange C φ δ τ = extendedWeight C φ τ + ζ := by
    rw [he,residualChange]
    abel
  rw [hw]
  exact highest_of_factors C φ (extendedWeight_highest C φ τ) hζ U hU

end ClassicalFPP.SectionThree.CompactFactors
