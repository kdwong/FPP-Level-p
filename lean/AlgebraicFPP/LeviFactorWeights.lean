import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CompactFactorVector
import ClassicalFPP.ExternalBottomLayer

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

/-- Highest weight of a compact factor, extended by zero on the other
factor. The map π is the differential of the projection to that factor. -/
def HighestAlong {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    (π : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (δ : CompactType A) (ξ : C.Weight) : Prop :=
  ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧
    (∀ T, tangent δ.action (π (C.tangent T)) v = ξ T • v) ∧
    ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
          tangent δ.action (π Y) v = 0

variable (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))

/-- The highest weight of an external tensor product is the sum of
the two extended highest weights on the common compact Cartan. -/
theorem highest_of_factors {δ : CompactType A₁} {σ : CompactType A₂}
    {ξ ζ : C.Weight}
    (hδ : HighestAlong C (first φ) δ ξ) (hσ : HighestAlong C (second φ) σ ζ)
    (T : CompactType (A₁ ⊗[ℝ] A₂)) (hT : IsRationalProductCompactType δ σ T) :
    C.IsLeviHighestWeight (productLeviCompactType φ T) (ξ + ζ) := by
  obtain ⟨v,hv,hvT,hvN⟩ := hδ
  obtain ⟨w,hw,hwT,hwN⟩ := hσ
  obtain ⟨u,hu,h⟩ := assemble φ hT v hv w hw
  refine ⟨u,hu,fun t ↦ h (C.tangent t) (ξ t) (ζ t) (hvT t) (hwT t),?_⟩
  intro Y hY
  exact (h Y 0 0 ((hvN Y hY).trans (zero_smul ℂ v).symm)
    ((hwN Y hY).trans (zero_smul ℂ w).symm)).trans (by rw [add_zero,zero_smul])

end ClassicalFPP.SectionThree.CompactFactors
