import SharedGK.Modules.Basic
import AlgebraicFPP.CompactFactorCoordinates
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.ProductRationalOccurrences
import AlgebraicFPP.CompactRealization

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

/-- An occurring copy has the same weights for the projected Cartan. -/
theorem HighestAlong.of_occurs
    {π : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)}
    {δ μ : CompactType A₁} {ξ : C.Weight}
    (h : HighestAlong C π δ ξ) (ho : δ.Occurs μ.action) : HighestAlong C π μ ξ := by
  letI := δ.action
  letI := μ.action
  obtain ⟨f,hf⟩ := ho
  have hi := ClassicalFPP.simple_hom_injective δ.action μ.action δ.simple.2 f hf
  obtain ⟨v,hv,hw,hp⟩ := h
  have he (X) : tangent μ.action (π X) (f v) = f (tangent δ.action (π X) v) :=
    rationalLinearMap_tangent δ.action μ.action f.toLinearMap f.map_coact (π X) v
  refine ⟨f v,fun hz ↦ hv (hi (hz.trans (map_zero f).symm)),?_,?_⟩
  · intro T
    rw [he,hw,map_smul]
  · intro Y hY
    rw [he,hp Y hY,map_zero]

variable (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
  [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- A product type occurring on the specified residual type determines
the contribution of the complementary compact factor to its weight. -/
theorem complementary_weight
    (K : ABPTV.CompactRealization A₁) (L : ABPTV.CompactRealization A₂)
    {θ : LeviCompactType B} {ξ : C.Weight} {μ : CompactType A₁}
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : RationalRepresentation A₂ V)
    (hθ : C.IsLeviHighestWeight θ ξ)
    (h : (on_product φ θ).Occurs (productRationalTensor μ.action c)) :
    ∃ (σ : CompactType A₂) (ζ : C.Weight),
      HighestAlong C (second φ) σ ζ ∧ ξ = extendedWeight C φ μ + ζ := by
  obtain ⟨δ,σ,F,hF⟩ := productCompactType_rational_tensor_isomorphism
    K.complexPoints L.complexPoints K.separating L.separating (on_product φ θ)
  have ho := ((occurs_productRationalTensor_iff K.complexPoints L.complexPoints
    K.separating L.separating δ σ (on_product φ θ) F hF μ.action c).mp h).1
  obtain ⟨ζ,hζ⟩ := second_highest C φ σ
  have hd := extendedWeight_highest C φ δ
  have hμ := HighestAlong.of_occurs C hd ho
  refine ⟨σ,ζ,hζ,?_⟩
  rw [extendedWeight_eq C φ hμ]
  exact sum_of_selected_type C φ hθ (show IsRationalProductCompactType δ σ (on_product φ θ)
    from ⟨F,hF⟩) hd hζ

end ClassicalFPP.SectionThree.CompactFactors
