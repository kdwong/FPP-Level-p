import ClassicalFPP.SectionSevenTypeDescent
import ClassicalFPP.LeviHighestWeightComparison
import ClassicalFPP.SectionFourReductiveProductWitness

/-! Identification of the product type over a central quotient,
using equality of the original Levi highest weights. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {A₀ A₁ A₂ B g₀ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q}

theorem same_lifted_product {φ : B →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
    {hi : Function.Injective φ} {T U : LeviCompactType B} {χ : Dual ℂ D.h}
    {τ : CompactType A₁} {σ : CompactType A₂}
    (hT : C.IsLeviHighestWeight T χ) (hU : C.IsLeviHighestWeight U χ)
    (ht : IsRationalProductCompactType τ σ (liftedType φ hi T)) :
    IsRationalProductCompactType τ σ (liftedType φ hi U) := by
  let _ := T.action
  let _ := U.action
  obtain ⟨e,he⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight
    T.simple U.simple χ hT hU
  let f : Hom ℂ B (Fin T.dim → ℂ) (Fin U.dim → ℂ) := ⟨e.toLinearMap,he⟩
  let _ := productRationalTensor τ.action σ.action
  let _ := corestrictRationalComodule (C := B) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ T.action
  let _ := corestrictRationalComodule (C := B) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ U.action
  obtain ⟨E,hE⟩ := ht
  exact ⟨(corestrictHom (C := B) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ f).comp E,e.bijective.comp hE⟩

end ClassicalFPP.SectionSeven
