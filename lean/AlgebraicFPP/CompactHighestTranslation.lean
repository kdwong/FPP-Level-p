import AlgebraicFPP.CompactTranslation
import AlgebraicFPP.TangentHighestEquiv

/-! A rational character is determined by the shift between two highest weights on a factor. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

open TauCeti.Comodule SectionFour
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
local notation "Bₐ" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (Bₐ)
variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)

variable {A₀ B₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B₀] [HopfAlgebra ℂ B₀]
  {P₀ : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P₀ B₀}
  {D : CompactWeightData P₀} (C : BottomLayerCartan D Q)

include R hc in
theorem translated_of_highest (γ : PairConjugation P) (ℓ : g →ₗ⁅ℂ⁆ ℂ)
    (hℓ : ∀ x, ℓ (γ.lie x) = -conj (ℓ x))
    (δ τ : CompactType A)
    (π : AlgebraicGroupLieAlgebra ℂ B₀ →ₗ⁅ℂ⁆ 𝔨) (hπ : Function.Surjective π)
    (ξ : C.Weight)
    (hδ : C.TangentHighest
      ((shiftedAction (compactAction δ) (ℓ.comp P.inclusion)).comp π) ξ)
    (hτ : C.TangentHighest ((compactAction τ).comp π) ξ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : RationalRepresentation A V)
    (ho : τ.Occurs d) :
    ∃ χ : PairCharacter P, χ.differential = ℓ ∧ χ.IsUnitary γ ∧
      (δ.translated χ.value).Occurs d := by
  letI := δ.action
  letI := τ.action
  have h₁ := shifted_simple R.separates hc δ.simple π hπ (ℓ.comp P.inclusion)
  have h₂ := shifted_simple R.separates hc τ.simple π hπ 0
  rw [shiftedAction_zero] at h₂
  obtain ⟨e,he⟩ := C.equiv_of_tangent_highest _ _ h₁ h₂ ξ hδ hτ
  refine translated_of_equiv hc γ ℓ hℓ δ τ e ?_ d ho
  intro X v
  obtain ⟨Y,rfl⟩ := hπ X
  exact he Y v

end ClassicalFPP.CompactFactor
