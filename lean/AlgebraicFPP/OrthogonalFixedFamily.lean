import AlgebraicFPP.OrthogonalCutFixedPreimage

/-! Lifting a parametrized family of fixed vectors in an orthogonal summand. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g

open ABPTV
namespace OrthogonalCut
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "L₁" => block φ s (H)
local notation "L₂" => block φ sᶜ (H)
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)

variable (C : OrthogonalCut Q φ s)
  [P.pairCoordinates.Presentation] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)


include C K hP hk in
theorem fixed_family_range {g' X Y : Type} [LieRing g'] [LieAlgebra ℂ g']
    (f : (L₁) ≃ₗ⁅ℂ⁆ g') (θ' : g' → g')
    (ht : ∀ x y : L₁, y.val = complexificationLieEquiv P.theta x.val → f y = θ' (f x))
    (Z : X → Y → g') (hz : ∀ x y, θ' (Z x y) = Z x y)
    (M : GKCoordinates (ℂ ⊗[ℝ] A₁) (L₁))
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (restrict (U₁)) t))
    (x : X) (y : Y) : ∃ t, f (M.inclusion t) = Z x y :=
  C.fixed_factor_range K hP hk M hi f θ' ht _ (hz x y)

end OrthogonalCut
end ClassicalFPP.CompactFactor
