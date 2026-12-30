import ClassicalFPP.SectionSevenLeviCover

/-! The two components of the differential of a product covering. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.LeviCover
open RationalComodule SectionFour

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  (M : LeviCover Γ γ₁ γ₂ Z J W)

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)

/-- The inverse Lie algebra isomorphism determines both compact
projections of every lift. -/
theorem tangent_projections (Y : 𝔨) (X : 𝔨₀) (h : coordinateTangentMap M.map.coordinates X = Y) :
    P₁.inclusion (pr₁ X) = (M.map.lie.symm (P.inclusion Y)).1 ∧
    P₂.inclusion (pr₂ X) = (M.map.lie.symm (P.inclusion Y)).2 := by
  have he := M.map.inclusion X
  rw [h] at he
  have ht := congrArg M.map.lie.symm he
  rw [M.map.lie.symm_apply_apply] at ht
  exact ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩

end ClassicalFPP.SectionSeven.LeviCover
