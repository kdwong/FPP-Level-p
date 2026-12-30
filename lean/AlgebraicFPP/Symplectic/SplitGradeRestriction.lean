import AlgebraicFPP.Symplectic.SubalgebraRestrictionCover
import ClassicalFPP.SectionFourContentStagesAmbient
import AlgebraicFPP.AlgebraicCover

/-! If two diagonal gradings are odd functions of one another then
the identity on the common Lie algebra identifies their compact actions. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


open RationalComodule

namespace Regrading

variable {n : ℕ} (c d : Fin n → ℝ)
  (hcd : ∀ i j, c i = c j → d i = d j) (hdc : ∀ i j, d i = d j → c i = c j)
local notation "P" => originalGradedLeviPair n c
local notation "Q" => originalGradedLeviPair n d
local notation "φ" => contentCompactComplexStagesRestriction n c d hcd
local notation "ψ" => contentCompactComplexStagesRestriction n d c hdc
local notation "L" => originalGradedLevi n c
local notation "M" => originalGradedLevi n d
local notation "A" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

include hdc in
theorem coordinates_injective : Function.Injective (φ) :=
  coordinates_mono (compactLeviComplexRestriction n c) (compactLeviComplexRestriction n d)
    (φ) (ψ) (compactLeviComplexRestriction_surjective n d)
    (contentCompactComplexStagesRestriction_comp n c d hcd)
    (contentCompactComplexStagesRestriction_comp n d c hdc)

def lie (h₁ : L ≤ M) (h₂ : M ≤ L) : L ≃ₗ⁅ℂ⁆ M := sameLie (L) (M) h₁ h₂

def cover (h₁ : L ≤ M) (h₂ : M ≤ L) : AlgebraicCover (Q) (P) :=
  sameCover (L) (M) (P) (Q) (originalCompactLeviAmbientPair n c) (φ) h₁ h₂
    (coordinates_injective c d hcd hdc) (inferInstance : (P).Presentation).separates
    (originalGradedLeviPair_inclusion n c) (contentStagesAmbient_inclusion n c d hcd)
    (originalGradedLeviPair_adjoint n c) (contentStagesAmbient_adjoint n c d hcd)

end Regrading
end ClassicalFPP.SectionFour
