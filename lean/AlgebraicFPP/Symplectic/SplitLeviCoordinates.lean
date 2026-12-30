import AlgebraicFPP.Symplectic.SplitProductCoordinates
import ClassicalFPP.SectionFourContentLeviProductCompatibility
import AlgebraicFPP.Symplectic.SplitLevis

/-! A decomposition of the actual Levi pair with symplectic factor first. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained

open SectionTen WithConv
variable {n : ℕ} (c : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "e" => zeroFirstProductAxes c
local notation "u" => c ∘ (e).symm ∘ Sum.inl
local notation "v" => c ∘ (e).symm ∘ Sum.inr
local notation "hu" => zeroFirstProductAxes_zero_grading c
local notation "hsep" => fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij)
local notation "A₀" => compactLeviCoordinateAlgebra r (u)
local notation "Aₑ" => compactLeviCoordinateAlgebra k (v)
local notation "A" => compactSymplecticCoordinateAlgebra r
local notation "P" => originalGradedLeviPair n c
local notation "P₀" => originalGradedLeviPair r (u)
local notation "Pₑ" => originalGradedLeviPair k (v)
local notation "P₁" => (originalSymplecticCartanPair r).pairCoordinates
local notation "φ" => compactLeviProductComplexHopfEquiv c (e) (hsep)
local notation "Z" => zeroGradeCoordinateEquiv (u) (hu)
local notation "j" => zeroGradeLieEquiv (u) (hu)
local notation "E" => zeroFactorProductLieEquiv c

/-- The change of compact coordinates to the direct product. -/
def coordinates : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A ⊗[ℝ] Aₑ)) :=
  (φ).trans (productCoordinateCongrLeft A₀ Aₑ (Z))

theorem graded_product : Identifies (P) (productPairCoordinates (P₀) (Pₑ)) (φ)
    (contentLeviProductLieEquiv c (e) (zeroFirstProductAxes_abs_disjoint c)) where
  tangent t := originalGradedLevi_product_inclusion c (e) (hsep) t
  adjoint p x := originalGradedLevi_product_adjoint_atPoint c (e) (hsep) (toConv p) x

theorem identifies :
    Identifies (P) (productPairCoordinates (P₁) (Pₑ)) (coordinates c) (E) :=
  (graded_product c).followed_by
    (Identifies.on_first A₀ Aₑ A (P₀) (Pₑ) (P₁) (Z) (j)
      ⟨zeroGradePair_inclusion (u) (hu), zeroGradePair_adjoint (u) (hu)⟩)

end Retained

end ClassicalFPP.SectionFour
