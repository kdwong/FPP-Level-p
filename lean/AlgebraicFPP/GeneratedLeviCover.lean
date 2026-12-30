import AlgebraicFPP.CompactProductCover
import AlgebraicFPP.GeneratedCompact
import AlgebraicFPP.GeneratedConnected
import AlgebraicFPP.GeneratedLeviProduct

/-! Covering a real Levi by its two algebraically generated factors. -/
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
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] F}
  {U V : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))}

local notation "C₁" => ℂ ⊗[ℝ] coordinate U
local notation "C₂" => ℂ ⊗[ℝ] coordinate V

open SectionFour SectionSeven ABPTV
/-- Complementary commuting summands of the compact tangent algebra
with their real algebraic closures. -/
structure Splits (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] F)
    (U V : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))) : Prop where
  left : ∀ X, (∃ Y, coordinateTangentMap (restrict U) Y = X) ↔ X ∈ U
  right : ∀ X, (∃ Y, coordinateTangentMap (restrict V) Y = X) ↔ X ∈ V
  commute : ∀ D ∈ U, ∀ E ∈ V, ⁅D,E⁆ = 0
  disjoint : ∀ X ∈ U, X ∈ V → X = 0
  span : ∀ D, ∃ Y ∈ U, ∃ Z ∈ V, Y + Z = coordinateTangentMap r D

namespace Splits
variable (K : CompactRealization A)
  (L : Splits r U V) (a : LeviMap r U) (b : LeviMap r V)
  (hr : Function.Surjective r)
  [Algebra.FiniteType ℂ F] (hf : ∀ x : F, x*x = x → x = 0 ∨ x = 1)
  {g g₁ g₂ : Type} [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁] [FiniteDimensional ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] [FiniteDimensional ℂ g₂]
  {P : GKCoordinates F g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] coordinate U) g₁} [R₁ : P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] coordinate V) g₂} [R₂ : P₂.Presentation]

include K L hr hf in
/-- The covering of the given real Levi by its two factors. No
assumption on the intersection of their point groups is used. -/
theorem pair_cover (Γ : PairConjugation P) (γ₁ : PairConjugation P₁) (γ₂ : PairConjugation P₂)
    (h₁ : γ₁.coordinate = CoordinateConjugation.complexification (coordinate U))
    (h₂ : γ₂.coordinate = CoordinateConjugation.complexification (coordinate V))
    (hΓ : ∀ x, Γ.coordinate.equiv (r x) = r ((CoordinateConjugation.complexification A).equiv x))
    (j : (g₁ × g₂) ≃ₗ⁅ℂ⁆ g)
    (hj : ∀ x y, j (γ₁.lie x,γ₂.lie y) = Γ.lie (j (x,y)))
    (ht : ∀ D E, j (P₁.inclusion D,P₂.inclusion E) =
      P.inclusion (coordinateTangentMap a.hom D) + P.inclusion (coordinateTangentMap b.hom E)) :
    ∃ (γ : PairConjugation (B := ℂ ⊗[ℝ] (coordinate U ⊗[ℝ] coordinate V)) (g := g₁ × g₂)
      (productPairCoordinates P₁ P₂)) (T : PairCover (C := ℂ ⊗[ℝ] (coordinate U ⊗[ℝ] coordinate V)) (h := g₁ × g₂)
        (Q := productPairCoordinates P₁ P₂) Γ γ),
      ProductConjugationCompatibility (Q₁ := P₁) (Q₂ := P₂) γ₁ γ₂ γ ∧ T.lie = j := by
  have m : Multiplication a.hom b.hom :=
    ⟨((compact K U).product (compact K V)).algebraicPoints,a.commute b hr L.commute⟩
  have hi := m.pull_injective hf a.surjective b.surjective
    (a.complementary b hr L.left L.right L.disjoint L.span)
  exact m.pair_cover Γ γ₁ γ₂ h₁ h₂ (generated_connected U) (generated_connected V) hi
    (a.conjugation hr Γ.coordinate hΓ) (b.conjugation hr Γ.coordinate hΓ) j hj ht

end Splits

end ClassicalFPP.CompactFactor
