import AlgebraicFPP.CompactProductConnected
import AlgebraicFPP.ProductPresentation
import AlgebraicFPP.ConnectedPairCover
import ClassicalFPP.CompactProductMap
import ClassicalFPP.SectionSevenLeviCover
import ClassicalFPP.SectionFourSemilinearProduct
import ClassicalFPP.PairCoordinateAdjointTransport
import SharedGK.Modules.Structure

/-! The product covering of a real algebraic pair. -/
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

open Langlands.AlgebraicGeometry

variable {B A₁ A₂ : Type} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  {r : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₁)} {s : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₂)}

local notation "C₁" => (ℂ ⊗[ℝ] A₁)
local notation "C₂" => (ℂ ⊗[ℝ] A₂)
local notation "C₀" => (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
local notation "i₁" => productCoordinateInl A₁ A₂
local notation "i₂" => productCoordinateInr A₁ A₂
open SectionFour SectionSeven
namespace Multiplication

variable {g g₁ g₂ : Type} [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁] [FiniteDimensional ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] [FiniteDimensional ℂ g₂]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]
  (m : Multiplication r s)
local notation "W" => productPairCoordinates P₁ P₂

/-- Multiplication commutes with the real forms if the two
subgroup inclusions do. -/
theorem pull_conjugation (δ : CoordinateConjugation B)
    (hr : ∀ x, r (δ.equiv x) = (CoordinateConjugation.complexification A₁).equiv (r x))
    (hs : ∀ x, s (δ.equiv x) = (CoordinateConjugation.complexification A₂).equiv (s x))
    (x : B) :
    m.pull (δ.equiv x) =
      (CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂)).equiv (m.pull x) := by
  refine m.product.real_map δ (CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂)) ?_ ?_ x
  · intro y
    change (i₁) (r (δ.equiv y)) = _
    rw [hr]
    exact productCoordinateInl_conjugation A₁ A₂ _
  intro y
  change (i₂) (s (δ.equiv y)) = _
  rw [hs]
  exact productCoordinateInr_conjugation A₁ A₂ _

/-- For a connected compact product it suffices to check the
infinitesimal inclusions and the real forms. -/
theorem pair_cover (Γ : PairConjugation P) (γ₁ : PairConjugation P₁) (γ₂ : PairConjugation P₂)
    (h₁ : γ₁.coordinate = CoordinateConjugation.complexification A₁)
    (h₂ : γ₂.coordinate = CoordinateConjugation.complexification A₂)
    (k₁ : ∀ x : C₁, x*x = x → x = 0 ∨ x = 1)
    (k₂ : ∀ x : C₂, x*x = x → x = 0 ∨ x = 1)
    (hi : Function.Injective m.pull)
    (hr : ∀ x, r (Γ.coordinate.equiv x) = (CoordinateConjugation.complexification A₁).equiv (r x))
    (hs : ∀ x, s (Γ.coordinate.equiv x) = (CoordinateConjugation.complexification A₂).equiv (s x))
    (j : (g₁ × g₂) ≃ₗ⁅ℂ⁆ g)
    (hj : ∀ x y, j (γ₁.lie x,γ₂.lie y) = Γ.lie (j (x,y)))
    (ht : ∀ D E, j (P₁.inclusion D,P₂.inclusion E) =
      P.inclusion (coordinateTangentMap r D) + P.inclusion (coordinateTangentMap s E)) :
    ∃ (γ : PairConjugation (B := (C₀)) (g := g₁ × g₂) (productPairCoordinates P₁ P₂))
      (F : PairCover (C := (C₀)) (h := g₁ × g₂)
        (Q := productPairCoordinates P₁ P₂) Γ γ),
      ProductConjugationCompatibility (Q₁ := P₁) (Q₂ := P₂) γ₁ γ₂ γ ∧ F.lie = j := by
  have hc := product_connected (A₁ := A₁) (A₂ := A₂) m.points k₁ k₂
  have he (D : AlgebraicGroupLieAlgebra ℂ (C₀)) :
      j ((W).inclusion D) = P.inclusion (coordinateTangentMap (A := B) (B := (C₀)) m.pull D) := by
    rw [m.pull_tangent,map_add]
    exact ht _ _
  let κ := semilinearProdCongr γ₁.lie γ₂.lie
  let δ := CoordinateConjugation.complexification (A₁ ⊗[ℝ] A₂)
  have hκ (z : g₁ × g₂) : j (κ z) = Γ.lie (j z) := hj z.1 z.2
  obtain ⟨γ,F,hγ,hκ',hF⟩ := connected_pair_cover (B := B) (C := (C₀)) (h := g₁ × g₂)
    P (W) m.pull hi m.points hc j Γ δ κ hκ (m.pull_conjugation Γ.coordinate hr hs) he
  refine ⟨γ,F,⟨?_,?_⟩,hF⟩
  · intro p q
    rw [hγ,h₁,h₂]
    exact productPoint_real_conjugation A₁ A₂ p q
  intro x y
  rw [hκ']
  rfl

end Multiplication

end ClassicalFPP.CompactFactor
