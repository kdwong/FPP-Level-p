import AlgebraicFPP.HCObject
import AlgebraicFPP.ProductPresentation
import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.ProductCompactPoints

/-! Real direct products of Levi pairs and the algebraic action in product coordinates. -/

noncomputable section

open Langlands.HarishChandra Langlands.RealCoveringGroups
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3400
set_option Elab.async false

namespace ClassicalFPP.SectionThree

open SectionFour


variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]



/-- A product of real pairs, specified independently of any representation. -/
structure LeviProductCoordinates
    (Γ : PairConjugation P) (γ₁ : PairConjugation P₁) (γ₂ : PairConjugation P₂) where
  coordinates : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
  lie : (g₁ × g₂) ≃ₗ⁅ℂ⁆ g
  conjugation : PairConjugation (B := (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) (g := g₁ × g₂) (productPairCoordinates P₁ P₂)
  lie_conjugation : ∀ z, lie (conjugation.lie z) = Γ.lie (lie z)
  compact_conjugation : ∀ z, coordinates (Γ.coordinate.equiv z) =
    conjugation.coordinate.equiv (coordinates z)
  product_conjugation : ProductConjugationCompatibility γ₁ γ₂ conjugation
  inclusion : ∀ t, lie (((productPairCoordinates P₁ P₂)).inclusion t) =
    P.inclusion (coordinateTangentMap (A := B) (B := (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) coordinates.toBialgHom t)
  adjoint : ∀ (k : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) (z : g₁ × g₂),
    lie (atPoint k ((productPairCoordinates P₁ P₂)).adjoint z) =
      atPoint (k.comp coordinates.toBialgHom.toAlgHom) P.adjoint (lie z)

end ClassicalFPP.SectionThree
