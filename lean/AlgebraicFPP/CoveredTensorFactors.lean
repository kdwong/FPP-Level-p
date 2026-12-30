import AlgebraicFPP.CoveredAdmissible
import AlgebraicFPP.RationalProductDecomposition
import AlgebraicFPP.HCObject

/-! Irreducible tensor factors of a Harish-Chandra module pulled back
along a covering of real algebraic pairs. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open SectionFour SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}

variable {γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (g := g₁ × g₂)
    (productPairCoordinates P₁ P₂)}
  (F : PairCover (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (h := g₁ × g₂)
    (Q := productPairCoordinates P₁ P₂) Γ γ)

/-- A covering of the Levi group, respecting the real forms, supplies
the two irreducible modules. Injectivity of the coordinate map permits
a shared finite central kernel. -/
theorem PairCover.tensor_factors (hγ : ProductConjugationCompatibility (Q₁ := P₁) (Q₂ := P₂) γ₁ γ₂ γ)
    (Z : Representations.{0} P) (hi : Z.IsIrreducible) (hc : Z.IsHarishChandra) :
    ∃ (J : HC.{0} R₁.pair) (W : Representations.{0} P₂)
      (M : LeviCover Γ γ₁ γ₂ Z (ABPTV.inCoordinates R₁ J) W),
      CategoryTheory.Simple J ∧ W.IsIrreducible ∧ W.IsHarishChandra ∧
      M.map.lie = F.lie ∧ M.map.coordinates = F.coordinates := by
  let X := F.pull Z
  obtain ⟨U,W,hU,iU,hW,iW,T,hT,hL⟩ :=
    AlgebraicProduct.rational_factors P₁ P₂ X
      (F.pull_simple Z hi) (F.pull_admissible Z hc)
  let M : LeviCover Γ γ₁ γ₂ Z U W := ⟨γ,hγ,F,T,hT,hL⟩
  let J : HC.{0} R₁.pair := ⟨U,U.isHC_iff.mpr hU⟩
  exact ⟨J,W,M,(ABPTV.inCoordinates_simple R₁ J).mpr iU,iW,hW,rfl,rfl⟩

end ClassicalFPP.SectionSeven
