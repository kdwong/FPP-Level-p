import SharedGK.Modules.Basic
import AlgebraicFPP.InducedFromShift
import AlgebraicFPP.OrthogonalUnitaryLift

/-! A descended irreducible factor supplies the required summand of the covering product. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.LeviCover
open CategoryTheory RationalComodule SectionFour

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

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A' l : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l] [LieAlgebra ℂ l]
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') l} [R' : P'.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P' p q}

open ClassicalFPP.SectionSix

theorem induced_of_descent (f : g₁ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (j : g₁ → g) (hj : ∀ x, M.map.lie (x,0) = j x)
    (hw : Nontrivial W.V) (N : UnitaryMatrixCoordinates F)
    (std : N.IsStandard) (cls : N.SummandRules)
    (u : ℝ) (d : UnitaryBlockDatum p q)
    (hd : PlaneUnitaryDescent γ₁ J f N d u)
    (ha : ∀ (π : PairCover F.conjugation γ₁) (Y : Representations.{0} P'),
      (∀ x, N.lie (π.lie x) = f x) →
      Y.IsIrreducible → Y.IsHarishChandra → F.IsLowestOnModule Y d.lowestWeight →
      ∀ χ : PairCharacter P₁, χ.differential = N.shiftTrace π u →
        χ.IsUnitary γ₁ → (π.shifted χ Y ≅ J) → N.InInducedSeries d Y) :
    InducedUnitarySummand f j Z u d := by
  obtain ⟨π,Y,hπ,hi,hc,hl,χ,hdiff,hu,⟨e⟩⟩ := hd
  exact M.induced_summand f j hj hw N std cls u d π hπ χ hdiff Y hi hl e
    (ha π Y hπ hi hc hl χ hdiff hu e)

end ClassicalFPP.SectionSeven.LeviCover
