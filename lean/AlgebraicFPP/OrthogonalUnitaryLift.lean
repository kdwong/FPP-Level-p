import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalSummandCover
import ClassicalFPP.SectionFourProposition45Auxiliary

/-! Passage from the tensor factors of the orthogonal Levi to the
ordinary unitary group at the common translated lowest weight. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option Elab.async false
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven SectionThree SectionFour CategoryTheory

variable {p q : ℕ}
  {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]

section
variable {B₀ l₀ : Type} [CommRing B₀] [HopfAlgebra ℝ B₀] [LieRing l₀] [LieAlgebra ℂ l₀]
  {M₀ : GKCoordinates (ℂ ⊗[ℝ] B₀) l₀} [M₀.Presentation] (σ₀ : PairConjugation M₀)
  (Yₘ : Representations.{0} M₀) (f₀ : l₀ ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
  {F : UnitarySignatureContext P' p q} (N : UnitaryMatrixCoordinates F)
  (d : UnitaryBlockDatum p q) (u : ℝ)

/-- The irreducible unitary factor has the prescribed lowest weight
after passage to the covering group and twisting by the trace. -/
abbrev PlaneUnitaryDescent : Prop :=
  ∃ (π : PairCover F.conjugation σ₀) (Y : Representations.{0} P'),
    (∀ x, N.lie (π.lie x) = f₀ x) ∧ Y.IsIrreducible ∧ Y.IsHarishChandra ∧
    F.IsLowestOnModule Y d.lowestWeight ∧ ∃ χ : PairCharacter M₀,
      χ.differential = N.shiftTrace π u ∧ χ.IsUnitary σ₀ ∧
        Nonempty (π.shifted χ Y ≅ Yₘ)

theorem plane_descent_of_cover
    (h : ∃ π : PairCover F.conjugation σ₀, ∀ x, N.lie (π.lie x) = f₀ x)
    (H : ∀ π : PairCover F.conjugation σ₀, (∀ x, N.lie (π.lie x) = f₀ x) →
      ∃ Y : Representations.{0} P', Y.IsIrreducible ∧ Y.IsHarishChandra ∧
        F.IsLowestOnModule Y d.lowestWeight ∧ ∃ χ : PairCharacter M₀,
          χ.differential = N.shiftTrace π u ∧ χ.IsUnitary σ₀ ∧
            Nonempty (π.shifted χ Y ≅ Yₘ)) :
    PlaneUnitaryDescent σ₀ Yₘ f₀ N d u :=
  h.elim fun π hπ ↦ (H π hπ).elim fun Y hY ↦ ⟨π, Y, hπ, hY⟩

end

end ClassicalFPP.SectionSix
