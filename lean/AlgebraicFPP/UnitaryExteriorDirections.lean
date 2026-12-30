import AlgebraicFPP.ExteriorAlgebraicCover
import AlgebraicFPP.UnitaryInductionStage
import AlgebraicFPP.CoverDirections
import AlgebraicFPP.CompactProductDirections
import AlgebraicFPP.UnitaryBlockDiagonal
import AlgebraicFPP.Symplectic.ReversedEntries

/-! Compact directions over a unitary block and their stability under conjugation. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D E h : Type}
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℂ D]
  [CommRing E] [HopfAlgebra ℝ E] [LieRing h] [LieAlgebra ℂ h]
  (Q : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D)
  (S : GKCoordinates (ℂ ⊗[ℝ] E) h) [W : S.Presentation]

local notation "J" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
variable {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [M.Presentation]
  (hc : ∀ z : ℂ ⊗[ℝ] (B ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)
  (hk : ∀ z : ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)

local notation "K₁" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)

theorem levi_real {x : g} (hx : x ∈ Q.levi) : F.conjugation.lie x ∈ Q.levi := by
  apply (Q.levi_entries _).mpr
  intro i j hij
  exact C.real_zero ((Q.levi_entries _).mp hx j i (Ne.symm hij))

theorem exterior_directions (π : AlgebraicCover P M)
    (X : AlgebraicGroupLieAlgebra ℂ (K₁)) :
    X ∈ (π.exterior S hk).directions (Q.stage.exterior S hc) ↔
      π.lie (M.inclusion (productCoordinateTangentEquiv A₁ E X).1) ∈ Q.levi := by
  rw [AlgebraicCover.directions_iff]
  let v := (π.exterior S hk).lie ((productPairCoordinates M S).inclusion X)
  change v ∈ LinearMap.range (productPairCoordinates Q.ambientPair S).inclusion.toLinearMap ↔ _
  rw [CompactFactor.product_compact_iff]
  have h₂ : v.2 ∈ LinearMap.range S.inclusion.toLinearMap :=
    ⟨(productCoordinateTangentEquiv A₁ E X).2,rfl⟩
  rw [and_iff_left h₂]
  change π.lie (M.inclusion (productCoordinateTangentEquiv A₁ E X).1) ∈
    LinearMap.range Q.ambientPair.inclusion.toLinearMap ↔ _
  rw [π.inclusion,Q.compact_block]

theorem exterior_real {γ : PairConjugation M} (π : SectionSeven.PairCover F.conjugation γ)
    (hγ : γ.coordinate = CoordinateConjugation.complexification A₁)
    (X : AlgebraicGroupLieAlgebra ℂ (K₁))
    (hX : X ∈ (π.algebraic.exterior S hk).directions (Q.stage.exterior S hc)) :
    (CoordinateConjugation.complexification (A₁ ⊗[ℝ] E)).tangent X ∈
      (π.algebraic.exterior S hk).directions (Q.stage.exterior S hc) := by
  rw [Q.exterior_directions] at hX ⊢
  rw [CompactFactor.first_conjugation,← hγ,← γ.inclusion]
  change π.lie (γ.lie _) ∈ Q.levi
  rw [π.lie_conjugation]
  exact Q.levi_real hX

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
