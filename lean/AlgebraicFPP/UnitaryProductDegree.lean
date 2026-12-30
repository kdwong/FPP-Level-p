import AlgebraicFPP.UnitaryProductKernel
import AlgebraicFPP.CoverCompactRange
import AlgebraicFPP.UnitaryRelativeDegree
import AlgebraicFPP.Symplectic.ProductCompactRange

/-! Preservation of the middle degree on a connected common covering. -/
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
variable {A₀ D₀ B₀ Q₀ l m : Type}
  [CommRing A₀] [HopfAlgebra ℂ A₀] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing Q₀] [HopfAlgebra ℂ Q₀]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {T : GKCoordinates A₀ l} [H : T.Presentation] {M : GKCoordinates B₀ m} [M.Presentation]
  {l₀ : Type} [LieRing l₀] [LieAlgebra ℂ l₀]
  {T₀ : GKCoordinates D₀ l₀} [T₀.Presentation] {N : RelativeNormalizedInductionData T T₀}
  {L : InductionStage M Q₀}
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₀)]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ Q₀)]

open RationalCoinduction SectionTen
variable (hc : ∀ z : ℂ ⊗[ℝ] (B ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)
  (b : StageCover N.stage L) (c : StageCover (Q.stage.exterior S hc) L)

local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "j" => productParabolicEquiv Q.parabolic (p₂)

include b c in
theorem degree_of_cover (hd : d.IsValid)
    (h₀ : ∀ z : B₀, z*z = z → z = 0 ∨ z = 1)
    (hr : Q.RadicalMatch S hc b c) :
    N.degree = d.inductionDegree := by
  apply (Q.relativeProduct S hc b c hr).degree hd
  intro x
  exact (b.F.compact_compare h₀ c.F (x,0)).trans (product_left_inclusion_range P S x)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
