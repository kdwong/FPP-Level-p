import AlgebraicFPP.UnitaryRelativeProduct
import AlgebraicFPP.InductionStageProduct
import AlgebraicFPP.UnitaryInductionStage
import AlgebraicFPP.InductionStageCover

/-! Comparison of the two parabolics on the common covering. -/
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

/-- Equality of the relative radical with the strictly off-block
part of the first summand, expressed in the common Lie algebra. -/
def RadicalMatch : Prop :=
  ∀ (x : Q.parabolic) (y : p₂),
    b.F.lie (c.F.lie.symm (x.val,y.val)) ∈ LinearMap.range N.radicalEmbedding ↔
      x.val ∈ Q.radical ∧ y = 0

theorem included_parabolic (x : Q.parabolic) (y : p₂) :
    (b.H.lie (c.H.lie.symm ((j) (x,y)))).val =
      b.F.lie (c.F.lie.symm (x.val,y.val)) := by
  let v : L.parabolic := c.H.lie.symm ((j) (x,y))
  have h : c.F.lie v.val = (x.val,y.val) := by
    rw [c.ambient_lie,c.parabolic_lie]
    exact congrArg Subtype.val (c.H.lie.apply_symm_apply ((j) (x,y)))
  change (b.H.lie v).val = _
  rw [← b.parabolic_lie,← b.ambient_lie,← h,c.F.lie.symm_apply_apply]

def relativeProduct (hr : Q.RadicalMatch S hc b c) : Q.RelativeProduct N h where
  lie := c.F.lie.symm.trans b.F.lie
  parabolic := (j).trans (c.H.lie.symm.trans b.H.lie)
  inclusion := Q.included_parabolic S hc b c
  kernel x y := by
    let z : N.parabolic := b.H.lie (c.H.lie.symm ((j) (x,y)))
    change N.projection z = 0 ↔ _
    have he : z.val = _ := Q.included_parabolic S hc b c x y
    rw [RelativeCoordinates.relative_kernel_iff (N := N),he,hr,
      RelativeCoordinates.projection_kernel_iff (Q := Q)]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
