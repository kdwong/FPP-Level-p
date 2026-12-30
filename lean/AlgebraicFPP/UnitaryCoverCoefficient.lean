import AlgebraicFPP.UnitaryNormalizedTensor
import AlgebraicFPP.UnitaryCharacterProjection
import AlgebraicFPP.UnitaryProductKernel
import AlgebraicFPP.InductionStageTwist

/-! Action of the normalized product coefficient pulled to the covering. -/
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
variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] E)))
  (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
  (χ : PairCharacter M)
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S)

/-- The normalized product coefficient on the common parabolic,
twisted back by the ambient character. -/
abbrev coverCoefficient : Representations.{0} L.parabolicPair :=
  pairCharacterTwist (inversePairCharacter (L.parabolicCharacter χ))
    (c.H.pull (Q.stage.exteriorCoefficient S hc hJ (Q.normalized hB Z) Y))

theorem cover_coefficient_action (x : Q.parabolic) (y : p₂) (v : Z.V ⊗[ℂ] Y.V) :
    (Q.coverCoefficient S hc c hJ hB χ Z Y).action (c.H.lie.symm ((j) (x,y))) v =
      (show Z.V ⊗[ℂ] Y.V from
        (productPairTensor Q.leviPair S hJ Z Y).action (Q.projection x,y.val) v) +
      LinearMap.trace ℂ Q.radical (Q.radicalAction x) • v +
      (-χ.differential (c.F.lie.symm ((Q.projection x).val,y.val))) • v := by
  let w : L.parabolic := c.H.lie.symm ((j) (x,y))
  have hw : c.F.lie w.val = (x.val,y.val) := by
    rw [c.ambient_lie,c.parabolic_lie]
    exact congrArg Subtype.val (c.H.lie.apply_symm_apply ((j) (x,y)))
  have ht : χ.differential w.val = χ.differential (c.F.lie.symm ((Q.projection x).val,y.val)) :=
    (congrArg χ.differential ((c.F.lie.symm_apply_apply _).symm.trans
      (congrArg c.F.lie.symm hw))).trans
        (Q.character_projection (χ.differential.comp c.F.lie.symm.toLieHom) x y.val)
  let U := Q.stage.exteriorCoefficient S hc hJ (Q.normalized hB Z) Y
  refine (pairCharacterTwist_action (inversePairCharacter (L.parabolicCharacter χ))
    (c.H.pull U) w v).trans ?_
  change (show Z.V ⊗[ℂ] Y.V from U.action (c.H.lie w) v) + (-χ.differential w.val) • v = _
  have e : c.H.lie w = (j) (x,y) := c.H.lie.apply_symm_apply _
  rw [e,ht]
  exact congrArg (fun t : Z.V ⊗[ℂ] Y.V ↦ t +
    (-χ.differential (c.F.lie.symm ((Q.projection x).val,y.val))) • v)
    (Q.normalized_tensor_action S hB hJ hc Z Y x y v)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
