import AlgebraicFPP.Symplectic.ExteriorCoefficient
import AlgebraicFPP.UnitaryNormalizedInflation
import AlgebraicFPP.InductionStageProduct
import AlgebraicFPP.UnitaryInductionStage

/-! The normalized action on the external tensor product with the whole second factor. -/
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
open RationalCoinduction SectionTen
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "j" => productParabolicEquiv Q.parabolic (p₂)
variable (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)

abbrev normalized (Z : Representations.{0} Q.leviPair) : Representations.{0} Q.parabolicPair :=
  (Q.relativeData hB).normalizedInflationFunctor.obj Z

theorem normalized_action (Z : Representations.{0} Q.leviPair)
    (x : Q.parabolic) (v : Z.V) :
    (Q.normalized hB Z).action x v = Z.action (Q.projection x) v +
      LinearMap.trace ℂ Q.radical (Q.radicalAction x) • v := by
  have he : LinearMap.trace ℂ Q.radical (Q.radicalAction x) =
      LinearMap.trace ℂ (Q.relativeData hB).radical.V ((Q.relativeData hB).radical.action x) :=
    (Q.relativeCoordinates hB).radical_trace x
  rw [he]
  exact (Q.relativeData hB).normalized_action_trace Z x v

open private ClassicalFPP.SectionFour.tensor_correction from AlgebraicFPP.Symplectic.ExteriorCoefficient

theorem normalized_tensor_action (hJ : AlgebraicPointsSeparate J)
    (hc : ∀ z : J, z*z = z → z = 0 ∨ z = 1)
    (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S)
    (x : Q.parabolic) (y : p₂) (v : Z.V ⊗[ℂ] Y.V) :
    (Q.stage.exteriorCoefficient S hc hJ (Q.normalized hB Z) Y).action ((j) (x,y)) v =
      (show Z.V ⊗[ℂ] Y.V from (productPairTensor Q.leviPair S hJ Z Y).action (Q.projection x,y.val) v) +
        LinearMap.trace ℂ Q.radical (Q.radicalAction x) • v := by
  let U := productPairTensor Q.parabolicPair (wholePair S) hJ (Q.normalized hB Z) (wholeModule S Y)
  change U.action ((j).symm ((j) (x,y))) v = _
  rw [(j).symm_apply_apply]
  refine ClassicalFPP.SectionFour.tensor_correction (U := Z.V) (V := Y.V) (U.action (x,y))
    ((productPairTensor Q.leviPair S hJ Z Y).action (Q.projection x,y.val)) _ ?_ v
  intro u w
  change (show Z.V from (Q.normalized hB Z).action x u) ⊗ₜ[ℂ] w +
    u ⊗ₜ[ℂ] Y.action y.val w = Z.action (Q.projection x) u ⊗ₜ[ℂ] w +
      u ⊗ₜ[ℂ] Y.action y.val w + LinearMap.trace ℂ Q.radical (Q.radicalAction x) • (u ⊗ₜ[ℂ] w)
  rw [Q.normalized_action,TensorProduct.add_tmul,← TensorProduct.smul_tmul',add_right_comm]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
