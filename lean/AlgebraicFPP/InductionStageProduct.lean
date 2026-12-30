import AlgebraicFPP.ConnectedAlgebraicCover
import AlgebraicFPP.ParabolicInductionStage
import ClassicalFPP.RationalCoinductionProductParabolic
import ClassicalFPP.SectionTenFullPair

/-! An exterior product of an arbitrary parabolic with a whole pair. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace InductionStage
open RationalComodule Representations SectionTen RationalCoinduction

variable {A B D g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing D] [HopfAlgebra ℝ D] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  (I : InductionStage P (ℂ ⊗[ℝ] D))
  (S : GKCoordinates (ℂ ⊗[ℝ] B) h) [W : S.Presentation]
  (hc : ∀ z : ℂ ⊗[ℝ] (D ⊗[ℝ] B), z*z = z → z = 0 ∨ z = 1)

local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (D ⊗[ℝ] B)
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (I.parabolic.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "PP" => productPairCoordinates P S
local notation "TT" => productPairCoordinates I.ambientPair S
local notation "QQ" => productParabolicPair I.parabolic (p₂) I.parabolicPair (wholePair S)

theorem exterior_inclusion :
    (pq).incl.comp (QQ).inclusion = (TT).inclusion :=
  productParabolicPair_inclusion I.parabolic (p₂) I.parabolicPair (wholePair S)
    I.ambientPair S I.parabolic_inclusion (whole_inclusion S)

include hc in
theorem exterior_adjoint :
    ((pq).incl.toLinearMap.rTensor J).comp (QQ).adjoint.coact =
      (TT).adjoint.coact.comp (pq).incl.toLinearMap := by
  let U := (inferInstance : (TT).Presentation)
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ J) :=
    FiniteDimensional.of_injective (TT).inclusion.toLinearMap U.injective
  exact GKCoordinates.inclusion_adjoint (QQ) (TT) hc (pq).incl (I.exterior_inclusion S)

/-- Relative induction in the first factor of a direct product. -/
def exterior : @InductionStage K (g × h) _ (inferInstance : HopfAlgebra ℂ K)
    _ _ (PP) (inferInstance : (PP).Presentation) J _ _ where
  parabolic := pq
  ambientPair := TT
  compact := productPairCoordinates_restrictFirst P S I.compact
  parabolicPair := QQ
  parabolic_inclusion := I.exterior_inclusion S
  parabolic_adjoint := I.exterior_adjoint S hc

/-- The second module is unchanged. In particular there is no
determinant contribution from its Lie algebra. -/
abbrev exteriorCoefficient (hJ : AlgebraicPointsSeparate J)
    (U : Representations.{0} I.parabolicPair) (Y : Representations.{0} S) :
    Representations.{0} (I.exterior S hc).parabolicPair :=
  productParabolicCoefficient I.parabolic (p₂) I.parabolicPair (wholePair S) hJ U (wholeModule S Y)

end InductionStage

end ClassicalFPP
