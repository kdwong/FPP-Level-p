import AlgebraicFPP.InductionProductCoinduction
import AlgebraicFPP.Symplectic.ExteriorZuckerman

/-! Relative induction on one factor of a product in every degree. -/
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

/-- Induction from the exterior parabolic is the exterior tensor
product of the induction on the first factor and the unchanged
admissible module on the second. This holds in all degrees. -/
theorem exterior_induced (hK : AlgebraicPointsSeparate K) (hJ : AlgebraicPointsSeparate J)
    (U : Representations.{0} I.parabolicPair) (Y : Representations.{0} S)
    (a : I.NegativeGrading) (ha : a.Scalar U) (hY : HasFiniteMultiplicities Y.coaction) (n : ℕ) :
    Nonempty (productPairTensor P S hK (I.induced n U) Y ≅
      (I.exterior S hc).induced n (I.exteriorCoefficient S hc hJ U Y)) := by
  obtain ⟨e⟩ := I.exterior_coinduction S hc hJ U Y a ha
  let d := SectionFour.exteriorZuckerman S I.compact hK hJ Y hY (I.coinduction.obj U) n
  exact ⟨d ≪≫ ((I.exterior S hc).derived n).mapIso e⟩

end InductionStage

end ClassicalFPP
