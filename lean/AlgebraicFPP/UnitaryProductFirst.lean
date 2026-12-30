import AlgebraicFPP.UnitaryInductionGrading
import AlgebraicFPP.InductionProductFirst
import AlgebraicFPP.UnitaryCompactConnected

/-! The prescribed unitary constituent of an exterior induction. -/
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

/-- The simple first factor belongs to the labelled ordinary series.
The two modules of the second pair need only be admissible and
nonzero, respectively. -/
theorem first_in_series (hK : AlgebraicPointsSeparate K) (hJ : AlgebraicPointsSeparate J)
    (hc : ∀ z : J, z*z = z → z = 0 ∨ z = 1)
    (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (Y : Representations.{0} S) (X : Representations.{0} P) (V : Representations.{0} S)
    (hZ : Q.IsPrincipalSeries Z) (hU : Q.IsNormalizedInflation Z U)
    (hY : HasFiniteMultiplicities Y.coaction) (hX : X.IsIrreducible) (hV : Nontrivial V.V)
    (hs : Representations.IsSubquotient (productPairTensor P S hK X V)
      ((Q.stage.exterior S hc).induced d.inductionDegree
        (Q.stage.exteriorCoefficient S hc hJ U Y))) :
    C.InInducedSeries d X := by
  obtain ⟨a,ha⟩ := Q.normalized_grading hB Z U hZ hU
  have hk := CompactFactor.unitary_connected C.compact R.separates
  exact Q.in_series Z U X hZ hU
    (Q.stage.exterior_first S hc hK hJ hk U Y a ha hY d.inductionDegree X V hX hV hs)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
