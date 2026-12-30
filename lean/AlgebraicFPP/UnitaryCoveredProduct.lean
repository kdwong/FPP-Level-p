import AlgebraicFPP.InductionCoverDifferential
import AlgebraicFPP.UnitaryProductFirst

/-! The labelled unitary series of a relative subquotient through a common covering. -/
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
  {T : GKCoordinates A₀ l} [T.Presentation] {M : GKCoordinates B₀ m} [M.Presentation]
  {I : InductionStage T D₀} {L : InductionStage M Q₀}
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₀)]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ Q₀)]

/-- Relative induction through a common covering, with one ordinary
unitary block and a second, unchanged factor. The comparison of Lie
actions includes the actual character on the covering and the normalized
coefficient at the prescribed fine parameter. -/
theorem first_in_series_of_cover
    (hK : AlgebraicPointsSeparate K) (hJ : AlgebraicPointsSeparate J)
    (hc : ∀ z : J, z*z = z → z = 0 ∨ z = 1)
    (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (h₀ : ∀ z : B₀, z*z = z → z = 0 ∨ z = 1)
    (h₁ : ∀ z : Q₀, z*z = z → z = 0 ∨ z = 1)
    (b : StageCover I L) (c : StageCover (Q.stage.exterior S hc) L)
    (χ : PairCharacter M)
    (R₀ : Representations.{0} I.parabolicPair) (W₀ : Representations.{0} T)
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (Y : Representations.{0} S) (X : Representations.{0} P) (V : Representations.{0} S)
    (hZ : Q.IsPrincipalSeries Z) (hU : Q.IsNormalizedInflation Z U)
    (hY : HasFiniteMultiplicities Y.coaction) (hX : X.IsIrreducible) (hV : Nontrivial V.V)
    (hs : Representations.IsSubquotient W₀ (I.induced d.inductionDegree R₀))
    (f : R₀.V ≃ₗ[ℂ] U.V ⊗[ℂ] Y.V)
    (hf : ∀ (x : L.parabolic) v,
      f (R₀.action (b.H.lie x) v) + χ.differential x.val • f v =
        (Q.stage.exteriorCoefficient S hc hJ U Y).action (c.H.lie x) (f v))
    (a : W₀.V ≃ₗ[ℂ] X.V ⊗[ℂ] V.V)
    (ha : ∀ x v, a (W₀.action (b.F.lie x) v) + χ.differential x • a v =
      (productPairTensor P S hK X V).action (c.F.lie x) (a v)) :
    C.InInducedSeries d X := by
  apply Q.first_in_series S hK hJ hc hB Z U Y X V hZ hU hY hX hV
  exact b.transfer_by_differential h₀ h₁ c d.inductionDegree χ R₀
    (Q.stage.exteriorCoefficient S hc hJ U Y) W₀ (productPairTensor P S hK X V)
    hs f hf a ha

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
