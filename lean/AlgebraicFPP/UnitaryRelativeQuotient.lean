import AlgebraicFPP.UnitaryCoverQuotient
import AlgebraicFPP.UnitaryProductDegree
import AlgebraicFPP.InductionCoverQuotient
import AlgebraicFPP.UnitaryProductFirst

/-! The first factor of a relative constituent with a fine Langlands quotient. -/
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

include hB

/-- For the coarse module a tensor decomposition after the common
covering and character twist suffices. For the fine module only a
quotient from the prescribed ordinary principal series is needed. -/
theorem first_of_relative_quotient
    (hK : AlgebraicPointsSeparate K)
    (h₀ : ∀ z : B₀, z*z = z → z = 0 ∨ z = 1)
    (h₁ : ∀ z : Q₀, z*z = z → z = 0 ∨ z = 1)
    (hr : Q.RadicalMatch S hc b c) (hd : d.IsValid)
    (U : Representations.{0} T₀) (W₀ : Representations.{0} T)
    (X : Representations.{0} P) (V : Representations.{0} S)
    (hZ : Q.IsPrincipalSeries Z) (hY : HasFiniteMultiplicities Y.coaction)
    (hX : X.IsIrreducible) (hV : Nontrivial V.V)
    (hU : Q.MapsOnto S hc b c hJ χ Z Y hr U)
    (hs : N.LiftsFromQuotients W₀ U)
    (a : W₀.V ≃ₗ[ℂ] X.V ⊗[ℂ] V.V)
    (ha : ∀ x v, a (W₀.action (b.F.lie x) v) + χ.differential x • a v =
      (productPairTensor P S hK X V).action (c.F.lie x) (a v)) :
    C.InInducedSeries d X := by
  let U' := Q.normalized hB Z
  let V' := Q.stage.exteriorCoefficient S hc hJ U' Y
  let X' := productPairTensor P S hK X V
  obtain ⟨u,hu⟩ := Q.cover_coefficient_quotient S hc b c hJ hB χ Z Y h₁ hr U hU
  have he := b.transfer_quotient h₀ h₁ c χ U V' W₀ X' hs
    (Q.coverCoefficient S hc c hJ hB χ Z Y)
    (Q.cover_coefficient_kernel S hc b c hJ hB χ Z Y hr) u hu
    ((untwistEquivalence (L.parabolicCharacter χ)).unitIso.app (c.H.pull V')).symm
    (b.F.twistIso c.F h₀ χ W₀ X' a ha)
  rw [Q.degree_of_cover S hc b c hd h₀ hr] at he
  exact Q.first_in_series S hK hJ hc hB Z U' Y X V hZ (Q.normalized_inflation hB Z)
    hY hX hV he

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
