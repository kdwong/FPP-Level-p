import AlgebraicFPP.UnitaryNestedStage
import AlgebraicFPP.UnitaryFineQuotient
import AlgebraicFPP.UnitaryRelativeQuotient
import AlgebraicFPP.NestedNormalizedQuotient
import AlgebraicFPP.CompactProductConnected

/-! The first unitary factor of a selected relative constituent. -/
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
variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P₀ B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P₀ B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {γ : PairConjugation M} (π : SectionSeven.PairCover F.conjugation γ)
  (b₀ : AlgebraicCover (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) Q₂.leviPair (productPairCoordinates M S))

local notation "c₀" => π.algebraic.exterior S hk
variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] E)))
  (χ : PairCharacter (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) (productPairCoordinates M S))
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S) (U : Representations.{0} Q₁.leviPair)

/-- A selected relative constituent, after splitting off one unitary
factor on a covering group, belongs on this factor to the ordinary
series with the original marked block labels. -/
theorem first_of_nested [Algebra.FiniteType ℂ (K₁)]
    (K' : ABPTV.CompactRealization (A₁ ⊗[ℝ] E))
    {D' : CompactWeightData P₀} (C₁ : BottomLayerCartan D' Q₁) (C₂ : BottomLayerCartan D' Q₂)
    (h₁ : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1)
    (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (hE : ∀ z : ℂ ⊗[ℝ] E, z*z = z → z = 0 ∨ z = 1)
    (hA : ∀ z : ℂ ⊗[ℝ] A₁, z*z = z → z = 0 ∨ z = 1)
    (hγ : γ.coordinate = CoordinateConjugation.complexification A₁)
    (hp : ∀ z : l × h, (b₀.lie z).val ∈ Q₁.q ↔ π.lie z.1 ∈ Q.parabolic)
    (hl : ∀ z : l × h, (b₀.lie z).val ∈ Q₁.l ↔ π.lie z.1 ∈ Q.levi)
    (hr : ∀ z : l × h, (b₀.lie z).val ∈ Q₁.u ↔ π.lie z.1 ∈ Q.radical ∧ z.2 = 0)
    (W₀ : Representations.{0} Q₂.leviPair)
    (X : Representations.{0} P) (V : Representations.{0} S)
    (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z) (hY : HasFiniteMultiplicities Y.coaction)
    (hX : X.IsIrreducible) (hV : Nontrivial V.V)
    (hU : Q.FineQuotient S π b₀ hJ χ Z Y U)
    (hW : W₀.IsIrreducible)
    (hs : Representations.IsSubquotient W₀
      ((N.relative.rightInductionFunctor Q₂.levi_preservesBracket N.relative.degree).obj U))
    (a : W₀.V ≃ₗ[ℂ] X.V ⊗[ℂ] V.V)
    (ha : ∀ z : l × h, ∀ v, a (W₀.action (b₀.lie z) v) + χ.differential z • a v =
      (productPairTensor P S (inferInstance : (productPairCoordinates P S).Presentation).separates
        X V).action (π.lie z.1,z.2) (a v)) :
    C.InInducedSeries d X := by
  have hc := product_connected hJ hB hE
  have hk := product_connected K'.algebraicPoints hA hE
  obtain ⟨L,b,c,hb,he⟩ := Q.nested_stage S hc hk N π b₀ K' h₁ hγ hp hl
  let T := (inferInstance : (productPairCoordinates M S).Presentation)
  letI := T.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (K₁)) :=
    FiniteDimensional.of_injective (productPairCoordinates M S).inclusion.toLinearMap T.injective
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (b₀.lowerRing N.relative.stage)) :=
    FiniteDimensional.of_injective L.ambientPair.inclusion.toLinearMap L.ambientPresentation.injective
  have hR := Q.radical_match S hc hk N π b₀ b c hb he hr
  refine Q.first_of_relative_quotient S hc b c hJ hB χ Z Y
    (inferInstance : (productPairCoordinates P S).Presentation).separates hk
    (b₀.lower_connected N.relative.stage) hR hd U W₀ X V hZ hY hX hV
    (Q.fine_maps_onto S hc hk N π b₀ hJ χ Z Y U b c hb he hl hR hU)
    (N.lift_normalized C₁ C₂ h₁ W₀ U hW hs) a ?_
  rw [hb,he]
  exact ha

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
