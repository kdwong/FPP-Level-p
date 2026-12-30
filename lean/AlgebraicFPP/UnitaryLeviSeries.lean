import AlgebraicFPP.UnitaryNestedSeries
import AlgebraicFPP.UnitaryBlockQuotient
import AlgebraicFPP.CoverOrdinaryTensor
import AlgebraicFPP.ProductData
import AlgebraicFPP.ProductCompact

/-! Relative induction under a product covering of the coarse Levi. -/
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
  {Γ : PairConjugation Q₂.leviPair} {δ : PairConjugation S}
  {U : Representations.{0} Q₁.leviPair} {W₀ : Representations.{0} Q₂.leviPair}
  {X : Representations.{0} P} {V : Representations.{0} S}
  {D' : CompactWeightData P₀} (C₁ : BottomLayerCartan D' Q₁) (C₂ : BottomLayerCartan D' Q₂)

include C₁ C₂ in
/-- Relative induction of a unitary summand on a covering Levi.
The scalar translation is specified only on this summand. -/
theorem first_of_levi_cover
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₁)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] E)]
    (K₁' : ABPTV.CompactRealization A₁) (K₂' : ABPTV.CompactRealization E)
    (h₁ : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1)
    (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (hE : ∀ z : ℂ ⊗[ℝ] E, z*z = z → z = 0 ∨ z = 1)
    (hA : ∀ z : ℂ ⊗[ℝ] A₁, z*z = z → z = 0 ∨ z = 1)
    (hγ : γ.coordinate = CoordinateConjugation.complexification A₁)
    (η : PairCharacter M)
    (L : SectionSeven.LeviCover Γ γ δ W₀ (π.shifted η X) V)
    (hp : ∀ x y, (L.map.lie (x,y)).val ∈ Q₁.q ↔ π.lie x ∈ Q.parabolic)
    (hl : ∀ x y, (L.map.lie (x,y)).val ∈ Q₁.l ↔ π.lie x ∈ Q.levi)
    (hr : ∀ x y, (L.map.lie (x,y)).val ∈ Q₁.u ↔ π.lie x ∈ Q.radical ∧ y = 0)
    (hd : d.IsValid) (hX : X.IsIrreducible) (hV : Nontrivial V.V)
    (hU : Q.BlockQuotient S π.lie η.differential (fun x y ↦ (L.map.lie (x,y)).val) U)
    (hW : W₀.IsIrreducible)
    (hs : Representations.IsSubquotient W₀
      ((N.relative.rightInductionFunctor Q₂.levi_preservesBracket N.relative.degree).obj U)) :
    C.InInducedSeries d X := by
  letI := ABPTV.product_finite_type A₁ E
  have hJ := (inferInstance : (productPairCoordinates Q.leviPair S).Presentation).separates
  obtain ⟨Z,Y,hZ,hY,hf⟩ := Q.fine_quotient S π L.map.algebraic η U hU hJ
  obtain ⟨a,ha⟩ := L.translated_tensor π η X (LinearEquiv.refl ℂ X.V)
    (fun x v ↦ (pairCharacterTwist_action η (π.pull X) x v).symm)
  exact Q.first_of_nested S N π L.map.algebraic hJ (inversePairCharacter (η.onFirst S))
    Z Y U (K₁'.product K₂') C₁ C₂ h₁ hB hE hA hγ
    (fun z ↦ hp z.1 z.2) (fun z ↦ hl z.1 z.2) (fun z ↦ hr z.1 z.2)
    W₀ X V hd hZ hY hX hV hf hW hs a ha

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
