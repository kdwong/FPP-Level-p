import AlgebraicFPP.UnitaryNestedSeries
import AlgebraicFPP.UnitaryCoverSubquotient
import AlgebraicFPP.UnitaryRelativeSubquotient

/-! Nested induction from a subquotient on a covered summand. -/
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
  (η : PairCharacter M) (U : Representations.{0} Q₁.leviPair)

include hJ in
/-- Relative cohomological induction on the common cover. The
angular constituent may occur as a subquotient at the finer stage. -/
theorem first_of_nested_subquotient [Algebra.FiniteType ℂ (K₁)]
    (K' : ABPTV.CompactRealization (A₁ ⊗[ℝ] E))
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
    (hd : d.IsValid)
    (hX : X.IsIrreducible) (hV : Nontrivial V.V)
    (hU : Q.BlockSubquotient S π.lie η.differential (fun x y ↦ (b₀.lie (x,y)).val) U)
    (hs : N.relative.LiftsFromSubquotients W₀ U)
    (a : W₀.V ≃ₗ[ℂ] X.V ⊗[ℂ] V.V)
    (ha : ∀ z : l × h, ∀ v, a (W₀.action (b₀.lie z) v) + (inversePairCharacter (η.onFirst S)).differential z • a v =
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
  obtain ⟨Z,Y,hZ,hY,hf⟩ := Q.cover_of_block_subquotient S hc hk N π b₀ hJ b c
    hb he hl hR (b₀.lower_connected N.relative.stage) hB η U hU
  refine Q.first_of_relative_subquotient S hc b c hJ hB (inversePairCharacter (η.onFirst S)) Z Y
    (inferInstance : (productPairCoordinates P S).Presentation).separates hk
    (b₀.lower_connected N.relative.stage) hR hd U W₀ X V hZ hY hX hV hf hs a ?_
  rw [hb,he]
  exact ha

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
