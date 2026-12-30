import AlgebraicFPP.Symplectic.FactorTensorTwist
import AlgebraicFPP.Symplectic.SplitLeviCovers
import AlgebraicFPP.UnitaryNestedSubquotient
import AlgebraicFPP.ProductData

/-! The ordinary series on a genuine unitary summand of a
determinant twist of the selected outer module. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1280000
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


variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℝ B₂]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P₀ B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P₀ (ℂ ⊗[ℝ] B₂)} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  (b : AlgebraicCover (A := ℂ ⊗[ℝ] B₂) (B := ℂ ⊗[ℝ] (A ⊗[ℝ] E)) Q₂.leviPair (productPairCoordinates P S))
  {Γ : PairConjugation Q₂.leviPair} {γ : PairConjugation P} {δ : PairConjugation S}
  (χ : PairCharacter Q₂.leviPair) {W₀ : Representations.{0} Q₂.leviPair}
  (T : HermitianLeviTensorFactors Q₂.leviPair P S Γ γ δ b.coordinates.toCoalgHom
    b.lie.toLieHom (pairCharacterTwist χ W₀))

theorem first_of_twisted_tensor
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] E)]
    (KA : ABPTV.CompactRealization A) (KE : ABPTV.CompactRealization E)
    (h₁ : ∀ z : B₁, z*z = z → z = 0 ∨ z = 1)
    (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (hE : ∀ z : ℂ ⊗[ℝ] E, z*z = z → z = 0 ∨ z = 1)
    (hA : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hγ : F.conjugation.coordinate = CoordinateConjugation.complexification A)
    (hp : ∀ x y, (b.lie (x,y)).val ∈ Q₁.q ↔ x ∈ Q.parabolic)
    (hl : ∀ x y, (b.lie (x,y)).val ∈ Q₁.l ↔ x ∈ Q.levi)
    (hr : ∀ x y, (b.lie (x,y)).val ∈ Q₁.u ↔ x ∈ Q.radical ∧ y = 0)
    (hd : d.IsValid) (u : ℝ)
    (hχ : ∀ x, χ.differential (b.lie (x,0)) = (u : ℂ) * (C.lie x).trace)
    (U : Representations.{0} Q₁.leviPair)
    (hU : Q.BlockSubquotient S id (fun x ↦ -(u : ℂ) * (C.lie x).trace)
      (fun x y ↦ (b.lie (x,y)).val) U)
    (hs : N.relative.LiftsFromSubquotients W₀ U) : C.InInducedSeries d T.Y := by
  letI := ABPTV.product_finite_type A E
  let π : SectionSeven.PairCover F.conjugation F.conjugation := fixedPairCover rfl
  have hJ := (inferInstance : (productPairCoordinates Q.leviPair S).Presentation).separates
  have hη : ⇑(χ.inverseFirst b).differential = fun x ↦ -(u : ℂ) * (C.lie x).trace := by
    funext x
    change -χ.differential (b.lie (x,0)) = _
    rw [hχ,neg_mul]
  refine Q.first_of_nested_subquotient S N π b hJ (χ.inverseFirst b) U
    (KA.product KE) h₁ hB hE hA hγ (fun z ↦ hp z.1 z.2) (fun z ↦ hl z.1 z.2)
    (fun z ↦ hr z.1 z.2) W₀ T.Y (pairCharacterTwist (χ.inverseSecond b) T.W)
    hd T.Y_irreducible T.W_irreducible.1 ?_ hs T.intertwiner.symm ?_
  · rw [hη]
    exact hU
  · exact T.first_action χ (χ.inverseFirst b) (χ.inverseSecond b) (χ.split_twist b)

end UnitaryMatrixCoordinates.BlockInductionCoordinates
end ClassicalFPP
