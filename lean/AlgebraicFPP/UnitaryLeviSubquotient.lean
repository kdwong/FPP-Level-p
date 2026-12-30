import AlgebraicFPP.UnitaryLeviSeries
import AlgebraicFPP.UnitaryNestedSubquotient

/-! The prescribed ordinary series from a selected angular constituent. -/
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

/-- The unitary factor belongs to the required ordinary series
whenever the finer Levi representation is an angular subquotient and
the coarser constituent lifts through such subquotients. -/
theorem first_of_levi_subquotient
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
    (hU : Q.BlockSubquotient S π.lie η.differential (fun x y ↦ (L.map.lie (x,y)).val) U)
    (hs : N.relative.LiftsFromSubquotients W₀ U) :
    C.InInducedSeries d X := by
  letI := ABPTV.product_finite_type A₁ E
  have hJ := (inferInstance : (productPairCoordinates Q.leviPair S).Presentation).separates
  obtain ⟨a,ha⟩ := L.translated_tensor π η X (LinearEquiv.refl ℂ X.V)
    (fun x v ↦ (pairCharacterTwist_action η (π.pull X) x v).symm)
  exact Q.first_of_nested_subquotient S N π L.map.algebraic hJ η U
    (K₁'.product K₂') h₁ hB hE hA hγ
    (fun z ↦ hp z.1 z.2) (fun z ↦ hl z.1 z.2) (fun z ↦ hr z.1 z.2)
    W₀ X V hd hX hV hU hs a ha

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
