import AlgebraicFPP.Symplectic.FactorTensorEquiv
import AlgebraicFPP.Symplectic.SplitAngularTensor
import AlgebraicFPP.CoveredAdmissible
import AlgebraicFPP.AlgebraicCover

/-! Principal series on the retained summand of a Hermitian
tensor decomposition, with its complementary action restricted. -/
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


variable {A₀ B₁ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℝ B₁]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P₀ (ℂ ⊗[ℝ] B₁)} [Q₁.ambientPair.Presentation]
  {A₁ A₂ l k : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing l] [LieAlgebra ℂ l] [LieRing k] [LieAlgebra ℂ k]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [ρ₁ : P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) k} [ρ₂ : P₂.Presentation]
  {Γ : PairConjugation Q₁.leviPair} {Γ₁ : PairConjugation P₁} {Γ₂ : PairConjugation P₂}
  {φ : (ℂ ⊗[ℝ] B₁) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {j : l × k →ₗ⁅ℂ⁆ Q₁.l} {U : Representations.{0} Q₁.leviPair}
  (T : HermitianLeviTensorFactors Q₁.leviPair P₁ P₂ Γ Γ₁ Γ₂ φ j U)

theorem tensor_block_section (hd : d.IsValid)
    (b : AlgebraicCover P₂ S) (e : l ≃ₗ⁅ℂ⁆ Q.levi)
    (a : g → h → ℂ ⊗[ℝ] g₀) (hj : ∀ x : Q.levi, ∀ y : h,
      (j (e.symm x,b.lie y)).val = a x.val y)
    (hc : ∀ z : ℂ ⊗[ℝ] A₁, z*z = z → z = 0 ∨ z = 1)
    (u : ℝ)
    (ha : Q.HasAngularLine u (T.Y.action.comp e.symm.toLieHom))
    (hχ : Q.HasBlockCharacter u (T.Y.action.comp e.symm.toLieHom)) :
    Q.BlockSubquotient S id (fun x ↦ -(u : ℂ) * (C.lie x).trace) a U := by
  letI := ρ₁.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :=
    FiniteDimensional.of_injective P₁.inclusion.toLinearMap ρ₁.injective
  have hs := Q.shifted_principal_subquotient hd u e T.Y hc T.Y_irreducible ha hχ
  have hY : HasFiniteMultiplicities (b.pull T.W).coaction := by
    rw [b.pull_coaction]
    exact SectionSeven.finite_multiplicities_on_cover _ b.injective T.W.coaction
      (T.W.admissible T.W_harishChandra)
  refine Q.tensor_angular_subquotient S (X := T.Y) (Y := b.pull T.W)
    (fun x ↦ -(u : ℂ) * (C.lie x).trace) a e
    T.intertwiner.toLinearMap T.intertwiner.surjective ?_ hY hs
  intro x y w hw v t
  have he : w = j (e.symm x,b.lie y) := Subtype.ext (hw.trans (hj x y).symm)
  rw [he]
  exact T.intertwiner_tmul (e.symm x) (b.lie y) v t

end UnitaryMatrixCoordinates.BlockInductionCoordinates
end ClassicalFPP
