import AlgebraicFPP.Symplectic.UnitaryTensorInputs
import AlgebraicFPP.Symplectic.FactorTensorEquiv

/-! Restricting the two inducing conditions to the first Hermitian factor. -/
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

theorem tensor_inducing_conditions (e : l ≃ₗ⁅ℂ⁆ Q.levi)
    (f : Q.levi →ₗ⁅ℂ⁆ Q₁.l) (hf : ∀ x, f x = j (e.symm x,0)) (u : ℝ)
    (ha : Q.HasAngularLine u (U.action.comp f))
    (hχ : Q.HasBlockCharacter u (U.action.comp f)) :
    Q.HasAngularLine u (T.Y.action.comp e.symm.toLieHom) ∧
      Q.HasBlockCharacter u (T.Y.action.comp e.symm.toLieHom) := by
  have ht (x : Q.levi) (v : T.Y.V) (w : T.W.V) :
      T.intertwiner ((T.Y.action.comp e.symm.toLieHom) x v ⊗ₜ[ℂ] w) =
        (U.action.comp f) x (T.intertwiner (v ⊗ₜ[ℂ] w)) := by
    change T.intertwiner (T.Y.action (e.symm x) v ⊗ₜ[ℂ] w) =
      U.action (f x) (T.intertwiner (v ⊗ₜ[ℂ] w))
    rw [hf,← T.intertwiner_tmul,map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero]
  exact ⟨Q.angular_of_tensor T.intertwiner _ _ ht ha,
    Q.block_of_tensor T.intertwiner _ _ ht T.W_irreducible.1 hχ⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates
end ClassicalFPP
