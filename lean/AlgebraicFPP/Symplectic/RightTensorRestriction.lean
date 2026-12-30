import AlgebraicFPP.Symplectic.RightTensorAction

/-! Restriction of the Lie action to the second tensor factor in a Hermitian Levi decomposition. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing


variable {A A₁ A₂ g g₁ g₂ : Type}
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂]

variable
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
    {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
    {Γ : PairConjugation P} {Γ₁ : PairConjugation P₁} {Γ₂ : PairConjugation P₂}
    {φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
    {j : g₁ × g₂ →ₗ⁅ℂ⁆ g} {M : Representations.{0} P} 
    (S : HermitianLeviTensorFactors P P₁ P₂ Γ Γ₁ Γ₂ φ j M)

/-- The second summand acts on the first displayed tensor component,
with the given identification of its action. -/
abbrev HermitianLeviTensorFactors.RightTensor {H : Type} [LieRing H] [LieAlgebra ℂ H]
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ S.W.V) (σ : H → g) : Prop :=
    ∃ T : S.W.V ⊗[ℂ] S.Y.V →ₗ[ℂ] M.V, Function.Bijective T ∧
      ∀ (x : H) (v : S.W.V) (w : S.Y.V),
        T (d x v ⊗ₜ[ℂ] w) = M.action (σ x) (T (v ⊗ₜ[ℂ] w))

theorem HermitianLeviTensorFactors.right_tensor_restrict
    {H : Type} [LieRing H] [LieAlgebra ℂ H]
    (f : H →ₗ⁅ℂ⁆ g₂) (d : H →ₗ⁅ℂ⁆ Module.End ℂ S.W.V)
    (hd : d = S.W.action.comp f) (σ : H → g) (hσ : ∀ x, σ x = j (0,f x)) :
    S.RightTensor d σ :=
  S.right_tensor f d hd σ hσ

end ClassicalFPP.SectionFour
