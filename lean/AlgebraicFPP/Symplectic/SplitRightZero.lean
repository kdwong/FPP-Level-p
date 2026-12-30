import AlgebraicFPP.Symplectic.RightTensorRestriction
import ClassicalFPP.SectionFourLeviTensorFactors
import ClassicalFPP.SectionFourZeroFactorInclusion
import ClassicalFPP.SectionFourZeroGradeTransport
import AlgebraicFPP.Symplectic.SplitLevis

/-! Restriction of a tensor decomposition to a summand with zero grading. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained

variable {m p q : ℕ} (c : Fin m → ℝ) (e : Fin m ≃ Fin p ⊕ Fin q)
  (hsep : ∀ (i : Fin p) (j : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
  {Γ : PairConjugation (originalGradedLeviPair m c)}
  {M : Representations.{0} (originalGradedLeviPair m c)}
  (S : LeviTensorFactors c e hsep Γ M)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "H" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin q) ℝ

theorem right_zero (h₂ : (c₂) = 0)
    (d : (H) →ₗ⁅ℂ⁆ Module.End ℂ S.W.V)
    (hd : d = S.W.action.comp (zeroGradeLieEquiv (c₂) h₂).toLieHom)
    (σ : (H) → originalGradedLevi m c)
    (hσ : ∀ x, σ x = contentLeviProductLieJoin c e (0,zeroGradeLieEquiv (c₂) h₂ x)) :
    HermitianLeviTensorFactors.RightTensor S d σ :=
  HermitianLeviTensorFactors.right_tensor_restrict
    (P := originalGradedLeviPair m c) (P₁ := originalGradedLeviPair p (c₁))
    (P₂ := originalGradedLeviPair q (c₂)) (j := contentLeviProductLieJoin c e)
    (M := M) S («H» := H) (zeroGradeLieEquiv (c₂) h₂).toLieHom
    d hd σ hσ

end Retained
end ClassicalFPP.SectionFour
