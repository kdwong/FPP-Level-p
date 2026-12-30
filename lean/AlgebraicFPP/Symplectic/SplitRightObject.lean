import AlgebraicFPP.Symplectic.SplitZeroTensor
import AlgebraicFPP.Symplectic.SplitRightZero

/-! The second tensor factor viewed on the Harish--Chandra module of the zero grading. -/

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

theorem tensor_zero_object (h₂ : (c₂) = 0)
    (σ : (H) → originalGradedLevi m c)
    (hσ : ∀ x, σ x = contentLeviProductLieJoin c e (0,zeroGradeLieEquiv (c₂) h₂ x)) :
    ZeroTensor (zeroGradeObject (c₂) h₂ S.W S.W_harishChandra) M S.Y.V σ :=
  zero_of_grade (c₂) h₂ S.W S.W_harishChandra M S.Y.V σ
    (right_zero c e hsep S h₂
      (S.W.action.comp (zeroGradeLieEquiv (c₂) h₂).toLieHom) rfl σ hσ)

end Retained
end ClassicalFPP.SectionFour
