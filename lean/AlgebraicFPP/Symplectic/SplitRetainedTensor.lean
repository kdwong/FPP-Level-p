import AlgebraicFPP.Symplectic.SplitRightObject

/-! The action of the symplectic ideal on a tensor factorization of the Levi. -/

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

variable {n : ℕ} (c : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c
local notation "P" => originalGradedLeviPair n c
variable {Γ : PairConjugation (originalGradedLeviPair n c)}
  {M : Representations.{0} (originalGradedLeviPair n c)}
  (S : LeviTensorFactors c (zeroContentProductAxes c)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij)) Γ M)
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra

/-- Put the zero block first in the tensor product. The action of the
full symplectic Lie algebra on this block is the restricted action. -/
theorem tensor :
    ZeroTensor (Y₀) M S.Y.V
      (fun x ↦ zeroFactorProductLieEquiv c (x,0)) :=
  tensor_zero_object c (ax)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
    S (h₂)
    (fun x ↦ zeroFactorProductLieEquiv c (x,0)) (zeroFactorProductLieEquiv_right c)

end Retained

end ClassicalFPP.SectionFour
