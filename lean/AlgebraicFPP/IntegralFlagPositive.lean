import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularCone
import AlgebraicFPP.IntegralFlagCoroot

/-! The true coroot evaluations and the sign and equality conditions for reordering. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable {R : IntegralDatum} {F : SplitMatrices P R.blockNumber J}
local notation "Idx" => Fin R.blockNumber

variable {β : (Fin R.blockNumber → ℝ) → ℝ}

theorem Joint.coroot_positive_factor (h : F.Joint β) {w : Idx → ℝ} (hw : 0 < β w) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Idx → ℝ,
    R.determinantParameter z (fun i ↦ (blockCoroot R β i : ℂ)) =
      ((c * corootValue 1 β z : ℝ) : ℂ) := by
  have h₀ := h.positive hw
  have h₁ := h.weighted_positive hw
  refine ⟨squareNorm β / weightedNorm R β, div_pos h₀ h₁, fun z ↦ ?_⟩
  rw [h.determinant_coroot,corootValue,h.eval_coroot,Complex.ofReal_re]
  congr 1
  field_simp

#print axioms Joint.coroot_positive_factor
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
