import ClassicalFPP.SplitSymplecticEndRealLineCharacter
import Mathlib.LinearAlgebra.SymplecticGroup

/-! The symplectic hyperplane associated with the original real isotropic line. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SplitSymplecticEnd

variable (n : ℕ) (i : Fin n)
local notation "V" => (Fin n ⊕ Fin n) → ℝ
local notation "e₀" => (Pi.single (Sum.inl i) (1 : ℝ) : V)

/-- The coordinate functional defining the symplectic perpendicular of the
distinguished isotropic line. -/
def realLinePerpFunctional : V →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr i)

def realLinePerp : Submodule ℝ V := (realLinePerpFunctional n i).ker

theorem realLine_symplectic_pair (v : V) :
    dotProduct e₀ (J (Fin n) ℝ *ᵥ v) = -v (Sum.inr i) := by
  simp [J, Matrix.fromBlocks_mulVec, dotProduct, Pi.single_apply,
    Matrix.neg_mulVec, Matrix.one_mulVec]

/-- The parabolic action on the perpendicular functional is inverse to
the action on the distinguished line. -/
theorem realLinePerpFunctional_action (p : realLineParabolic n i) (v : V) :
    realLineScalar n i p * realLinePerpFunctional n i (p.val.val *ᵥ v) =
      realLinePerpFunctional n i v := by
  have hsymp := SymplecticGroup.mem_iff'.mp p.val.property
  have hpair : dotProduct (p.val.val *ᵥ e₀) (J (Fin n) ℝ *ᵥ (p.val.val *ᵥ v)) =
      dotProduct e₀ (J (Fin n) ℝ *ᵥ v) := by
    calc
      _ = dotProduct e₀ (p.val.val.transpose *ᵥ
            (J (Fin n) ℝ *ᵥ (p.val.val *ᵥ v))) := by
        rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      _ = dotProduct e₀ (J (Fin n) ℝ *ᵥ v) := by
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hsymp]
  rw [realLineScalar_action, smul_dotProduct,
    realLine_symplectic_pair, realLine_symplectic_pair] at hpair
  change realLineScalar n i p * (p.val.val *ᵥ v) (Sum.inr i) =
    v (Sum.inr i)
  linear_combination -hpair

theorem realLinePerp_stable (p : realLineParabolic n i) (v : V)
    (hv : v ∈ realLinePerp n i) : p.val.val *ᵥ v ∈ realLinePerp n i := by
  have hz : realLinePerpFunctional n i v = 0 := hv
  have hp := realLinePerpFunctional_action n i p v
  rw [hz, mul_eq_zero] at hp
  exact (hp.resolve_left (realLineScalar_ne_zero n i p))

end ClassicalFPP.SplitSymplecticEnd
