import ClassicalFPP.SectionEightSingularProjection
import ClassicalFPP.SectionEightPlaneActions

/-! Support of the vectors used in the character-generated submodule. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.PlaneOperators
open SectionNine Signed
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 2450
variable {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n
variable {x : Fin (n+1) → ℝ} (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)

include hc hn in
/-- The character derivative has strictly positive entries on the
retained planes. For an exponent zero only the very last coefficient
can vanish. -/
theorem coefficient_pos_of_retained {y : I → ℝ} (i : I)
    (h : omitSingularPlane c x y i ≠ 0) :
    0 < planeCoefficients c x i := by
  by_cases hi : i = l
  · subst i
    rw [planeCoefficients_last]
    have hne : c + x l ≠ 0 := fun hz ↦ h (omitSingularPlane_zero c x y hz)
    rw [add_comm]
    exact lt_of_le_of_ne (add_nonneg hc (hn l)) (Ne.symm hne)
  have hi' : (i.val : ℝ) < n := by
    exact_mod_cast (show i.val < n by
      have he : i.val ≠ n := fun e ↦ hi (Fin.ext e)
      omega)
  rw [planeCoefficients]
  linarith [hn i]

end ClassicalFPP.SectionEight.PlaneOperators
