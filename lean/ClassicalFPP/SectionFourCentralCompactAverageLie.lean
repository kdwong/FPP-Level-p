import ClassicalFPP.SectionFourCentralOriginalCartanGeometry

/-! The compact average of the actual common Cartan as a Lie homomorphism. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- Projection of the actual common Cartan onto its theta-fixed part. -/
def centralOriginalCompactAverageCartanLinear : (G).cartan →ₗ[ℂ] (G).cartan :=
  (1 / 2 : ℂ) • (LinearMap.id + (G).thetaCartan.toLinearMap)

theorem centralOriginalCompactAverageCartanLinear_apply (H : (G).cartan) :
    centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform H =
      (1 / 2 : ℂ) • (H + (G).thetaCartan H) := rfl

/-- The compact average, viewed in the ambient complex symplectic Lie algebra.
The common Cartan is abelian, so its linear projection preserves brackets. -/
def centralOriginalCompactAverageLie : (G).cartan →ₗ⁅ℂ⁆ g :=
  (G).cartan.incl.comp
    { centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform with
      map_lie' := by
        intro H J
        simp only [trivial_lie_zero]
        change centralOriginalCompactAverageCartanLinear
          s hs hpos μ hμ hlen hform (0 : (G).cartan) = 0
        exact map_zero _ }

theorem centralOriginalCompactAverageLie_apply (H : (G).cartan) :
    centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform H =
      (1 / 2 : ℂ) • (H.val + ((G).thetaCartan H).val) := by
  change ((centralOriginalCompactAverageCartanLinear
    s hs hpos μ hμ hlen hform H) : g) = _
  rw [centralOriginalCompactAverageCartanLinear_apply]
  exact congrArg (fun x : g => (1 / 2 : ℂ) • x)
    ((G).cartan.incl.map_add H ((G).thetaCartan H))

end ClassicalFPP.SectionFour
