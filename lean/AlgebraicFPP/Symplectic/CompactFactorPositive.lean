import ClassicalFPP.CartanGradingEigenspaces

/-! A positive root with nonzero projection to the retained factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionThree.CompactFactors

variable {g l m E : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup E] [Module ℂ E]

/-- Suppose the grading of the retained Cartan has a lift with zero second
projection. If the first projection of a positive root vector is nonzero,
it is positive, and its second projection vanishes. -/
theorem positive_projection (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H₁ : h) (i : l →ₗ⁅ℂ⁆ g) (j : l →ₗ⁅ℂ⁆ m) (t : E →ₗ[ℂ] l)
    (H T : E) (hH : i (t H) = H₁.val) (hT : i (t T) = i (t H))
    (hs : j (t T) = 0)
    (X : l) (χ : Module.Dual ℂ E) (hχ : 0 < (χ H).re)
    (hX : ∀ e, ⁅t e,X⁆ = χ e • X) (hi : i X ≠ 0) :
    i X ∈ positiveRootSubalgebra h H₁ ∧ j X = 0 := by
  have he (e : E) : ⁅i (t e),i X⁆ = χ e • i X := by
    rw [← i.map_lie, hX, map_smul]
  have hc : χ T = χ H := by
    apply smul_left_injective ℂ hi
    change χ T • i X = χ H • i X
    rw [← he, ← he, hT]
  constructor
  · apply cartanGrading_positive_eigenspace_le h H₁ (χ H) hχ
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H₁.val,i X⁆ = χ H • i X
    rw [← hH,he]
  · have hz := congrArg j (hX T)
    rw [j.map_lie,hs,zero_lie,map_smul,hc] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left
      (fun e ↦ (ne_of_gt hχ) (congrArg Complex.re e))

end ClassicalFPP.SectionThree.CompactFactors
