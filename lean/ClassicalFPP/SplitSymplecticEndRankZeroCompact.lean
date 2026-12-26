import ClassicalFPP.SplitSymplecticEndCompactSmoothMultiplicity
import ClassicalFPP.SplitSymplecticEndUnitaryReindex

/-!
# The rank-zero complementary symplectic factor

When the complementary rank is zero, the prescribed representation is
trivial. Its determinant eigenspace is the whole one-dimensional space.
Consequently, the two prescribed compact types each have multiplicity one
in the smooth compact induction for the rank-one symplectic end.
-/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

local notation "J" => Fin 0
local notation "I₁" => Unit ⊕ J
local notation "ρ₀" => (Representation.trivial ℂ (Matrix.unitaryGroup J ℂ) ℂ)

/-- The determinant of the unique zero-dimensional unitary matrix is one. -/
theorem rank_zero_unitary_det_one (B : Matrix.unitaryGroup J ℂ) :
    B.val.det = 1 := by
  simp

/-- The trivial complementary representation has the required lowest character. -/
theorem rank_zero_lowest_character (B : Matrix.unitaryGroup J ℂ) :
    ρ₀ B (1 : ℂ) = B.val.det ^ (0 + 1) • (1 : ℂ) := by
  simp

/-- Its lowest-character eigenspace is one-dimensional. -/
theorem rank_zero_lowest_eigenline (v : ℂ)
    (_hv : ∀ B : Matrix.unitaryGroup J ℂ,
      ρ₀ B v = B.val.det ^ (0 + 1) • v) :
    ∃ a : ℂ, v = a • (1 : ℂ) := ⟨v, by simp⟩

/-- In complementary rank zero, the compact source is the trivial character
of `U(1)`, hence has weight zero. -/
theorem rank_zero_compact_source_trivial (g : Matrix.unitaryGroup Unit ℂ)
    (w : Unit → ℂ) :
    endCompactSourceRepresentation (I := Unit) 1 g w = w := by
  have hg : g.val () () * star (g.val () ()) = 1 := by
    have h := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) g.property.2
    simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply] using h
  ext i
  cases i
  simp [endCompactSourceRepresentation_apply, Matrix.det_unique,
    Matrix.mulVec, dotProduct]
  change g.val () () * (starRingEnd ℂ) (g.val () ()) = 1 at hg
  rw [← mul_assoc, hg, one_mul]

/-- In complementary rank zero, the compact target has weight two. -/
theorem rank_zero_compact_target_weight_two (g : Matrix.unitaryGroup Unit ℂ)
    (w : Unit → ℂ) :
    endCompactTargetRepresentation (I := Unit) 1 g w = g.val.det ^ 2 • w := by
  ext i
  cases i
  simp [endCompactTargetRepresentation_apply, Matrix.det_unique,
    Matrix.mulVec, dotProduct, pow_two]
  ring

/-- Both prescribed compact multiplicities are one when `m = 0`. -/
theorem exists_rank_zero_smooth_compact_multiplicities_one :
    ∃ d : ℕ, ∃ c : ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup I₁ ℂ),
      letI := c
      let Q := smoothLocallyFinitePart (𝓘(ℝ, Fin d → ℝ))
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation 0 ρ₀))
      LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup I₁ ℂ) ∧
      Module.finrank ℂ ((endCompactSourceRepresentation (I := I₁) (0 + 1)).IntertwiningMap
        Q.toRepresentation) = 1 ∧
      Module.finrank ℂ ((endCompactTargetRepresentation (I := I₁) (0 + 1)).IntertwiningMap
        Q.toRepresentation) = 1 := by
  obtain ⟨d, c, hLie, hsm⟩ := exists_endUnitary_finite_smooth_atlas I₁
  refine ⟨d, c, hLie, ?_, ?_⟩
  · exact endSmoothCompactSourceMultiplicity_one 𝓘(ℝ, Fin d → ℝ) hsm 0 ρ₀ 1
      one_ne_zero rank_zero_lowest_character rank_zero_lowest_eigenline
  · exact endSmoothCompactTargetMultiplicity_one 𝓘(ℝ, Fin d → ℝ) hsm 0 ρ₀ 1
      one_ne_zero rank_zero_lowest_character rank_zero_lowest_eigenline

end ClassicalFPP.SplitSymplecticEnd
