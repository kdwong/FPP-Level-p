import ClassicalFPP.SplitSymplecticEndUnitaryReindex
import ClassicalFPP.SplitSymplecticEndCompactSmoothMultiplicity

/-! Smooth compact occurrences and multiplicities for the finite-dimensional
unitary group, without an externally supplied smoothness hypothesis. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

private local instance actualCompactReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance actualCompactTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {J H : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module ℂ H]

/-- The two prescribed compact types occur with multiplicity one in smooth
locally finite induction from the compact line stabilizer, provided that the
complementary determinant eigenspace is a line. -/
theorem exists_end_smooth_compact_occurrences_and_multiplicities (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hline : ∀ v : H, (∀ B, ρ B v = B.val.det ^ (n + 1) • v) →
      ∃ a : ℂ, v = a • h) :
    ∃ d : ℕ, ∃ c : ChartedSpace (Fin d → ℝ)
        (Matrix.unitaryGroup (Unit ⊕ J) ℂ),
      letI := c
      ∃ hLie : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞
          (Matrix.unitaryGroup (Unit ⊕ J) ℂ),
        letI := hLie
        let Iₖ := 𝓘(ℝ, Fin d → ℝ)
        (∃ S : (endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
            (smoothLocallyFinitePart Iₖ
              (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation,
          S ≠ 0 ∧ ∀ w, (S w).val.val 1 = w (Sum.inl ()) • h) ∧
        (∃ T : (endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
            (smoothLocallyFinitePart Iₖ
              (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation,
          T ≠ 0 ∧ ∀ w, (T w).val.val 1 = w (Sum.inl ()) • h) ∧
        Module.finrank ℂ ((endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
          (smoothLocallyFinitePart Iₖ
            (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation) = 1 ∧
        Module.finrank ℂ ((endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
          (smoothLocallyFinitePart Iₖ
            (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation) = 1 := by
  obtain ⟨d, c, hLie, hSmooth⟩ :=
    exists_endUnitary_finite_smooth_atlas (Unit ⊕ J)
  letI := c
  letI : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞
      (Matrix.unitaryGroup (Unit ⊕ J) ℂ) := hLie
  refine ⟨d, c, hLie, ?_⟩
  exact ⟨exists_endSmoothCompactSourceOccurrence
      (𝓘(ℝ, Fin d → ℝ)) hSmooth n ρ h hh hlow,
    exists_endSmoothCompactTargetOccurrence
      (𝓘(ℝ, Fin d → ℝ)) hSmooth n ρ h hh hlow,
    endSmoothCompactSourceMultiplicity_one
      (𝓘(ℝ, Fin d → ℝ)) hSmooth n ρ h hh hlow hline,
    endSmoothCompactTargetMultiplicity_one
      (𝓘(ℝ, Fin d → ℝ)) hSmooth n ρ h hh hlow hline⟩

end ClassicalFPP.SplitSymplecticEnd
