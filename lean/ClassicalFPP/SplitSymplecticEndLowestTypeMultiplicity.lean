import ClassicalFPP.SplitSymplecticEndActualCompact
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The determinant lowest type as an eigenspace

For a representation of the complementary unitary group, the subspace on
which the group acts by the prescribed determinant character is a complex
submodule. If this submodule has dimension one, a nonzero lowest-weight
vector spans it. This intrinsic multiplicity statement supplies the
eigenline hypothesis in the compact-induction theorem.
-/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open ClassicalFPP.SplitSymplecticEnd
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

variable {J H : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module ℂ H]

/-- The subspace of vectors transforming by `det^A` under `U(J)`. -/
def endDeterminantWeightSpace (A : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H) : Submodule ℂ H where
  carrier := {v | ∀ B, ρ B v = B.val.det ^ A • v}
  zero_mem' := by
    intro B
    simp
  add_mem' := by
    intro v w hv hw B
    rw [map_add, hv B, hw B, smul_add]
  smul_mem' := by
    intro a v hv B
    rw [map_smul, hv B, smul_comm]

/-- A nonzero determinant-weight vector spans the determinant-weight space
when the latter has dimension one. -/
theorem endDeterminantWeightSpace_line_of_finrank_one
    (A : ℕ) (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ A • h)
    (hfin : Module.finrank ℂ (endDeterminantWeightSpace A ρ) = 1) :
    ∀ v : H, (∀ B, ρ B v = B.val.det ^ A • v) →
      ∃ a : ℂ, v = a • h := by
  have heq : endDeterminantWeightSpace A ρ = ℂ ∙ h :=
    eq_span_singleton_of_mem_of_finrank_eq_one hfin hlow hh
  intro v hv
  have hv' : v ∈ ℂ ∙ h := by
    rw [← heq]
    exact hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv'
  exact ⟨a, ha.symm⟩

/-- The two prescribed compact types occur with multiplicity one whenever
the complementary determinant lowest type has multiplicity one. -/
theorem exists_end_smooth_compact_occurrences_of_weightSpace_finrank_one
    (n : ℕ) (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hfin : Module.finrank ℂ (endDeterminantWeightSpace (n + 1) ρ) = 1) :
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
  exact exists_end_smooth_compact_occurrences_and_multiplicities n ρ h hh hlow
    (endDeterminantWeightSpace_line_of_finrank_one (n + 1) ρ h hh hlow hfin)

end ClassicalFPP.SplitSymplecticEnd
