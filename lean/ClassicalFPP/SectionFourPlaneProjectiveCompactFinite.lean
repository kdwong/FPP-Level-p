import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourPlaneFourierSpan
import ClassicalFPP.SectionFourPlaneProjectiveOrthogonal
import ClassicalFPP.SectionFourPlaneProjectiveModeOrbits
import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction

/-! Compact-finite vectors in the projective-line realization. -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix.Norms.Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

/-- Restriction of the projective-line representation to the original
orthogonal plane. -/
def planeProjectiveCompactAction : Representation ℂ planeOriginalPlaneCompact planeBasedEvenFunctions :=
  planeProjectiveFunctionRepresentation.comp planeOriginalPlaneCompact.subtype

/-- The compact-finite vectors for the original orthogonal plane are
precisely the span of the even Laurent modes modulo constants. -/
theorem planeProjectiveCompactFinite_eq_span :
    (kFiniteVectors planeProjectiveCompactAction).toSubmodule =
      Submodule.span ℂ (Set.range planeProjectiveMode) := by
  apply le_antisymm
  · rintro f ⟨W, hf, hW⟩
    let V : Subrepresentation (planeProjectiveFunctionRepresentation.comp planeMatrixRotation) :=
      ⟨W.toSubmodule, fun z g hg ↦ by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        have h := W.apply_mem_toSubmodule (planeDiscreteCircleRotation (-t)) hg
        change planeProjectiveFunctionRepresentation (planeDiscreteCircleRotation (-t)).val g ∈
          W.toSubmodule at h
        change planeProjectiveFunctionRepresentation (planeMatrixRotation (Circle.exp t)) g ∈ W.toSubmodule
        simpa only [planeDiscreteCircleRotation_eq_planeMatrixRotation, neg_neg] using h⟩
    let : Module.Finite ℂ V.toSubmodule := hW
    exact mem_span_planeProjectiveMode_of_rotation_finite V ⟨f, hf⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    let S : Set planeBasedEvenFunctions := {planeProjectiveMode m, planeProjectiveMode (-m)}
    let E := Submodule.span ℂ S
    have hm : planeProjectiveMode m ∈ E := Submodule.subset_span (by simp [S])
    have hn : planeProjectiveMode (-m) ∈ E := Submodule.subset_span (by simp [S])
    have hR (t : ℝ) : E ≤ E.comap (planeProjectiveCompactAction (planeDiscreteCircleRotation t)) := by
      apply Submodule.span_le.mpr
      intro z hz
      change planeProjectiveFunctionRepresentation (planeDiscreteCircleRotation t).val z ∈ E
      rw [planeDiscreteCircleRotation_eq_planeMatrixRotation]
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rw [planeProjectiveMode_rotation]
        exact E.smul_mem _ hm
      · obtain rfl := Set.mem_singleton_iff.mp hz
        rw [planeProjectiveMode_rotation]
        exact E.smul_mem _ hn
    have hF : E ≤ E.comap (planeProjectiveCompactAction planeOriginalPlaneReflection) := by
      apply Submodule.span_le.mpr
      intro z hz
      change planeProjectiveFunctionRepresentation planeOriginalPlaneReflection.val z ∈ E
      rw [planeOriginalPlaneReflection_eq_planeMatrixReflection]
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rw [planeProjectiveMode_reflection]
        exact hn
      · obtain rfl := Set.mem_singleton_iff.mp hz
        rw [planeProjectiveMode_reflection, neg_neg]
        exact hm
    let W : Subrepresentation planeProjectiveCompactAction :=
      ⟨E, fun g v hv ↦ by
        obtain ⟨t, rfl | rfl⟩ := planeDiscreteCircleRotation_or_reflection g
        · exact hR t hv
        · rw [map_mul, Module.End.mul_apply]
          exact hF (hR t hv)⟩
    exact ⟨W, hm, Module.Finite.span_of_finite ℂ (by simp [S])⟩

local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

private local instance : CompleteSpace M := FiniteDimensional.complete ℝ M

private local instance : ChartedSpace M Mˣ := Units.instChartedSpace

/-- Every compact-finite projective-line coefficient has a smooth orbit
map for the actual general linear group. -/
theorem contMDiff_planeProjective_orbit_of_compactFinite (f : planeBasedEvenFunctions)
    (hf : f ∈ kFiniteVectors planeProjectiveCompactAction) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, planeBasedEvenFunctions) ∞
      (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦ planeProjectiveFunctionRepresentation g f) := by
  change f ∈ (kFiniteVectors planeProjectiveCompactAction).toSubmodule at hf
  rw [planeProjectiveCompactFinite_eq_span] at hf
  exact contMDiff_planeProjective_orbit_of_mem_span f hf

end ClassicalFPP.SectionFour.RealPlane

